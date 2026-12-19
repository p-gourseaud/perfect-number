module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.OmegaSixLowerBoundTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Verrou B (`5 ≤ α`) — Raffinement `α = 5` / `α ≡ 5 [MOD 6]` & `rad(d)` (`T4`)

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`) :
- **Bloc 0** : auxiliaires privés (`_lbt`), bornes cyclotomiques `mod 24` sharp et copremières ;
- **Bloc 1 (`T1–T3`, 100 % `ℕ`)** : scission complète `p % 24 ∈ {1, 5, 13, 17}` et dichotomie
  `mod 3` (`3 ∣ s₀` vs `¬(3 ∣ s₀)`), couplage Run #3 (`15 * P.s ≤ P.m`, `57915 ≤ P.m`,
  `19538715893697 ≤ n`, `17 ≤ Ω(n)`, `P.p % 7 ≠ 1 → 6 ≤ ω(n)`), et branche `¬(3 ∣ k)` ;
- **Bloc 2 (`T4–T7`)** : percée *abc* unifiée à `ε = 1 / 24` (Euler, demi-équations `sB`/`sA`,
  facteurs individuels `s₀, s₁, s₂` pour `17 ≤ α ∧ 3 ∣ k`) et propagation vers `BakerExplicitABCStmt`
  et `NTermABCConjectureStmt` ;
- **Bloc 3 (`T8–T11`)** : finitude élargie sous les 4 variantes *abc*, réduction anti-`IMP-12` à
  borne unifiée `hB_S`, finitude sous Baker, et filtre anti-*spoof* / témoins frontières `p = 5, 17, 41, 89, 313`.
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

private theorem eq_sqrt_of_sq_eq_lbt {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private theorem radical_pos_lbt (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem quad_sub_add_one_mod24_lbt {Q c : ℕ} (hQ2 : 2 ≤ Q) (hc : Q % 24 = c) :
    (Q ^ 2 - Q + 1) % 24 = (c ^ 2 + 24 - c + 1) % 24 := by
  have hQ_sq : Q ≤ Q ^ 2 := by nlinarith
  have hc_lt : c < 24 := hc ▸ Nat.mod_lt Q (by decide)
  have hsum1 : (Q ^ 2 - Q + 1) + Q = Q ^ 2 + 1 := by omega
  have hsum2 : (c ^ 2 + 24 - c + 1) + c = c ^ 2 + 1 + 24 := by omega
  have hsq : Q ^ 2 % 24 = c ^ 2 % 24 := by rw [Nat.pow_mod, hc]
  have hm1 : ((Q ^ 2 - Q + 1) % 24 + c) % 24 = (c ^ 2 + 1) % 24 := by
    calc
      ((Q ^ 2 - Q + 1) % 24 + c) % 24 = ((Q ^ 2 - Q + 1) % 24 + Q % 24) % 24 := by rw [hc]
      _ = ((Q ^ 2 - Q + 1) + Q) % 24 := (Nat.add_mod _ _ _).symm
      _ = (Q ^ 2 + 1) % 24 := by rw [hsum1]
      _ = (Q ^ 2 % 24 + 1 % 24) % 24 := Nat.add_mod _ _ _
      _ = (c ^ 2 % 24 + 1 % 24) % 24 := by rw [hsq]
      _ = (c ^ 2 + 1) % 24 := (Nat.add_mod _ _ _).symm
  have hm2 : ((c ^ 2 + 24 - c + 1) % 24 + c) % 24 = (c ^ 2 + 1) % 24 := by
    have h1 : ((c ^ 2 + 24 - c + 1) + c) % 24 = (c ^ 2 + 1) % 24 := by
      rw [hsum2, Nat.add_mod_right]
    rw [Nat.add_mod] at h1
    simpa only [Nat.mod_eq_of_lt hc_lt] using h1
  omega

private theorem prod_dvd_of_nat_coprime_lbt {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {f : ι → ℕ} {s : ℕ}
    (hcop : Set.Pairwise (S : Set ι) fun a b ↦ Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ S, f a ∣ s) : (∏ a ∈ S, f a) ∣ s := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ b ∈ S, f b) :=
      Nat.Coprime.prod_right fun b hb ↦
        hcop (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hcop_S : Set.Pairwise (S : Set ι) fun x y ↦ Nat.Coprime (f x) (f y) :=
      hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hcop_S fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb))

private theorem dvd_sqfree_of_coprime_mul_sq_lbt {A s₂ z₂ s x t : ℕ}
    (hA_pos : 0 < A) (hs₂_pos : 0 < s₂) (hz₂_pos : 0 < z₂) (hx_pos : 0 < x)
    (hs₂_sf : Squarefree s₂) (hs_sf : Squarefree s)
    (hcop : Nat.Coprime t A) (ht_dvd : t ∣ s₂)
    (heq : A * (s₂ * z₂ ^ 2) = s * x ^ 2) : t ∣ s := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd hs₂_pos
  have ht_sf : Squarefree t := hs₂_sf.squarefree_of_dvd ht_dvd
  have hs_ne : s ≠ 0 := hs_sf.ne_zero
  have hprod_eq : (∏ q ∈ t.primeFactors, q ^ t.factorization q) = t := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self ht_pos.ne'
  rw [← hprod_eq]
  have hprime_dvd : ∀ q ∈ t.primeFactors, q ^ t.factorization q ∣ s := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqt : q ∣ t := Nat.dvd_of_mem_primeFactors hq_mem
    have hft_le : t.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbt ht_sf hq
    have hft_pos : 1 ≤ t.factorization q :=
      (hq.pow_dvd_iff_le_factorization ht_pos.ne').mp (by simpa only [pow_one] using hqt)
    have hft_eq : t.factorization q = 1 := by omega
    rw [hft_eq, pow_one]
    have hq_not_A : ¬ (q ∣ A) := fun hqA ↦ by
      have hqg : q ∣ Nat.gcd t A := Nat.dvd_gcd hqt hqA
      rw [hcop.gcd_eq_one] at hqg
      exact hq.not_dvd_one hqg
    have hfA : A.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_A
    have hfs2_le : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbt hs₂_sf hq
    have hfs2_pos : 1 ≤ s₂.factorization q :=
      (hq.pow_dvd_iff_le_factorization hs₂_pos.ne').mp
        (by simpa only [pow_one] using dvd_trans hqt ht_dvd)
    have hfs2_eq : s₂.factorization q = 1 := by omega
    have hL : (A * (s₂ * z₂ ^ 2)).factorization q =
        A.factorization q + (s₂.factorization q + 2 * z₂.factorization q) := by
      rw [Nat.factorization_mul hA_pos.ne' (Nat.mul_pos hs₂_pos (pow_pos hz₂_pos 2)).ne',
        add_apply, Nat.factorization_mul hs₂_pos.ne' (pow_ne_zero 2 hz₂_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hR : (s * x ^ 2).factorization q = s.factorization q + 2 * x.factorization q := by
      rw [Nat.factorization_mul hs_ne (pow_ne_zero 2 hx_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hLR : (A * (s₂ * z₂ ^ 2)).factorization q = (s * x ^ 2).factorization q := by rw [heq]
    have hfs_pos : 1 ≤ s.factorization q := by omega
    have hq1 : q ^ 1 ∣ s := (hq.pow_dvd_iff_le_factorization hs_ne).mpr hfs_pos
    simpa only [pow_one] using hq1
  have hcop_pair : Set.Pairwise (t.primeFactors : Set ℕ) fun a b ↦
      Nat.Coprime (a ^ t.factorization a) (b ^ t.factorization b) := by
    intro a ha b hb hab
    have ha' : a.Prime := Nat.prime_of_mem_primeFactors ha
    have hb' : b.Prime := Nat.prime_of_mem_primeFactors hb
    exact ((Nat.coprime_primes ha' hb').mpr hab).pow _ _
  exact prod_dvd_of_nat_coprime_lbt hcop_pair hprime_dvd

private theorem omega_ge_of_coprime_mul_lbt {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) : omega a + omega b = omega (a * b) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  unfold omega
  rw [Nat.primeFactors_mul ha0 hb0, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]

private theorem one_le_omega_of_gt_one_lbt {a : ℕ} (ha : 1 < a) : 1 ≤ omega a := by
  unfold omega
  have hmf : a.minFac ∈ a.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd a, by omega⟩
  exact Finset.card_pos.mpr ⟨a.minFac, hmf⟩

private theorem omega_le_of_dvd_lbt {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : omega a ≤ omega b := by
  unfold omega
  exact Finset.card_le_card (Nat.primeFactors_mono hab hb)

private theorem sigma_one_prime_pow_eq_sum_lbt {p m : ℕ} (hp : p.Prime) :
    σ 1 (p ^ m) = ∑ i ∈ Finset.range (m + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]

private theorem quad_add_add_one_mod24_lbt {Q c : ℕ} (hc : Q % 24 = c) :
    (Q ^ 2 + Q + 1) % 24 = (c ^ 2 + c + 1) % 24 := by
  have hc_lt : c < 24 := hc ▸ Nat.mod_lt Q (by decide)
  have hsq : Q ^ 2 % 24 = c ^ 2 % 24 := by rw [Nat.pow_mod, hc]
  calc
    (Q ^ 2 + Q + 1) % 24 = ((Q ^ 2 + Q) % 24 + 1 % 24) % 24 := Nat.add_mod _ _ _
    _ = ((Q ^ 2 % 24 + Q % 24) % 24 + 1 % 24) % 24 := by rw [Nat.add_mod (Q ^ 2)]
    _ = ((c ^ 2 % 24 + c % 24) % 24 + 1 % 24) % 24 := by rw [hsq, hc, Nat.mod_eq_of_lt hc_lt]
    _ = ((c ^ 2 + c) % 24 + 1 % 24) % 24 := by rw [← Nat.add_mod (c ^ 2)]
    _ = (c ^ 2 + c + 1) % 24 := (Nat.add_mod _ _ _).symm

private theorem t1_case1_lbt {Q s₀ s₁ s₂ sA sB s : ℕ}
    (hQ2 : 2 ≤ Q) (hQ1 : Q % 24 = 1)
    (hs₀_pos : 0 < s₀) (hs₁_sf : Squarefree s₁) (hs₁_ge13 : 13 ≤ s₁)
    (hs₂_ge3 : 3 ≤ s₂) (hsA_ge3 : 3 ≤ sA)
    (hs₀_mod12 : s₀ % 12 = ((Q + 1) / 2) % 12)
    (hs₁_mod24 : s₁ % 24 = (Q ^ 2 - Q + 1) % 24)
    (hs₂_mod24 : s₂ % 24 = (Q ^ 2 + Q + 1) % 24)
    (hsB_eq01 : sB = s₀ * s₁) (hPs : s = sA * sB) :
    s₀ % 12 = 1 ∧ s₀ % 4 = 1 ∧ s₁ % 24 = 1 ∧ s₂ % 24 = 3 ∧
    73 ≤ s₁ ∧ 3 ≤ s₂ ∧ 219 ≤ s₁ * s₂ ∧ 73 ≤ sB ∧ 3 ≤ sA ∧ 219 ≤ s := by
  have hs₁_m : s₁ % 24 = 1 := by rw [hs₁_mod24, quad_sub_add_one_mod24_lbt hQ2 hQ1]; decide
  have hs₂_m : s₂ % 24 = 3 := by rw [hs₂_mod24, quad_add_add_one_mod24_lbt hQ1]; decide
  have hs₀_m12 : s₀ % 12 = 1 := by rw [hs₀_mod12]; omega
  have hs₀_m4 : s₀ % 4 = 1 := by omega
  have hs₁_ge73 : 73 ≤ s₁ := sqfree_mod24_eq1_gt1_ge73_lbt (by omega) hs₁_sf hs₁_m
  have h219_12 : 219 ≤ s₁ * s₂ := le_trans (by decide : 219 ≤ 73 * 3) (Nat.mul_le_mul hs₁_ge73 hs₂_ge3)
  have hsB_ge73 : 73 ≤ sB := by
    rw [hsB_eq01]
    exact le_trans (by decide : 73 ≤ 1 * 73) (Nat.mul_le_mul hs₀_pos hs₁_ge73)
  have hPs_ge219 : 219 ≤ s := by
    rw [hPs]
    exact le_trans (by decide : 219 ≤ 3 * 73) (Nat.mul_le_mul hsA_ge3 hsB_ge73)
  exact ⟨hs₀_m12, hs₀_m4, hs₁_m, hs₂_m, hs₁_ge73, hs₂_ge3, h219_12, hsB_ge73, hsA_ge3, hPs_ge219⟩

private theorem t1_case5_lbt {Q s₀ s₁ s₂ y₀ z₁ z₂ sA sB y s : ℕ}
    (hQ2 : 2 ≤ Q) (hQ5m : Q % 24 = 5)
    (hs₀_pos : 0 < s₀) (hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁)
    (hsA_pos : 0 < sA) (hy_pos : 0 < y) (hs_pos : 0 < s)
    (hs₀_sf : Squarefree s₀) (hs₁_sf : Squarefree s₁) (hsB_sf : Squarefree sB)
    (hF0 : (Q + 1) / 2 = s₀ * y₀ ^ 2) (hF1 : Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2)
    (hF2 : Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2)
    (hsB_eq_mul : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2) (hPs : s = sA * sB)
    (hs₀_mod4 : s₀ % 4 = ((Q + 1) / 2) % 4)
    (hs₁_mod24 : s₁ % 24 = (Q ^ 2 - Q + 1) % 24)
    (hs₂_mod24 : s₂ % 24 = (Q ^ 2 + Q + 1) % 24)
    (hF1_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop_s12 : Nat.Coprime s₁ s₂) (hcop_half_F2 : Nat.Coprime ((Q + 1) / 2) (Q ^ 2 + Q + 1))
    (hgcd_half_F1 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3)
    (hs12_dvd_3s : s₁ * s₂ ∣ 3 * s) (hs₂_dvd_sA : s₂ ∣ sA)
    (hsA_ge7 : 7 ≤ sA) (hsB_ge7 : 7 ≤ sB) :
    s₀ % 4 = 3 ∧ 3 ≤ s₀ ∧ s₁ % 24 = 21 ∧ s₂ % 24 = 7 ∧
    21 ≤ s₁ ∧ 7 ≤ s₂ ∧ 651 ≤ s₁ * s₂ ∧ 7 ≤ sA ∧ 7 ≤ sB ∧ 217 ≤ s ∧
    (¬ (3 ∣ s₀) → 7 ≤ s₀ ∧ 231 ≤ sB ∧ 7161 ≤ s) := by
  have hs₁_m : s₁ % 24 = 21 := by rw [hs₁_mod24, quad_sub_add_one_mod24_lbt hQ2 hQ5m]; decide
  have hs₂_m : s₂ % 24 = 7 := by rw [hs₂_mod24, quad_add_add_one_mod24_lbt hQ5m]; decide
  have hs₀_m4 : s₀ % 4 = 3 := by rw [hs₀_mod4]; omega
  have hs₀_ge3 : 3 ≤ s₀ := by omega
  have ⟨hs₁_ge21, hs₂_ge7, h651⟩ :=
    coprime_mod24_eq21_eq7_mul_ge651_lbt hs₁_sf hs₁_m hs₂_m hF1_primes hcop_s12
  have hPs_ge217 : 217 ≤ s := by
    have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 3) hs_pos) hs12_dvd_3s
    omega
  refine ⟨hs₀_m4, hs₀_ge3, hs₁_m, hs₂_m, hs₁_ge21, hs₂_ge7, h651, hsA_ge7, hsB_ge7, hPs_ge217, ?_⟩
  intro h3ns0
  have hcop01 : Nat.Coprime s₀ s₁ := by
    have hgcd3 : Nat.gcd s₀ s₁ ∣ 3 := by
      have hd : Nat.gcd s₀ s₁ ∣ Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨y₀ ^ 2, hF0⟩)
          (dvd_trans (Nat.gcd_dvd_right _ _) ⟨z₁ ^ 2, hF1⟩)
      rwa [hgcd_half_F1] at hd
    rcases (Nat.dvd_prime Nat.prime_three).mp hgcd3 with h1 | h3
    · exact h1
    · exact absurd (h3 ▸ Nat.gcd_dvd_left s₀ s₁) h3ns0
  have hcop02 : Nat.Coprime s₀ s₂ :=
    Nat.Coprime.coprime_dvd_left ⟨y₀ ^ 2, hF0⟩
      (Nat.Coprime.coprime_dvd_right ⟨z₂ ^ 2, hF2⟩ hcop_half_F2)
  have hsf01 : Squarefree (s₀ * s₁) := (Nat.squarefree_mul hcop01).mpr ⟨hs₀_sf, hs₁_sf⟩
  have hsB_eq01 : sB = s₀ * s₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf01 hy_pos
    (Nat.mul_pos hy₀_pos hz₁_pos) hsB_eq_mul
  have ⟨hs₀_ge7, h231⟩ :=
    coprime_mod4_eq3_not_three_dvd_ge231_lbt hs₀_m4 h3ns0 hs₁_sf hs₁_m hF1_primes hcop01
  have h7161 :=
    coprime_mod4_eq3_not_three_dvd_mul_ge7161_lbt hs₀_m4 h3ns0 hs₁_sf hs₁_m hs₂_m hF1_primes
      hcop01 hcop02 hcop_s12
  have hsA_ge_s2 : s₂ ≤ sA := Nat.le_of_dvd hsA_pos hs₂_dvd_sA
  refine ⟨hs₀_ge7, by rw [hsB_eq01]; exact h231, ?_⟩
  rw [hPs, hsB_eq01]
  calc
    7161 ≤ s₀ * s₁ * s₂ := h7161
    _ = s₂ * (s₀ * s₁) := by ring
    _ ≤ sA * (s₀ * s₁) := Nat.mul_le_mul_right _ hsA_ge_s2

private theorem t1_case13_lbt {p r Q s₀ s₁ s₂ z₂ sA sB x s idx u : ℕ}
    (hp : p.Prime) (hQ2 : 2 ≤ Q) (hQ13 : Q % 24 = 13)
    (hs₂_pos : 0 < s₂) (hz₂_pos : 0 < z₂) (hsA_pos : 0 < sA) (hx_pos : 0 < x)
    (hidx_pos : 0 < idx)
    (hs₂_sf : Squarefree s₂) (hsA_sf : Squarefree sA)
    (hF2 : Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2)
    (hσk_eq : σ 1 (p ^ (r - 1)) * (Q ^ 2 + Q + 1) = sA * x ^ 2)
    (hs₀_mod12 : s₀ % 12 = ((Q + 1) / 2) % 12)
    (hs₁_mod24 : s₁ % 24 = (Q ^ 2 - Q + 1) % 24)
    (hs₂_mod24 : s₂ % 24 = (Q ^ 2 + Q + 1) % 24)
    (hF2_primes : ∀ q, q.Prime → q ∣ s₂ → q = 3 ∨ q % 6 = 1)
    (hcop01 : Nat.Coprime s₀ s₁) (hcop_s12 : Nat.Coprime s₁ s₂)
    (hcop_sAB : Nat.Coprime sA sB)
    (hsB_eq01 : sB = s₀ * s₁) (hPs : s = sA * sB) (hidx_eq : idx = s * u ^ 2)
    (hgcd_σr_F2_dvd3 : ∀ q, q.Prime → q ∣ σ 1 (p ^ (r - 1)) → q ∣ Q ^ 2 + Q + 1 → q = 3)
    (h3nr_dvd : ¬ (3 ∣ r) → s₂ ∣ sA) :
    s₀ % 12 = 7 ∧ 7 ≤ s₀ ∧ s₁ % 24 = 13 ∧ s₂ % 24 = 15 ∧
    13 ≤ s₁ ∧ 39 ≤ s₂ ∧ 1443 ≤ s₁ * s₂ ∧ 13 ≤ sA ∧ 91 ≤ sB ∧ 3367 ≤ s ∧
    2 ≤ omega sB ∧ 3 ≤ omega s ∧ 3 ≤ omega idx ∧
    (¬ (3 ∣ r) → 39 ≤ sA ∧ 10101 ≤ s) := by
  have hs₁_m : s₁ % 24 = 13 := by rw [hs₁_mod24, quad_sub_add_one_mod24_lbt hQ2 hQ13]; decide
  have hs₂_m : s₂ % 24 = 15 := by rw [hs₂_mod24, quad_add_add_one_mod24_lbt hQ13]; decide
  have hs₀_m12 : s₀ % 12 = 7 := by rw [hs₀_mod12]; omega
  have hs₀_ge7 : 7 ≤ s₀ := by omega
  have ⟨hs₁_ge13, hs₂_ge39, h1443⟩ :=
    coprime_mod24_eq13_eq15_mul_ge1443_lbt hs₂_sf hs₁_m hs₂_m hF2_primes hcop_s12
  have hsB_ge91 : 91 ≤ sB := by
    rw [hsB_eq01]
    exact le_trans (by decide : 91 ≤ 7 * 13) (Nat.mul_le_mul hs₀_ge7 hs₁_ge13)
  have h3_dvd_s2 : 3 ∣ s₂ := Nat.dvd_of_mod_eq_zero (by omega)
  set t₂ := s₂ / 3 with ht₂_def
  have hs2_eq_3t2 : s₂ = 3 * t₂ := (Nat.mul_div_cancel' h3_dvd_s2).symm
  have ht₂_ge13 : 13 ≤ t₂ := by omega
  have ht₂_ndvd3 : ¬ (3 ∣ t₂) := fun h3t ↦ by
    have h9s2 : 9 ∣ s₂ := by rw [hs2_eq_3t2]; rcases h3t with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩
    exact (by decide : ¬ IsUnit 3) (hs₂_sf 3 h9s2)
  have hcop_t2_σr : Nat.Coprime t₂ (σ 1 (p ^ (r - 1))) := by
    by_contra hncop
    have hgt1 : 1 < Nat.gcd t₂ (σ 1 (p ^ (r - 1))) := by
      have hpos := Nat.gcd_pos_of_pos_left (σ 1 (p ^ (r - 1))) (by omega : 0 < t₂)
      change Nat.gcd t₂ (σ 1 (p ^ (r - 1))) ≠ 1 at hncop
      omega
    set q := (Nat.gcd t₂ (σ 1 (p ^ (r - 1)))).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hq_t2 : q ∣ t₂ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hq_σr : q ∣ σ 1 (p ^ (r - 1)) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hq_F2 : q ∣ Q ^ 2 + Q + 1 :=
      dvd_trans hq_t2 (dvd_trans ⟨3, by rw [hs2_eq_3t2]; ring⟩ ⟨z₂ ^ 2, hF2⟩)
    exact ht₂_ndvd3 (hgcd_σr_F2_dvd3 q hq hq_σr hq_F2 ▸ hq_t2)
  have hσr_pos : 0 < σ 1 (p ^ (r - 1)) := by
    rw [sigma_one_prime_pow_eq_sum_lbt hp]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have ht₂_dvd_sA : t₂ ∣ sA :=
    dvd_sqfree_of_coprime_mul_sq_lbt hσr_pos hs₂_pos hz₂_pos hx_pos hs₂_sf hsA_sf
      hcop_t2_σr ⟨3, by rw [hs2_eq_3t2]; ring⟩ (by rw [← hF2, hσk_eq])
  have hsA_ge_t2 : t₂ ≤ sA := Nat.le_of_dvd hsA_pos ht₂_dvd_sA
  have hsA_ge13 : 13 ≤ sA := le_trans ht₂_ge13 hsA_ge_t2
  have h481 : 481 ≤ s₁ * t₂ := by
    have hmul : 3 * (s₁ * t₂) = s₁ * s₂ := by rw [hs2_eq_3t2]; ring
    omega
  have hPs_ge3367 : 3367 ≤ s := by
    rw [hPs, hsB_eq01]
    calc
      3367 = 7 * 481 := by decide
      _ ≤ s₀ * (s₁ * t₂) := Nat.mul_le_mul hs₀_ge7 h481
      _ = t₂ * (s₀ * s₁) := by ring
      _ ≤ sA * (s₀ * s₁) := Nat.mul_le_mul_right _ hsA_ge_t2
  have hω_sB : 2 ≤ omega sB := by
    rw [hsB_eq01, ← omega_ge_of_coprime_mul_lbt (by omega) (by omega) hcop01]
    have h1 := one_le_omega_of_gt_one_lbt (by omega : 1 < s₀)
    have h2 := one_le_omega_of_gt_one_lbt (by omega : 1 < s₁)
    omega
  have hω_Ps : 3 ≤ omega s := by
    rw [hPs, ← omega_ge_of_coprime_mul_lbt (by omega) (by omega) hcop_sAB]
    have h1 := one_le_omega_of_gt_one_lbt (by omega : 1 < sA)
    omega
  have hω_idx : 3 ≤ omega idx :=
    le_trans hω_Ps (omega_le_of_dvd_lbt hidx_pos.ne' ⟨u ^ 2, hidx_eq⟩)
  refine ⟨hs₀_m12, hs₀_ge7, hs₁_m, hs₂_m, hs₁_ge13, hs₂_ge39, h1443, hsA_ge13, hsB_ge91,
    hPs_ge3367, hω_sB, hω_Ps, hω_idx, ?_⟩
  intro h3nr
  have hs₂_dvd_sA := h3nr_dvd h3nr
  have hsA_ge_s2 : s₂ ≤ sA := Nat.le_of_dvd hsA_pos hs₂_dvd_sA
  have hsA_ge39 : 39 ≤ sA := le_trans hs₂_ge39 hsA_ge_s2
  refine ⟨hsA_ge39, ?_⟩
  rw [hPs, hsB_eq01]
  calc
    10101 = 7 * 1443 := by decide
    _ ≤ s₀ * (s₁ * s₂) := Nat.mul_le_mul hs₀_ge7 h1443
    _ = s₂ * (s₀ * s₁) := by ring
    _ ≤ sA * (s₀ * s₁) := Nat.mul_le_mul_right _ hsA_ge_s2

private theorem t1_case17_lbt {Q s₀ s₁ s₂ y₀ z₁ sA sB y s : ℕ}
    (hQ2 : 2 ≤ Q) (hQ17 : Q % 24 = 17)
    (hs₀_pos : 0 < s₀) (hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁)
    (hsA_pos : 0 < sA) (hy_pos : 0 < y)
    (hs₀_sf : Squarefree s₀) (hs₁_sf : Squarefree s₁) (hsB_sf : Squarefree sB)
    (hF0 : (Q + 1) / 2 = s₀ * y₀ ^ 2) (hF1 : Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2)
    (hsB_eq_mul : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2) (hPs : s = sA * sB)
    (hs₀_mod4 : s₀ % 4 = ((Q + 1) / 2) % 4)
    (hs₁_mod24 : s₁ % 24 = (Q ^ 2 - Q + 1) % 24)
    (hs₂_mod24 : s₂ % 24 = (Q ^ 2 + Q + 1) % 24)
    (hF1_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop_s12 : Nat.Coprime s₁ s₂)
    (hgcd_half_F1 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3)
    (hs₂_dvd_sA : s₂ ∣ sA) :
    s₀ % 4 = 1 ∧ (3 ∣ s₀ ↔ s₀ % 12 = 9) ∧ s₁ % 24 = 9 ∧ s₂ % 24 = 19 ∧
    57 ≤ s₁ ∧ 19 ≤ s₂ ∧ 2451 ≤ s₁ * s₂ ∧ 19 ≤ sA ∧ 57 ≤ sB ∧ 2451 ≤ s ∧
    (3 ∣ s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ s) := by
  have hs₁_m : s₁ % 24 = 9 := by rw [hs₁_mod24, quad_sub_add_one_mod24_lbt hQ2 hQ17]; decide
  have hs₂_m : s₂ % 24 = 19 := by rw [hs₂_mod24, quad_add_add_one_mod24_lbt hQ17]; decide
  have hs₀_m4 : s₀ % 4 = 1 := by rw [hs₀_mod4]; omega
  have hs₀_3iff : 3 ∣ s₀ ↔ s₀ % 12 = 9 := by
    constructor
    · intro h3; have := Nat.mod_eq_zero_of_dvd h3; omega
    · intro hm; exact Nat.dvd_of_mod_eq_zero (by omega)
  have ⟨hs₁_ge57, hs₂_ge19, h2451⟩ :=
    coprime_mod24_eq9_eq19_mul_ge2451_lbt hs₁_sf hs₁_m hs₂_m hF1_primes hcop_s12
  have hsA_ge_s2 : s₂ ≤ sA := Nat.le_of_dvd hsA_pos hs₂_dvd_sA
  have hsA_ge19 : 19 ≤ sA := le_trans hs₂_ge19 hsA_ge_s2
  have h3s0_branch : 3 ∣ s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ s := by
    intro h3s0
    have hs₀_m12 : s₀ % 12 = 9 := hs₀_3iff.mp h3s0
    have hs₀_ge21 : 21 ≤ s₀ := s0_mod12_eq9_sqfree_ge21_lbt hs₀_sf hs₀_m12
    have h3s1 : 3 ∣ s₁ := Nat.dvd_of_mod_eq_zero (by omega)
    set t₀ := s₀ / 3
    set t₁ := s₁ / 3
    have hs0_3t0 : s₀ = 3 * t₀ := (Nat.mul_div_cancel' h3s0).symm
    have hs1_3t1 : s₁ = 3 * t₁ := (Nat.mul_div_cancel' h3s1).symm
    have ht₀_ge7 : 7 ≤ t₀ := by omega
    have ht₁_ge19 : 19 ≤ t₁ := by omega
    have hcop_t01 : Nat.Coprime t₀ t₁ := by
      have hgcd3 : Nat.gcd s₀ s₁ = 3 := by
        have hd : Nat.gcd s₀ s₁ ∣ Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨y₀ ^ 2, hF0⟩)
            (dvd_trans (Nat.gcd_dvd_right _ _) ⟨z₁ ^ 2, hF1⟩)
        rw [hgcd_half_F1] at hd
        exact Nat.dvd_antisymm hd (Nat.dvd_gcd h3s0 h3s1)
      have hmul : 3 * Nat.gcd t₀ t₁ = 3 := by
        rw [← Nat.gcd_mul_left, ← hs0_3t0, ← hs1_3t1, hgcd3]
      omega
    have ht₀_sf : Squarefree t₀ := hs₀_sf.squarefree_of_dvd ⟨3, by rw [hs0_3t0]; ring⟩
    have ht₁_sf : Squarefree t₁ := hs₁_sf.squarefree_of_dvd ⟨3, by rw [hs1_3t1]; ring⟩
    have hsf_t01 : Squarefree (t₀ * t₁) := (Nat.squarefree_mul hcop_t01).mpr ⟨ht₀_sf, ht₁_sf⟩
    have hsB_eq_t01 : sB = t₀ * t₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf_t01 hy_pos
      (Nat.mul_pos (by decide : 0 < 3) (Nat.mul_pos hy₀_pos hz₁_pos)) (by
        rw [hsB_eq_mul, hs0_3t0, hs1_3t1]; ring)
    have hsB_ge133 : 133 ≤ sB := by
      rw [hsB_eq_t01]
      exact le_trans (by decide : 133 ≤ 7 * 19) (Nat.mul_le_mul ht₀_ge7 ht₁_ge19)
    have hPs_ge5719 : 5719 ≤ s := by
      rw [hPs, hsB_eq_t01]
      by_cases hs₁_eq57 : s₁ = 57
      · have h19_s1 : 19 ∣ s₁ := by rw [hs₁_eq57]; decide
        have h19_ns2 : ¬ (19 ∣ s₂) := fun h19 ↦ by
          have h19g : 19 ∣ Nat.gcd s₁ s₂ := Nat.dvd_gcd h19_s1 h19
          rw [hcop_s12.gcd_eq_one] at h19g
          exact absurd h19g (by decide)
        have hs₂_ge43 : 43 ≤ s₂ := by
          rcases mod24_eq19_cases_lbt hs₂_m with h | h
          · exact absurd (by rw [h]) h19_ns2
          · exact h
        calc
          5719 = 43 * (7 * 19) := by decide
          _ ≤ sA * (t₀ * t₁) := Nat.mul_le_mul (le_trans hs₂_ge43 hsA_ge_s2)
              (Nat.mul_le_mul ht₀_ge7 ht₁_ge19)
      · have hs₁_ge129 : 129 ≤ s₁ := by
          by_contra hlt
          have hcases : s₁ = 81 ∨ s₁ = 105 := by omega
          rcases hcases with rfl | rfl
          · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
          · rcases hF1_primes 5 (by norm_num) (by decide) with h | h <;> omega
        have ht₁_ge43 : 43 ≤ t₁ := by omega
        calc
          5719 = 19 * (7 * 43) := by decide
          _ ≤ sA * (t₀ * t₁) := Nat.mul_le_mul hsA_ge19 (Nat.mul_le_mul ht₀_ge7 ht₁_ge43)
    exact ⟨hs₀_ge21, hsB_ge133, hPs_ge5719⟩
  have hns0_branch : ¬ (3 ∣ s₀) → 57 ≤ sB ∧ 2451 ≤ s := by
    intro h3ns0
    have hcop01 : Nat.Coprime s₀ s₁ := by
      have hgcd3 : Nat.gcd s₀ s₁ ∣ 3 := by
        have hd : Nat.gcd s₀ s₁ ∣ Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨y₀ ^ 2, hF0⟩)
            (dvd_trans (Nat.gcd_dvd_right _ _) ⟨z₁ ^ 2, hF1⟩)
        rwa [hgcd_half_F1] at hd
      rcases (Nat.dvd_prime Nat.prime_three).mp hgcd3 with h1 | h3
      · exact h1
      · exact absurd (h3 ▸ Nat.gcd_dvd_left s₀ s₁) h3ns0
    have hsf01 : Squarefree (s₀ * s₁) := (Nat.squarefree_mul hcop01).mpr ⟨hs₀_sf, hs₁_sf⟩
    have hsB_eq01 : sB = s₀ * s₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf01 hy_pos
      (Nat.mul_pos hy₀_pos hz₁_pos) hsB_eq_mul
    refine ⟨by
      rw [hsB_eq01]
      exact le_trans (by decide : 57 ≤ 1 * 57) (Nat.mul_le_mul hs₀_pos hs₁_ge57), ?_⟩
    rw [hPs, hsB_eq01]
    calc
      2451 ≤ s₁ * s₂ := h2451
      _ = 1 * (s₂ * s₁) := by ring
      _ ≤ s₀ * (sA * s₁) := Nat.mul_le_mul hs₀_pos (Nat.mul_le_mul_right s₁ hsA_ge_s2)
      _ = sA * (s₀ * s₁) := by ring
  have hsB_ge57 : 57 ≤ sB := by
    by_cases h3s0 : 3 ∣ s₀
    · exact le_trans (by decide : 57 ≤ 133) (h3s0_branch h3s0).2.1
    · exact (hns0_branch h3s0).1
  have hPs_ge2451 : 2451 ≤ s := by
    by_cases h3s0 : 3 ∣ s₀
    · exact le_trans (by decide : 2451 ≤ 5719) (h3s0_branch h3s0).2.2
    · exact (hns0_branch h3s0).2
  exact ⟨hs₀_m4, hs₀_3iff, hs₁_m, hs₂_m, hs₁_ge57, hs₂_ge19, h2451, hsA_ge19, hsB_ge57, hPs_ge2451,
    h3s0_branch⟩

private theorem t1_p3_2_lbt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2)
    {Q s₀ s₁ s₂ y₀ z₁ sA sB x y : ℕ}
    (hQ_even2 : 2 ∣ Q + 1) (hQ3 : Q % 3 = 2)
    (hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁) (hsB_pos : 0 < sB) (hy_pos : 0 < y)
    (hs₀_sf : Squarefree s₀) (hs₁_sf : Squarefree s₁) (hsB_sf : Squarefree sB)
    (hF0 : (Q + 1) / 2 = s₀ * y₀ ^ 2) (hF1 : Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2)
    (hsB_eq_mul : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2)
    (hPs : P.s = sA * sB) (hPv : P.v = x * y)
    (hgcd_half_F1 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3)
    (h3s1 : 3 ∣ s₁) (h3nsA : ¬ (3 ∣ sA))
    (h651 : 651 ≤ s₁ * s₂)
    (hns0_57_2451 : ¬ (3 ∣ s₀) → 57 ≤ sB ∧ 2451 ≤ P.s) :
    3 ∣ y ∧ 3 ∣ P.v ∧ 3 ≤ y ∧ 3 ≤ P.v ∧ 651 ≤ s₁ * s₂ ∧
    (3 ∣ s₀ →
      Nat.gcd s₀ s₁ = 3 ∧ s₀ * s₁ = 9 * sB ∧ ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s) ∧ y = 3 * y₀ * z₁) ∧
    (¬ (3 ∣ s₀) →
      Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ 3 ∣ sB ∧ 3 ∣ P.s ∧ 3 ∣ y₀ ∧ y = y₀ * z₁ ∧
      9 ∣ P.m ∧ 2 ≤ P.m.factorization 3 ∧ n % 324 = 81 ∧ 57 ≤ sB ∧ 2451 ≤ P.s) := by
  have h3s0_part : 3 ∣ s₀ →
      Nat.gcd s₀ s₁ = 3 ∧ s₀ * s₁ = 9 * sB ∧ ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s) ∧ y = 3 * y₀ * z₁ := by
    intro h3s0
    have hgcd3 : Nat.gcd s₀ s₁ = 3 := by
      have hd : Nat.gcd s₀ s₁ ∣ Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨y₀ ^ 2, hF0⟩)
          (dvd_trans (Nat.gcd_dvd_right _ _) ⟨z₁ ^ 2, hF1⟩)
      rw [hgcd_half_F1] at hd
      exact Nat.dvd_antisymm hd (Nat.dvd_gcd h3s0 h3s1)
    set t₀ := s₀ / 3
    set t₁ := s₁ / 3
    have hs0_3t0 : s₀ = 3 * t₀ := (Nat.mul_div_cancel' h3s0).symm
    have hs1_3t1 : s₁ = 3 * t₁ := (Nat.mul_div_cancel' h3s1).symm
    have hcop_t01 : Nat.Coprime t₀ t₁ := by
      have hmul : 3 * Nat.gcd t₀ t₁ = 3 := by rw [← Nat.gcd_mul_left, ← hs0_3t0, ← hs1_3t1, hgcd3]
      omega
    have ht₀_sf : Squarefree t₀ := hs₀_sf.squarefree_of_dvd ⟨3, by rw [hs0_3t0]; ring⟩
    have ht₁_sf : Squarefree t₁ := hs₁_sf.squarefree_of_dvd ⟨3, by rw [hs1_3t1]; ring⟩
    have hsf_t01 : Squarefree (t₀ * t₁) := (Nat.squarefree_mul hcop_t01).mpr ⟨ht₀_sf, ht₁_sf⟩
    have hsB_eq_t01 : sB = t₀ * t₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf_t01 hy_pos
      (Nat.mul_pos (by decide : 0 < 3) (Nat.mul_pos hy₀_pos hz₁_pos)) (by
        rw [hsB_eq_mul, hs0_3t0, hs1_3t1]; ring)
    have h9sB : s₀ * s₁ = 9 * sB := by rw [hs0_3t0, hs1_3t1, hsB_eq_t01]; ring
    have h3nt0 : ¬ (3 ∣ t₀) := fun h ↦ (by decide : ¬ IsUnit 3) (hs₀_sf 3 (by
      rw [hs0_3t0]; rcases h with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩))
    have h3nt1 : ¬ (3 ∣ t₁) := fun h ↦ (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by
      rw [hs1_3t1]; rcases h with ⟨w, hw⟩; exact ⟨w, by rw [hw]; ring⟩))
    have h3nsB : ¬ (3 ∣ sB) := fun h ↦ by
      rw [hsB_eq_t01] at h
      rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
      · exact h3nt0 h1
      · exact h3nt1 h2
    have h3nPs : ¬ (3 ∣ P.s) := fun h ↦ by
      rw [hPs] at h
      rcases Nat.prime_three.dvd_mul.mp h with h1 | h2
      · exact h3nsA h1
      · exact h3nsB h2
    have hy_eq3 : y = 3 * y₀ * z₁ := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hsB_pos (by
      have h1 : 9 * (sB * y ^ 2) = 9 * (sB * (3 * y₀ * z₁) ^ 2) := by
        calc
          9 * (sB * y ^ 2) = 9 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by rw [hsB_eq_mul]
          _ = 9 * ((9 * sB) * (y₀ * z₁) ^ 2) := by rw [h9sB]
          _ = 9 * (sB * (3 * y₀ * z₁) ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) h1))
    exact ⟨hgcd3, h9sB, h3nsB, h3nPs, hy_eq3⟩
  have h3ns0_part : ¬ (3 ∣ s₀) →
      Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ 3 ∣ sB ∧ 3 ∣ P.s ∧ 3 ∣ y₀ ∧ y = y₀ * z₁ ∧
      9 ∣ P.m ∧ 2 ≤ P.m.factorization 3 ∧ n % 324 = 81 ∧ 57 ≤ sB ∧ 2451 ≤ P.s := by
    intro h3ns0
    have hcop01 : Nat.Coprime s₀ s₁ := by
      have hgcd3 : Nat.gcd s₀ s₁ ∣ 3 := by
        have hd : Nat.gcd s₀ s₁ ∣ Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ⟨y₀ ^ 2, hF0⟩)
            (dvd_trans (Nat.gcd_dvd_right _ _) ⟨z₁ ^ 2, hF1⟩)
        rwa [hgcd_half_F1] at hd
      rcases (Nat.dvd_prime Nat.prime_three).mp hgcd3 with h1 | h3
      · exact h1
      · exact absurd (h3 ▸ Nat.gcd_dvd_left s₀ s₁) h3ns0
    have hsf01 : Squarefree (s₀ * s₁) := (Nat.squarefree_mul hcop01).mpr ⟨hs₀_sf, hs₁_sf⟩
    have hsB_eq01 : sB = s₀ * s₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf01 hy_pos
      (Nat.mul_pos hy₀_pos hz₁_pos) hsB_eq_mul
    have h3sB : 3 ∣ sB := by rw [hsB_eq01]; exact dvd_mul_of_dvd_right h3s1 s₀
    have h3Ps : 3 ∣ P.s := by rw [hPs]; exact dvd_mul_of_dvd_right h3sB sA
    have h3_half : 3 ∣ (Q + 1) / 2 := by
      have h2 : 2 * ((Q + 1) / 2) = Q + 1 := Nat.mul_div_cancel' hQ_even2
      have h3Q1 : 3 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (h2.symm ▸ h3Q1)
    have h3y0 : 3 ∣ y₀ := by
      rw [hF0] at h3_half
      rcases Nat.prime_three.dvd_mul.mp h3_half with h | h
      · exact absurd h h3ns0
      · exact Nat.prime_three.dvd_of_dvd_pow h
    have hy_eq01 : y = y₀ * z₁ := eq_sqrt_of_sq_eq_lbt
      (Nat.eq_of_mul_eq_mul_left hsB_pos (by rw [hsB_eq_mul, ← hsB_eq01]))
    have h3y : 3 ∣ y := by rw [hy_eq01]; exact dvd_mul_of_dvd_left h3y0 z₁
    have h3Pv : 3 ∣ P.v := by rw [hPv]; exact dvd_mul_of_dvd_right h3y x
    have h9m : 9 ∣ P.m := by
      change 9 ∣ P.s * P.u * P.v
      rcases h3Ps with ⟨a, ha⟩
      rcases h3Pv with ⟨b, hb⟩
      exact ⟨a * P.u * b, by rw [ha, hb]; ring⟩
    have hfm3 : 2 ≤ P.m.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (m_pos_lbt P).ne').mp h9m
    have hn324 : n % 324 = 81 :=
      (alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3).2.2.2.2.2.2.2.2 hfm3
    have h57_2451 := hns0_57_2451 h3ns0
    exact ⟨hcop01, hsB_eq01, h3sB, h3Ps, h3y0, hy_eq01, h9m, hfm3, hn324, h57_2451.1, h57_2451.2⟩
  have h3y : 3 ∣ y := by
    by_cases h3s0 : 3 ∣ s₀
    · rw [(h3s0_part h3s0).2.2.2.2]; exact ⟨y₀ * z₁, by ring⟩
    · have hy0 := (h3ns0_part h3s0).2.2.2.2.1
      rw [(h3ns0_part h3s0).2.2.2.2.2.1]
      exact dvd_mul_of_dvd_left hy0 z₁
  have h3Pv : 3 ∣ P.v := by rw [hPv]; exact dvd_mul_of_dvd_right h3y x
  exact ⟨h3y, h3Pv, Nat.le_of_dvd hy_pos h3y, Nat.le_of_dvd P.hv_pos h3Pv, h651, h3s0_part, h3ns0_part⟩

/-! ### Bloc 1 — Structure `100 % ℕ` : mod 24, mod 3, couplage Run #3 et branche `¬ (3 ∣ k)` -/

/-- **[Bloc 1 — `T1` (100 % `ℕ`)]** Scission complète modulo `24` (`p % 24 ∈ {1, 5, 13, 17}`)
et dichotomie modulo `3` (`3 ∣ y ∧ 3 ∣ P.v`, `3 ∣ s₀` vs `¬ (3 ∣ s₀)`) sur la 3-factorisation
de `σ 1 (P.p ^ P.α) / 2` pour tout `5 ≤ P.α` avec `3 ∣ (P.α + 1) / 2`. -/
theorem alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let k := (P.α + 1) / 2
    let r := k / 3
    let Q := P.p ^ r
    (P.p % 24 = 1 ∨ P.p % 24 = 5 ∨ P.p % 24 = 13 ∨ P.p % 24 = 17) ∧ Q % 24 = P.p % 24 ∧
    ∀ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
      0 < s₀ → 0 < s₁ → 0 < s₂ → 0 < y₀ → 0 < z₁ → 0 < z₂ →
      0 < sA → 0 < sB → 0 < x → 0 < y →
      Squarefree s₀ → Squarefree s₁ → Squarefree s₂ → Squarefree sA → Squarefree sB →
      (Q + 1) / 2 = s₀ * y₀ ^ 2 → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      P.s = sA * sB → P.v = x * y →
      (¬ (3 ∣ z₁) ∧ ¬ (3 ∣ z₂) ∧ z₁ ^ 2 % 24 = 1 ∧ z₂ ^ 2 % 24 = 1) ∧
      (219 ≤ s₁ * s₂ ∧ 217 ≤ P.s ∧ 217 ≤ radical P.index) ∧
      (P.p % 24 = 1 →
        s₀ % 12 = 1 ∧ s₀ % 4 = 1 ∧ s₁ % 24 = 1 ∧ s₂ % 24 = 3 ∧
        73 ≤ s₁ ∧ 3 ≤ s₂ ∧ 219 ≤ s₁ * s₂ ∧ 73 ≤ sB ∧ 3 ≤ sA ∧ 219 ≤ P.s) ∧
      (P.p % 24 = 5 →
        s₀ % 4 = 3 ∧ 3 ≤ s₀ ∧ s₁ % 24 = 21 ∧ s₂ % 24 = 7 ∧
        21 ≤ s₁ ∧ 7 ≤ s₂ ∧ 651 ≤ s₁ * s₂ ∧ 7 ≤ sA ∧ 7 ≤ sB ∧ 217 ≤ P.s ∧
        (¬ (3 ∣ s₀) → 7 ≤ s₀ ∧ 231 ≤ sB ∧ 7161 ≤ P.s)) ∧
      (P.p % 24 = 13 →
        s₀ % 12 = 7 ∧ 7 ≤ s₀ ∧ s₁ % 24 = 13 ∧ s₂ % 24 = 15 ∧
        13 ≤ s₁ ∧ 39 ≤ s₂ ∧ 1443 ≤ s₁ * s₂ ∧ 13 ≤ sA ∧ 91 ≤ sB ∧ 3367 ≤ P.s ∧
        2 ≤ omega sB ∧ 3 ≤ omega P.s ∧ 3 ≤ omega P.index ∧
        (¬ (3 ∣ r) → 39 ≤ sA ∧ 10101 ≤ P.s)) ∧
      (P.p % 24 = 17 →
        s₀ % 4 = 1 ∧ (3 ∣ s₀ ↔ s₀ % 12 = 9) ∧ s₁ % 24 = 9 ∧ s₂ % 24 = 19 ∧
        57 ≤ s₁ ∧ 19 ≤ s₂ ∧ 2451 ≤ s₁ * s₂ ∧ 19 ≤ sA ∧ 57 ≤ sB ∧ 2451 ≤ P.s ∧
        (3 ∣ s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ P.s)) ∧
      (P.p % 3 = 1 → Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧ 73 ≤ sB ∧ 219 ≤ P.s) ∧
      (P.p % 3 = 2 →
        3 ∣ y ∧ 3 ∣ P.v ∧ 3 ≤ y ∧ 3 ≤ P.v ∧ 651 ≤ s₁ * s₂ ∧
        (3 ∣ s₀ →
          Nat.gcd s₀ s₁ = 3 ∧ s₀ * s₁ = 9 * sB ∧ ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s) ∧ y = 3 * y₀ * z₁) ∧
        (¬ (3 ∣ s₀) →
          Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ 3 ∣ sB ∧ 3 ∣ P.s ∧ 3 ∣ y₀ ∧ y = y₀ * z₁ ∧
          9 ∣ P.m ∧ 2 ≤ P.m.factorization 3 ∧ n % 324 = 81 ∧ 57 ≤ sB ∧ 2451 ≤ P.s)) := by
  intro k r Q
  have hp5 : 5 ≤ P.p := hp5_lbt P
  have hp_ndvd3 : ¬ (3 ∣ P.p) := fun h3p ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3p
    omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hp24 : P.p % 24 = 1 ∨ P.p % 24 = 5 ∨ P.p % 24 = 13 ∨ P.p % 24 = 17 := by
    have h4 := P.hp4
    have h3 : P.p % 3 ≠ 0 := fun h ↦ hp_ndvd3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
  dsimp only at h3f
  rcases h3f with ⟨hr_odd, hr1, h3r, hα_eq, hQ4, hQ3, hσk_eq, hpk_eq, _,
    hcop_σr_half, hcop_σr_F1, hcop_half_F2, hcop_F1_F2, hgcd_half_F1,
    s₀', s₁', s₂', y₀', z₁', z₂', sA', sB', x', y',
    hs₀'_pos, hs₁'_pos, hs₂'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos,
    hsA'_pos, hsB'_pos, hx'_pos, hy'_pos,
    hs₀'_sf, hs₁'_sf, hs₂'_sf, hsA'_sf, hsB'_sf, hcop_s12', hcop_sAB',
    hF0', hF1', hF2', hσk', hpk', hPs', hPv',
    hs12_dvd_3s', hs12_dvd_3rad', hs₁'_ge13, hs₂'_ge3, hs12'_ge39, hω12',
    hsA'_ge3, hsB'_ge7, _, _, _, _, _, _, _, _, hp3_1', hp3_2'⟩
  have hQ24 : Q % 24 = P.p % 24 := pow_odd_mod_twentyfour_lbt hp_odd hp_ndvd3 hr_odd
  refine ⟨hp24, hQ24, ?_⟩
  intro s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
    hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos hx_pos hy_pos
    hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf hF0 hF1 hF2 hσk hpk hPs hPv
  -- Identify all parameters with the canonical witnesses from alpha_mod_six_eq_five_three_factorization
  have hs₀_eq : s₀ = s₀' := eq_of_squarefree_mul_sq_eq_lbt hs₀_sf hs₀'_sf hy₀_pos hy₀'_pos (hF0.symm.trans hF0')
  have hs₁_eq : s₁ = s₁' := eq_of_squarefree_mul_sq_eq_lbt hs₁_sf hs₁'_sf hz₁_pos hz₁'_pos (hF1.symm.trans hF1')
  have hs₂_eq : s₂ = s₂' := eq_of_squarefree_mul_sq_eq_lbt hs₂_sf hs₂'_sf hz₂_pos hz₂'_pos (hF2.symm.trans hF2')
  have hsA_eq : sA = sA' := eq_of_squarefree_mul_sq_eq_lbt hsA_sf hsA'_sf hx_pos hx'_pos (hσk.symm.trans hσk')
  have hsB_eq : sB = sB' := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsB'_sf hy_pos hy'_pos (by
    have h2 : 2 * (sB * y ^ 2) = 2 * (sB' * y' ^ 2) := by
      have h := hpk.symm.trans hpk'
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2)
  have hy₀_eq : y₀ = y₀' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hs₀_pos (by rw [← hF0, hF0', hs₀_eq]))
  have hz₁_eq : z₁ = z₁' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hs₁_pos (by rw [← hF1, hF1', hs₁_eq]))
  have hz₂_eq : z₂ = z₂' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hs₂_pos (by rw [← hF2, hF2', hs₂_eq]))
  have hx_eq : x = x' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hsA_pos (by rw [← hσk, hσk', hsA_eq]))
  have hy_eq : y = y' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hsB_pos (by
    have h2 : 2 * (sB * y ^ 2) = 2 * (sB * y' ^ 2) := by
      have h := hpk.symm.trans hpk'
      rw [hsB_eq] at h ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2))
  subst hs₀_eq hs₁_eq hs₂_eq hsA_eq hsB_eq hy₀_eq hz₁_eq hz₂_eq hx_eq hy_eq
  have hQ5 : 5 ≤ Q := by
    calc
      5 ≤ P.p := hp5
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos hr1
  have hQ2 : 2 ≤ Q := by omega
  have hquad := quad_pm_self_add_one_not_square_and_bounds Q hQ2 hQ4
  rcases hquad with ⟨_, _, hF1_odd, hF2_odd, _, _, hprimes_F, hQ3_1, hQ3_2, _⟩
  have hz₁_odd : Odd z₁ := odd_of_dvd_odd_lbt hF1_odd ⟨s₁ * z₁, by rw [hF1]; ring⟩
  have hz₂_odd : Odd z₂ := odd_of_dvd_odd_lbt hF2_odd ⟨s₂ * z₂, by rw [hF2]; ring⟩
  have hF1_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1 := fun q hq hqs₁ ↦
    hprimes_F q hq (Or.inl (dvd_trans hqs₁ ⟨z₁ ^ 2, hF1⟩))
  have hF2_primes : ∀ q, q.Prime → q ∣ s₂ → q = 3 ∨ q % 6 = 1 := fun q hq hqs₂ ↦
    hprimes_F q hq (Or.inr (dvd_trans hqs₂ ⟨z₂ ^ 2, hF2⟩))
  have hz₁_ndvd3 : ¬ (3 ∣ z₁) := fun h3z ↦ by
    have h9 : 9 ∣ Q ^ 2 - Q + 1 := by
      rcases h3z with ⟨t, rfl⟩
      exact ⟨s₁ * t ^ 2, by rw [hF1]; ring⟩
    rcases hp24 with h | h | h | h
    · have hQ3' : Q % 3 = 1 := by omega
      exact (hQ3_1 hQ3').1 (dvd_trans (by decide : 3 ∣ 9) h9)
    · have hQ3' : Q % 3 = 2 := by omega
      have h9m := (hQ3_2 hQ3').2
      have := Nat.mod_eq_zero_of_dvd h9
      omega
    · have hQ3' : Q % 3 = 1 := by omega
      exact (hQ3_1 hQ3').1 (dvd_trans (by decide : 3 ∣ 9) h9)
    · have hQ3' : Q % 3 = 2 := by omega
      have h9m := (hQ3_2 hQ3').2
      have := Nat.mod_eq_zero_of_dvd h9
      omega
  have hz₂_ndvd3 : ¬ (3 ∣ z₂) := fun h3z ↦ by
    have h9 : 9 ∣ Q ^ 2 + Q + 1 := by
      rcases h3z with ⟨t, rfl⟩
      exact ⟨s₂ * t ^ 2, by rw [hF2]; ring⟩
    rcases hp24 with h | h | h | h
    · have hQ3' : Q % 3 = 1 := by omega
      have h9m := (hQ3_1 hQ3').2
      have := Nat.mod_eq_zero_of_dvd h9
      omega
    · have hQ3' : Q % 3 = 2 := by omega
      exact (hQ3_2 hQ3').1 (dvd_trans (by decide : 3 ∣ 9) h9)
    · have hQ3' : Q % 3 = 1 := by omega
      have h9m := (hQ3_1 hQ3').2
      have := Nat.mod_eq_zero_of_dvd h9
      omega
    · have hQ3' : Q % 3 = 2 := by omega
      exact (hQ3_2 hQ3').1 (dvd_trans (by decide : 3 ∣ 9) h9)
  have hz₁_sq24 : z₁ ^ 2 % 24 = 1 := sq_mod_twentyfour_of_odd_not_three_dvd_lbt hz₁_odd hz₁_ndvd3
  have hz₂_sq24 : z₂ ^ 2 % 24 = 1 := sq_mod_twentyfour_of_odd_not_three_dvd_lbt hz₂_odd hz₂_ndvd3
  have hs₁_mod24 : s₁ % 24 = (Q ^ 2 - Q + 1) % 24 := by
    rw [hF1, Nat.mul_mod, hz₁_sq24, mul_one, Nat.mod_mod]
  have hs₂_mod24 : s₂ % 24 = (Q ^ 2 + Q + 1) % 24 := by
    rw [hF2, Nat.mul_mod, hz₂_sq24, mul_one, Nat.mod_mod]
  -- Core relation sB * y^2 = s₀ * s₁ * (y₀ * z₁)^2
  have hQ_even2 : 2 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hsB_eq_mul : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 := by
    have h1 : 2 * (sB * y ^ 2) = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by
      calc
        2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
        _ = P.p ^ k + 1 := hpk.symm
        _ = (Q + 1) * (Q ^ 2 - Q + 1) := hpk_eq
        _ = (2 * ((Q + 1) / 2)) * (Q ^ 2 - Q + 1) := by rw [Nat.mul_div_cancel' hQ_even2]
        _ = (2 * (s₀ * y₀ ^ 2)) * (s₁ * z₁ ^ 2) := by rw [hF0, hF1]
        _ = 2 * (s₀ * s₁ * (y₀ * z₁) ^ 2) := by ring
    omega
  have hy₀_odd : Odd y₀ := by
    have hhalf_odd : Odd ((Q + 1) / 2) := Nat.odd_iff.mpr (by omega)
    exact odd_of_dvd_odd_lbt hhalf_odd ⟨s₀ * y₀, by rw [hF0]; ring⟩
  have hs₀_odd : Odd s₀ := by
    have hhalf_odd : Odd ((Q + 1) / 2) := Nat.odd_iff.mpr (by omega)
    exact odd_of_dvd_odd_lbt hhalf_odd ⟨y₀ ^ 2, hF0⟩
  have hy₀_sq4 : y₀ ^ 2 % 4 = 1 := by
    have h2 : y₀ % 2 = 1 := Nat.odd_iff.mp hy₀_odd
    rw [sq, Nat.mul_mod]
    have : y₀ % 4 = 1 ∨ y₀ % 4 = 3 := by omega
    rcases this with h | h <;> simp only [h]
  have hs₀_mod4 : s₀ % 4 = ((Q + 1) / 2) % 4 := by
    rw [hF0, Nat.mul_mod, hy₀_sq4, mul_one, Nat.mod_mod]
  -- Helper: coprime s₀ and s₁ when P.p % 3 = 1
  have hp3_1_struct : P.p % 3 = 1 →
      Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ := by
    intro hp31
    have hgcd1 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 1 := by
      rw [hgcd_half_F1]
      simp only [show ¬ (P.p % 3 = 2) by omega, ↓reduceIte]
    have hcop01 : Nat.Coprime s₀ s₁ :=
      Nat.Coprime.coprime_dvd_left ⟨y₀ ^ 2, hF0⟩ (Nat.Coprime.coprime_dvd_right ⟨z₁ ^ 2, hF1⟩ hgcd1)
    have hsf01 : Squarefree (s₀ * s₁) := (Nat.squarefree_mul hcop01).mpr ⟨hs₀_sf, hs₁_sf⟩
    have hsB_eq01 : sB = s₀ * s₁ := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsf01 hy_pos
      (Nat.mul_pos hy₀_pos hz₁_pos) hsB_eq_mul
    have hy_eq01 : y = y₀ * z₁ := eq_sqrt_of_sq_eq_lbt
      (Nat.eq_of_mul_eq_mul_left hsB_pos (by rw [hsB_eq_mul, ← hsB_eq01]))
    exact ⟨hcop01, hsB_eq01, hy_eq01⟩
  -- Helper: mod 12 of s₀ when P.p % 3 = 1
  have hs₀_mod12_of_p31 : P.p % 3 = 1 → s₀ % 12 = ((Q + 1) / 2) % 12 := by
    intro hp31
    have hhalf_ndvd3 : ¬ (3 ∣ (Q + 1) / 2) := fun h3 ↦ by
      have : 3 ∣ Q + 1 := dvd_trans h3 (Nat.div_dvd_of_dvd hQ_even2)
      omega
    have hy₀_ndvd3 : ¬ (3 ∣ y₀) := fun h3y ↦ hhalf_ndvd3 (dvd_trans h3y ⟨s₀ * y₀, by rw [hF0]; ring⟩)
    have hy₀_sq24 : y₀ ^ 2 % 24 = 1 := sq_mod_twentyfour_of_odd_not_three_dvd_lbt hy₀_odd hy₀_ndvd3
    have hy₀_sq12 : y₀ ^ 2 % 12 = 1 := by omega
    rw [hF0, Nat.mul_mod, hy₀_sq12, mul_one, Nat.mod_mod]
  -- Helper: coprime t₂ = s₂ / 3 with σ 1 (P.p ^ (r - 1)) when P.p % 3 = 1
  have hgcd_σr_F2_dvd3 : P.p % 3 = 1 → ∀ q, q.Prime → q ∣ σ 1 (P.p ^ (r - 1)) → q ∣ Q ^ 2 + Q + 1 → q = 3 := by
    intro hp31 q hq hqσ hqF2
    have hQm1 : (P.p - 1) * σ 1 (P.p ^ (r - 1)) + 1 = Q := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (r - 1)
      have hr_eq : r - 1 + 1 = r := by omega
      rw [hr_eq] at h1
      omega
    have hq_Qm1 : q ∣ Q - 1 := by
      have hsub : Q - 1 = (P.p - 1) * σ 1 (P.p ^ (r - 1)) := by omega
      rw [hsub]
      exact dvd_mul_of_dvd_right hqσ (P.p - 1)
    have hF2_split : Q ^ 2 + Q + 1 = (Q - 1) * (Q + 2) + 3 := by
      zify [(by omega : 1 ≤ Q)]; ring
    have hq3 : q ∣ 3 := by
      have h1 : q ∣ (Q - 1) * (Q + 2) := dvd_mul_of_dvd_left hq_Qm1 (Q + 2)
      rw [hF2_split] at hqF2
      exact (Nat.dvd_add_right h1).mp hqF2
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
  have hcase1 : P.p % 24 = 1 →
      s₀ % 12 = 1 ∧ s₀ % 4 = 1 ∧ s₁ % 24 = 1 ∧ s₂ % 24 = 3 ∧
      73 ≤ s₁ ∧ 3 ≤ s₂ ∧ 219 ≤ s₁ * s₂ ∧ 73 ≤ sB ∧ 3 ≤ sA ∧ 219 ≤ P.s := by
    intro hp1
    have ⟨_, hsB_eq01, _⟩ := hp3_1_struct (by omega)
    exact t1_case1_lbt hQ2 (by omega) hs₀_pos hs₁_sf hs₁'_ge13 hs₂'_ge3 hsA'_ge3
      (hs₀_mod12_of_p31 (by omega)) hs₁_mod24 hs₂_mod24 hsB_eq01 hPs
  have hcase5 : P.p % 24 = 5 →
      s₀ % 4 = 3 ∧ 3 ≤ s₀ ∧ s₁ % 24 = 21 ∧ s₂ % 24 = 7 ∧
      21 ≤ s₁ ∧ 7 ≤ s₂ ∧ 651 ≤ s₁ * s₂ ∧ 7 ≤ sA ∧ 7 ≤ sB ∧ 217 ≤ P.s ∧
      (¬ (3 ∣ s₀) → 7 ≤ s₀ ∧ 231 ≤ sB ∧ 7161 ≤ P.s) := by
    intro hp5m
    have ⟨_, _, hs₂_dvd_sA, hsA_ge7, _, _⟩ := hp3_2' (by omega)
    have hgcd3 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3 := by
      rw [hgcd_half_F1]; simp only [show P.p % 3 = 2 by omega, ↓reduceIte]
    exact t1_case5_lbt hQ2 (by omega) hs₀_pos hy₀_pos hz₁_pos hsA_pos hy_pos P.hs_pos
      hs₀_sf hs₁_sf hsB_sf hF0 hF1 hF2 hsB_eq_mul hPs hs₀_mod4 hs₁_mod24 hs₂_mod24
      hF1_primes hcop_s12' hcop_half_F2 hgcd3 hs12_dvd_3s' hs₂_dvd_sA hsA_ge7 hsB'_ge7
  have hcase13 : P.p % 24 = 13 →
      s₀ % 12 = 7 ∧ 7 ≤ s₀ ∧ s₁ % 24 = 13 ∧ s₂ % 24 = 15 ∧
      13 ≤ s₁ ∧ 39 ≤ s₂ ∧ 1443 ≤ s₁ * s₂ ∧ 13 ≤ sA ∧ 91 ≤ sB ∧ 3367 ≤ P.s ∧
      2 ≤ omega sB ∧ 3 ≤ omega P.s ∧ 3 ≤ omega P.index ∧
      (¬ (3 ∣ r) → 39 ≤ sA ∧ 10101 ≤ P.s) := by
    intro hp13
    have ⟨hcop01, hsB_eq01, _⟩ := hp3_1_struct (by omega)
    exact t1_case13_lbt P.hp_prime hQ2 (by omega) hs₂_pos hz₂_pos hsA_pos hx_pos
      (index_pos_lbt P) hs₂_sf hsA_sf hF2 (by rw [← hσk_eq, hσk])
      (hs₀_mod12_of_p31 (by omega)) hs₁_mod24 hs₂_mod24 hF2_primes hcop01 hcop_s12' hcop_sAB'
      hsB_eq01 hPs rfl (hgcd_σr_F2_dvd3 (by omega))
      (fun h3nr ↦ ((hp3_1' (by omega)).2.2.1 h3nr).1)
  have hcase17 : P.p % 24 = 17 →
      s₀ % 4 = 1 ∧ (3 ∣ s₀ ↔ s₀ % 12 = 9) ∧ s₁ % 24 = 9 ∧ s₂ % 24 = 19 ∧
      57 ≤ s₁ ∧ 19 ≤ s₂ ∧ 2451 ≤ s₁ * s₂ ∧ 19 ≤ sA ∧ 57 ≤ sB ∧ 2451 ≤ P.s ∧
      (3 ∣ s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ P.s) := by
    intro hp17
    have ⟨_, _, hs₂_dvd_sA, _, _, _⟩ := hp3_2' (by omega)
    have hgcd3 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3 := by
      rw [hgcd_half_F1]; simp only [show P.p % 3 = 2 by omega, ↓reduceIte]
    exact t1_case17_lbt hQ2 (by omega) hs₀_pos hy₀_pos hz₁_pos hsA_pos hy_pos
      hs₀_sf hs₁_sf hsB_sf hF0 hF1 hsB_eq_mul hPs hs₀_mod4 hs₁_mod24 hs₂_mod24
      hF1_primes hcop_s12' hgcd3 hs₂_dvd_sA
  have hglobal_bounds : 219 ≤ s₁ * s₂ ∧ 217 ≤ P.s ∧ 217 ≤ radical P.index := by
    have hPs_dvd_rad : P.s ∣ radical P.index := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
    have hrad_pos : 0 < radical P.index := radical_pos_lbt P.index
    have hPs_le_rad : P.s ≤ radical P.index := Nat.le_of_dvd hrad_pos hPs_dvd_rad
    rcases hp24 with h | h | h | h
    · have hc := hcase1 h
      exact ⟨hc.2.2.2.2.2.2.1, le_trans (by decide) hc.2.2.2.2.2.2.2.2.2,
        le_trans (le_trans (by decide) hc.2.2.2.2.2.2.2.2.2) hPs_le_rad⟩
    · have hc := hcase5 h
      exact ⟨le_trans (by decide) hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
        le_trans hc.2.2.2.2.2.2.2.2.2.1 hPs_le_rad⟩
    · have hc := hcase13 h
      exact ⟨le_trans (by decide) hc.2.2.2.2.2.2.1, le_trans (by decide) hc.2.2.2.2.2.2.2.2.2.1,
        le_trans (le_trans (by decide) hc.2.2.2.2.2.2.2.2.2.1) hPs_le_rad⟩
    · have hc := hcase17 h
      exact ⟨le_trans (by decide) hc.2.2.2.2.2.2.1, le_trans (by decide) hc.2.2.2.2.2.2.2.2.2.1,
        le_trans (le_trans (by decide) hc.2.2.2.2.2.2.2.2.2.1) hPs_le_rad⟩
  have hp3_1_all : P.p % 3 = 1 →
      Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧ 73 ≤ sB ∧ 219 ≤ P.s := by
    intro hp31
    have ⟨hcop01, hsB_eq01, hy_eq01⟩ := hp3_1_struct hp31
    rcases hp24 with h | h | h | h
    · have hc := hcase1 h
      exact ⟨hcop01, hsB_eq01, hy_eq01, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩
    · omega
    · have hc := hcase13 h
      exact ⟨hcop01, hsB_eq01, hy_eq01, le_trans (by decide) hc.2.2.2.2.2.2.2.2.1,
        le_trans (by decide) hc.2.2.2.2.2.2.2.2.2.1⟩
    · omega
  have hp3_2_all : P.p % 3 = 2 →
      3 ∣ y ∧ 3 ∣ P.v ∧ 3 ≤ y ∧ 3 ≤ P.v ∧ 651 ≤ s₁ * s₂ ∧
      (3 ∣ s₀ →
        Nat.gcd s₀ s₁ = 3 ∧ s₀ * s₁ = 9 * sB ∧ ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s) ∧ y = 3 * y₀ * z₁) ∧
      (¬ (3 ∣ s₀) →
        Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ 3 ∣ sB ∧ 3 ∣ P.s ∧ 3 ∣ y₀ ∧ y = y₀ * z₁ ∧
        9 ∣ P.m ∧ 2 ≤ P.m.factorization 3 ∧ n % 324 = 81 ∧ 57 ≤ sB ∧ 2451 ≤ P.s) := by
    intro hp32
    have ⟨h3s1, _, _, _, h3nsA, _⟩ := hp3_2' hp32
    have hgcd3 : Nat.gcd ((Q + 1) / 2) (Q ^ 2 - Q + 1) = 3 := by
      rw [hgcd_half_F1]; simp only [hp32, ↓reduceIte]
    have h651 : 651 ≤ s₁ * s₂ := by
      rcases hp24 with h | h | h | h
      · omega
      · exact (hcase5 h).2.2.2.2.2.2.1
      · omega
      · exact le_trans (by decide) (hcase17 h).2.2.2.2.2.2.1
    have hns0_57_2451 : ¬ (3 ∣ s₀) → 57 ≤ sB ∧ 2451 ≤ P.s := by
      intro h3ns0
      rcases hp24 with h | h | h | h
      · omega
      · have hc := (hcase5 h).2.2.2.2.2.2.2.2.2.2 h3ns0
        exact ⟨le_trans (by decide) hc.2.1, le_trans (by decide) hc.2.2⟩
      · omega
      · have hc := hcase17 h
        exact ⟨hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1⟩
    exact t1_p3_2_lbt hodd hperf P hα5 hk3 hQ_even2 (by omega) hy₀_pos hz₁_pos hsB_pos hy_pos
      hs₀_sf hs₁_sf hsB_sf hF0 hF1 hsB_eq_mul hPs hPv hgcd3 h3s1 h3nsA h651 hns0_57_2451
  exact ⟨⟨hz₁_ndvd3, hz₂_ndvd3, hz₁_sq24, hz₂_sq24⟩, hglobal_bounds,
    hcase1, hcase5, hcase13, hcase17, hp3_1_all, hp3_2_all⟩

/-- **[Bloc 1 — `T2` (100 % `ℕ`)]** Couplage du Verrou B (`5 ≤ P.α`) avec les acquis Run #3 :
`15 * P.s ≤ P.m`, `57915 ≤ P.m`, `19538715893697 ≤ n`, `2 * ω(n) + 7 ≤ Ω(n)`, `17 ≤ Ω(n)`,
et renforcements sur `3 ∣ (P.α + 1) / 2` (`217 ≤ P.s`, `5 * (s₁ * s₂) ≤ P.m`, `P.p % 7 ≠ 1 → 6 ≤ ω`). -/
theorem alpha_ge_five_lock_b_run3_coupling
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    15 * P.s ≤ P.m ∧ 57915 ≤ P.m ∧ 19538715893697 ≤ n ∧
    2 * omega n + 7 ≤ bigOmega n ∧ 17 ≤ bigOmega n ∧
    (¬ (5 ∣ n) → 6 ≤ omega n ∧ 5 ≤ omega P.m ∧ 19 ≤ bigOmega n) ∧
    (3 ∣ (P.α + 1) / 2 →
      217 ≤ P.s ∧ 217 ≤ radical P.index ∧ 217 ≤ P.index ∧ 217 ≤ radical P.m ∧ 3255 ≤ P.m ∧
      (∀ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ → 0 < s₂ → 0 < z₁ → 0 < z₂ → Squarefree s₁ → Squarefree s₂ →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m) ∧
      (P.p % 7 ≠ 1 → 7 ∣ n ∧ ¬ (5 ∣ n) ∧ 6 ≤ omega n ∧ 5 ≤ omega P.m ∧ 19 ≤ bigOmega n)) := by
  have h15rad : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
  have hs_arith := alpha_ge_five_s_arith_structure n hodd hperf P hα5
  have hs_dvd_radm : P.s ∣ radical P.m := hs_arith.2.2.2.2.2.2.2.2.2.1
  have hradm_pos : 0 < radical P.m := radical_pos_lbt P.m
  have hs_le_radm : P.s ≤ radical P.m := Nat.le_of_dvd hradm_pos hs_dvd_radm
  have h15s : 15 * P.s ≤ P.m := by omega
  have hm57915 : 57915 ≤ P.m := le_trans (by decide : 57915 ≤ 984555) (m_ge_984555 n hodd hperf P)
  have hn19 : 19538715893697 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
  have hΩ := (odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P).2.2.2.1 hα5
  have hω_split : omega n = omega P.m + 1 := by
    have hp_not_m : P.p ∉ P.m.primeFactors := by
      intro hmem
      exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl P.p) (Nat.dvd_of_mem_primeFactors hmem))
    have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
      conv_lhs => rw [P.hn_eq]
      rw [Nat.primeFactors_mul (pow_ne_zero P.α P.hp_prime.ne_zero)
        (pow_ne_zero 2 (m_pos_lbt P).ne'), Nat.primeFactors_pow P.p (by omega),
        Nat.primeFactors_pow P.m (by decide), P.hp_prime.primeFactors,
        Finset.singleton_union]
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_m]
  have h5_branch : ¬ (5 ∣ n) → 6 ≤ omega n ∧ 5 ≤ omega P.m ∧ 19 ≤ bigOmega n := by
    intro h5n
    have h6 : 6 ≤ omega n := six_le_omega_of_not_five_dvd n hodd hperf h5n
    exact ⟨h6, by omega, by omega⟩
  refine ⟨h15s, hm57915, hn19, hΩ.1, hΩ.2, h5_branch, ?_⟩
  intro hk3
  have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
  dsimp only at h3f
  rcases h3f with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    s₀', s₁', s₂', y₀', z₁', z₂', sA', sB', x', y',
    hs₀'_pos, hs₁'_pos, hs₂'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos,
    hsA'_pos, hsB'_pos, hx'_pos, hy'_pos,
    hs₀'_sf, hs₁'_sf, hs₂'_sf, hsA'_sf, hsB'_sf, _, _,
    hF0', hF1', hF2', hσk', hpk', hPs', hPv', hs12_dvd_3s', _⟩
  have hT1 := alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure n hodd hperf P hα5 hk3
  dsimp only at hT1
  have hT1_w := hT1.2.2 s₀' s₁' s₂' y₀' z₁' z₂' sA' sB' x' y'
    hs₀'_pos hs₁'_pos hs₂'_pos hy₀'_pos hz₁'_pos hz₂'_pos hsA'_pos hsB'_pos hx'_pos hy'_pos
    hs₀'_sf hs₁'_sf hs₂'_sf hsA'_sf hsB'_sf hF0' hF1' hF2' hσk' hpk' hPs' hPv'
  have h219' : 219 ≤ s₁' * s₂' := hT1_w.2.1.1
  have h217_s : 217 ≤ P.s := hT1_w.2.1.2.1
  have h217_rad_idx : 217 ≤ radical P.index := hT1_w.2.1.2.2
  have h217_idx : 217 ≤ P.index := le_trans h217_s (Nat.le_of_dvd (index_pos_lbt P) hs_arith.2.2.2.2.2.2.2.2.1)
  have h217_rad_m : 217 ≤ radical P.m := le_trans h217_s hs_le_radm
  have h3255 : 3255 ≤ P.m := by omega
  refine ⟨h217_s, h217_rad_idx, h217_idx, h217_rad_m, h3255, ?_, ?_⟩
  · intro s₁ s₂ z₁ z₂ _ _ hz₁_pos hz₂_pos hs₁_sf hs₂_sf hF1 hF2
    have hs₁_eq : s₁ = s₁' := eq_of_squarefree_mul_sq_eq_lbt hs₁_sf hs₁'_sf hz₁_pos hz₁'_pos (hF1.symm.trans hF1')
    have hs₂_eq : s₂ = s₂' := eq_of_squarefree_mul_sq_eq_lbt hs₂_sf hs₂'_sf hz₂_pos hz₂'_pos (hF2.symm.trans hF2')
    subst hs₁_eq hs₂_eq
    have hle_3s : s₁ * s₂ ≤ 3 * P.s := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 3) P.hs_pos) hs12_dvd_3s'
    exact ⟨h219', by omega⟩
  · intro hp7
    have hsr := (alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3).2.2.2.2.2.1 hp7
    have h5b := h5_branch hsr.2
    exact ⟨hsr.1, hsr.2, h5b.1, h5b.2.1, h5b.2.2⟩

/-- **[Bloc 1 — `T3` (100 % `ℕ`)]** Obstructions structurelles sur la branche `¬ (3 ∣ (P.α + 1) / 2)`
(`9 ≤ P.α`, congruences `sA % 8`, minoration `k.minFac ≤ q` pour tout `q ∣ sA`, cas `¬ (5 ∣ k)`
et `P.p % 24 = 13 → 7 ≤ sB ∧ 35 ≤ P.s ∧ (¬ (5 ∣ k) → 77 ≤ P.s)`). -/
theorem alpha_ge_five_not_three_dvd_k_obstructions
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hk3 : ¬ (3 ∣ (P.α + 1) / 2)) :
    let k := (P.α + 1) / 2
    9 ≤ P.α ∧ 5 ≤ k ∧ Odd k ∧
    ∀ sA sB x y : ℕ, 0 < sA → 0 < sB → 0 < x → 0 < y →
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 → P.s = sA * sB →
      ¬ (3 ∣ sA) ∧ 5 ≤ sA ∧
      (P.p % 8 = 1 → sA % 8 = k % 8) ∧
      (P.p % 8 = 5 → sA % 8 = (3 * k - 2) % 8) ∧
      (∀ q ∈ sA.primeFactors, k.minFac ≤ q) ∧ k.minFac ≤ sA ∧
      (¬ (5 ∣ k) → ¬ (5 ∣ sA) ∧ (∀ q ∈ sA.primeFactors, 7 ≤ q) ∧ 7 ≤ sA) ∧
      (P.p % 3 = 2 → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s) ∧
      (P.p % 8 = 5 → ¬ (5 ∣ k) → 21 ≤ P.s) ∧
      (P.p % 24 = 13 → 7 ≤ sB ∧ 35 ≤ P.s ∧ (¬ (5 ∣ k) → 77 ≤ P.s)) := by
  intro k
  have hcyc := alpha_ge_five_cyclotomic_half_factorization n P hα5
  dsimp only at hcyc
  rcases hcyc with ⟨hk_odd, hk3_ge, h2k, _, sA', sB', x', y',
    hsA'_pos, hsB'_pos, hx'_pos, hy'_pos, hsA'_sf, hsB'_sf, _, _, hx'_odd, _,
    hcop_AB', _, hPs', _, hσk', hpk', _, _, _, _, _, _, _, _, hq_sA', _, _, hnot3'⟩
  have hk_ge5 : 5 ≤ k := by
    have h2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have h3 : k % 3 ≠ 0 := fun h ↦ hk3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hα9 : 9 ≤ P.α := by omega
  refine ⟨hα9, hk_ge5, hk_odd, ?_⟩
  intro sA sB x y hsA_pos hsB_pos hx_pos hy_pos hσk hpk hPs
  have hs_sf : Squarefree P.s := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.1
  have hsA_sf : Squarefree sA := hs_sf.squarefree_of_dvd ⟨sB, hPs⟩
  have hsB_sf : Squarefree sB := hs_sf.squarefree_of_dvd ⟨sA, by rw [hPs, mul_comm]⟩
  have hsA_eq : sA = sA' := eq_of_squarefree_mul_sq_eq_lbt hsA_sf hsA'_sf hx_pos hx'_pos (hσk.symm.trans hσk')
  have hsB_eq : sB = sB' := eq_of_squarefree_mul_sq_eq_lbt hsB_sf hsB'_sf hy_pos hy'_pos (by
    have h2 : 2 * (sB * y ^ 2) = 2 * (sB' * y' ^ 2) := by
      have h := hpk.symm.trans hpk'
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2)
  have hx_eq : x = x' := eq_sqrt_of_sq_eq_lbt (Nat.eq_of_mul_eq_mul_left hsA_pos (by rw [← hσk, hσk', hsA_eq]))
  subst hsA_eq hsB_eq hx_eq
  have ⟨h3nsA, hsA_ge5, _⟩ := hnot3' hk3
  have hmod := alpha_ge_five_mod_three_and_mod_eight_obstructions n hodd hperf P hα5 sA sB x y
    hsA_pos hsB_pos hx_pos hy_pos hσk hpk hPs
  rcases hmod with ⟨_, _, _, _, h8_sB, _, _, _, hodd_sq, _, hp31_mod, _, hp32_mod, _⟩
  -- mod 8 on sA
  have hx_sq8 : x ^ 2 % 8 = 1 := (hodd_sq x hx'_odd).2
  have hσ_sum : σ 1 (P.p ^ (k - 1)) = ∑ i ∈ Finset.range k, P.p ^ i := by
    rw [sigma_one_prime_pow_eq_sum_lbt P.hp_prime, show k - 1 + 1 = k by omega]
  have hsA_mod8_1 : P.p % 8 = 1 → sA % 8 = k % 8 := by
    intro hp8
    rcases hk_odd with ⟨m, hm⟩
    have hsum := sum_pow_mod_eight_of_mod_eight_eq_one_lbt (m := m) hp8
    rw [← hm, ← hσ_sum, hσk, Nat.mul_mod, hx_sq8, mul_one, Nat.mod_mod] at hsum
    exact hsum
  have hsA_mod8_5 : P.p % 8 = 5 → sA % 8 = (3 * k - 2) % 8 := by
    intro hp8
    rcases hk_odd with ⟨m, hm⟩
    have hsum := sum_pow_mod_eight_of_mod_eight_eq_five_lbt (m := m) hp8
    rw [← hm, ← hσ_sum, hσk, Nat.mul_mod, hx_sq8, mul_one, Nat.mod_mod] at hsum
    exact hsum
  -- k.minFac ≤ q for all q ∈ sA.primeFactors
  have hmin_q : ∀ q ∈ sA.primeFactors, k.minFac ≤ q := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    rcases (hq_sA' q hq_mem).2 with ⟨c, hck, _, hc3, _, hqc⟩
    rcases hqc with hmod1 | hqdvd
    · have hc_lt_q : c < q := by
        have hq2 := hq.two_le
        by_contra hle
        have hq_le_c : q ≤ c := by omega
        by_cases hqc_eq : q = c
        · subst hqc_eq
          rw [Nat.mod_self] at hmod1
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod1
          omega
      have hmf_le_c : k.minFac ≤ c :=
        le_trans (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le (dvd_trans (Nat.minFac_dvd c) hck))
          (Nat.minFac_le (by omega))
      omega
    · exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqdvd hck)
  have hmin_sA : k.minFac ≤ sA := by
    have hmf_mem : sA.minFac ∈ sA.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd sA, by omega⟩
    exact le_trans (hmin_q sA.minFac hmf_mem) (Nat.minFac_le (by omega))
  -- ¬ (5 ∣ k) branch
  have h5_part : ¬ (5 ∣ k) → ¬ (5 ∣ sA) ∧ (∀ q ∈ sA.primeFactors, 7 ≤ q) ∧ 7 ≤ sA := by
    intro hk5
    have hmf_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hmf_ge7 : 7 ≤ k.minFac := by
      have h2 := hmf_prime.two_le
      by_contra hlt
      have hcases : k.minFac = 2 ∨ k.minFac = 3 ∨ k.minFac = 4 ∨ k.minFac = 5 ∨ k.minFac = 6 := by omega
      rcases hcases with h | h | h | h | h
      · have h2k' : 2 ∣ k := h ▸ hmf_dvd
        have := Nat.odd_iff.mp hk_odd
        omega
      · exact hk3 (h ▸ hmf_dvd)
      · exact absurd (h ▸ hmf_prime) (by decide)
      · exact hk5 (h ▸ hmf_dvd)
      · exact absurd (h ▸ hmf_prime) (by decide)
    have hq7 : ∀ q ∈ sA.primeFactors, 7 ≤ q := fun q hq ↦ le_trans hmf_ge7 (hmin_q q hq)
    have h5nsA : ¬ (5 ∣ sA) := fun h5 ↦ by
      have hmem : 5 ∈ sA.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, by omega⟩
      have := hq7 5 hmem
      omega
    exact ⟨h5nsA, hq7, le_trans hmf_ge7 hmin_sA⟩
  -- P.p % 3 = 2 ∧ P.p % 9 ≠ 8
  have h3_part : P.p % 3 = 2 → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s := fun hp32 hp98 ↦
    (hp32_mod hp32).2.2.2.2.2 hk3 hp98
  -- P.p % 8 = 5 ∧ ¬ (5 ∣ k) → 21 ≤ P.s
  have h85_part : P.p % 8 = 5 → ¬ (5 ∣ k) → 21 ≤ P.s := by
    intro hp85 hk5
    have hsB_ge3 : 3 ≤ sB := (h8_sB.2 hp85).2.1
    have hsA_ge7 : 7 ≤ sA := (h5_part hk5).2.2
    rw [hPs]
    exact le_trans (by decide : 21 ≤ 7 * 3) (Nat.mul_le_mul hsA_ge7 hsB_ge3)
  -- P.p % 24 = 13
  have h2413_part : P.p % 24 = 13 → 7 ≤ sB ∧ 35 ≤ P.s ∧ (¬ (5 ∣ k) → 77 ≤ P.s) := by
    intro hp13
    have hsB_mod4 : sB % 4 = 3 := (h8_sB.2 (by omega)).1
    have h3nsB : ¬ (3 ∣ sB) := (hp31_mod (by omega) hk3).2.2.2
    have hsB_ge7 : 7 ≤ sB := by
      have h3 : sB % 3 ≠ 0 := fun h ↦ h3nsB (Nat.dvd_of_mod_eq_zero h)
      omega
    have hPs_35 : 35 ≤ P.s := by
      rw [hPs]
      exact le_trans (by decide : 35 ≤ 5 * 7) (Nat.mul_le_mul hsA_ge5 hsB_ge7)
    refine ⟨hsB_ge7, hPs_35, ?_⟩
    intro hk5
    have ⟨_, hq7, hsA_ge7⟩ := h5_part hk5
    rw [hPs]
    by_cases hsB7 : sB = 7
    · have h7nsA : ¬ (7 ∣ sA) := fun h7 ↦ by
        have h7g : 7 ∣ Nat.gcd sA sB := Nat.dvd_gcd h7 (by rw [hsB7])
        rw [hcop_AB'.gcd_eq_one] at h7g
        exact absurd h7g (by decide)
      have hmf_mem : sA.minFac ∈ sA.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd sA, by omega⟩
      have hmf_prime : sA.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_ge7 : 7 ≤ sA.minFac := hq7 sA.minFac hmf_mem
      have hmf_ne7 : sA.minFac ≠ 7 := fun h ↦ h7nsA (h ▸ Nat.minFac_dvd sA)
      have hmf_ge11 : 11 ≤ sA.minFac := by
        by_contra hlt
        have hcases : sA.minFac = 8 ∨ sA.minFac = 9 ∨ sA.minFac = 10 := by omega
        rcases hcases with h | h | h <;> exact absurd (h ▸ hmf_prime) (by decide)
      have hsA_ge11 : 11 ≤ sA := le_trans hmf_ge11 (Nat.minFac_le (by omega))
      exact le_trans (by decide : 77 ≤ 11 * 7) (Nat.mul_le_mul hsA_ge11 hsB_ge7)
    · have hsB_ge11 : 11 ≤ sB := by omega
      exact le_trans (by decide : 77 ≤ 7 * 11) (Nat.mul_le_mul hsA_ge7 hsB_ge11)
  exact ⟨h3nsA, hsA_ge5, hsA_mod8_1, hsA_mod8_5, hmin_q, hmin_sA, h5_part, h3_part, h85_part, h2413_part⟩

/-! ### Bloc 2 — Percée *abc* unifiée à `ε = 1 / 24`, facteurs individuels `s₀, s₁, s₂` & Baker/NTerm -/

private theorem rpow_div24_pow24_lbt {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x ^ ((m : ℝ) / 24)) ^ 24 = x ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show ((m : ℝ) / 24) * (24 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

private theorem rpow_25_24_pow24_lbt {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 + 1 / 24 : ℝ)) ^ 24 = x ^ 25 := by
  rw [show (1 : ℝ) + 1 / 24 = ((25 : ℕ) : ℝ) / 24 by norm_num]
  exact rpow_div24_pow24_lbt hx 25

private theorem rpow_1_24_pow24_lbt {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 24 : ℝ)) ^ 24 = x := by
  rw [show (1 : ℝ) / 24 = ((1 : ℕ) : ℝ) / 24 by norm_num, rpow_div24_pow24_lbt hx 1, pow_one]

/-- **[Bloc 2 — `T4`]** Borne *abc* unifiée d'Euler à `ε = 1 / 24` :
`2^25 * p^(23α - 52) < K(1/24)^48 * s^25`, propagation vers `rad(d)`, `rad(m)`, `m`, `p^α`, `v`,
`n`, seuils `9 ≤ α`, `17 ≤ α`, majorations logarithmiques (`log 5` et `log 13` pour `3 ∣ k`) —
sans aucune hypothèse `1 ≤ K(1/24)`. -/
theorem alpha_ge_five_euler_abc_one_twentyfourth_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
    2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.index : ℝ) ^ 25 ∧
    2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.m : ℝ) ^ 25 ∧
    30 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.m : ℝ) ^ 25 ∧
    2 ^ 25 * (P.p : ℝ) ^ 50 < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
    4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50 ∧
    6 ^ 25 * (P.v : ℝ) ^ 50 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 25 ∧
    16 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 192 * (P.index : ℝ) ^ 25 * (P.s : ℝ) ^ 100 ∧
    (P.m < P.p ^ P.α → 64 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 288 * (P.s : ℝ) ^ 150) ∧
    (9 ≤ P.α → 8 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 50 < K (1 / 24) ^ 144 * (P.s : ℝ) ^ 75) ∧
    (17 ≤ P.α → 16 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 75 < K (1 / 24) ^ 192 * (P.s : ℝ) ^ 100) ∧
    (((23 * P.α - 52 : ℕ) : ℝ) * Real.log 5 + 25 * Real.log 2 <
      48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ)) ∧
    (3 ∣ (P.α + 1) / 2 →
      2 ^ 25 * (13 : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
      ((23 * P.α - 52 : ℕ) : ℝ) * Real.log 13 + 25 * Real.log 2 <
        48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ)) := by
  have hp5 : 5 ≤ P.p := hp5_lbt P
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hs_rpos : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hparam := (alpha_ge_five_euler_abc_param_bound K hABC n P hα5 (1 / 24) (by norm_num)).1
  have hpow24 := pow_lt_pow_left₀ hparam (by positivity) (by decide : 24 ≠ 0)
  have hL24 : ((2 : ℝ) ^ (1 + 1 / 24 : ℝ) * (P.p : ℝ) ^ (2 * P.α + 2)) ^ 24 =
      2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) * (P.p : ℝ) ^ (25 * P.α + 100) := by
    rw [mul_pow, rpow_25_24_pow24_lbt (by norm_num), ← pow_mul, mul_assoc, ← pow_add]
    congr 2
    omega
  have hR24 : (K (1 / 24) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + 1 / 24 : ℝ)) *
      (P.s : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
      (K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25) * (P.p : ℝ) ^ (25 * P.α + 100) := by
    rw [mul_pow, mul_pow, ← pow_mul, rpow_25_24_pow24_lbt hs_rpos.le]
    have hp_exp : ((P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + 1 / 24 : ℝ))) ^ 24 =
        (P.p : ℝ) ^ (25 * P.α + 100) := by
      rw [show ((P.α + 4 : ℕ) : ℝ) * (1 + 1 / 24 : ℝ) = ((25 * P.α + 100 : ℕ) : ℝ) / 24 by
        push_cast; ring]
      exact rpow_div24_pow24_lbt hp_rpos.le (25 * P.α + 100)
    rw [hp_exp]
    ring
  rw [hL24, hR24] at hpow24
  have h0 : 2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 :=
    lt_of_mul_lt_mul_right hpow24 (by positivity)
  have hs_arith := alpha_ge_five_s_arith_structure n hodd hperf P hα5
  have hs_le_rad_idx : (P.s : ℝ) ≤ (radical P.index : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (radical_pos_lbt P.index) hs_arith.2.2.2.2.2.2.2.2.2.2.1
  have hs_le_rad_m : (P.s : ℝ) ≤ (radical P.m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (radical_pos_lbt P.m) hs_arith.2.2.2.2.2.2.2.2.2.1
  have hrad_idx : 2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.index : ℝ) ^ 25 :=
    lt_of_lt_of_le h0 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs_rpos.le hs_le_rad_idx 25) (by positivity))
  have hrad_m : 2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.m : ℝ) ^ 25 :=
    lt_of_lt_of_le h0 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs_rpos.le hs_le_rad_m 25) (by positivity))
  have h15s : (15 : ℝ) * (P.s : ℝ) ≤ (P.m : ℝ) := by
    exact_mod_cast (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).1
  have hm_bd : 30 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.m : ℝ) ^ 25 := by
    have hmul := mul_lt_mul_of_pos_left h0 (by positivity : (0 : ℝ) < 15 ^ 25)
    have hL : (15 : ℝ) ^ 25 * (2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52)) =
        30 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    have hR : (15 : ℝ) ^ 25 * (K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25) =
        K (1 / 24) ^ 48 * ((15 : ℝ) * (P.s : ℝ)) ^ 25 := by rw [mul_pow]; ring
    rw [hL, hR] at hmul
    exact lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h15s 25) (by positivity))
  have hp50 : 2 ^ 25 * (P.p : ℝ) ^ 50 < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp_ge1 (by omega)) (by positivity)) h0
  have hpa25 : 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50 := by
    have hsq := pow_lt_pow_left₀ h0 (by positivity) (by decide : 2 ≠ 0)
    have hL : (2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52)) ^ 2 = 4 ^ 25 * (P.p : ℝ) ^ (2 * (23 * P.α - 52)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have h4 : (2 : ℝ) ^ (25 * 2) = 4 ^ 25 := by norm_num
      rw [h4, show (23 * P.α - 52) * 2 = 2 * (23 * P.α - 52) by ring]
    have hR : (K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25) ^ 2 = K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50 := by ring
    rw [hL, hR] at hsq
    have hpow_le : ((P.p ^ P.α : ℕ) : ℝ) ^ 25 ≤ (P.p : ℝ) ^ (2 * (23 * P.α - 52)) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hp_ge1 (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hsq
  have h3sv2_lt : 3 * P.s * P.v ^ 2 < 2 * P.p ^ P.α := by
    have hgeom : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      rw [P.hsigma_p] at h1
      omega
    have h4p : 3 * P.p ≤ 4 * (P.p - 1) := by omega
    have hmul : P.p * (3 * P.s * P.v ^ 2) < P.p * (2 * P.p ^ P.α) := by
      calc
        P.p * (3 * P.s * P.v ^ 2) = (3 * P.p) * (P.s * P.v ^ 2) := by ring
        _ ≤ (4 * (P.p - 1)) * (P.s * P.v ^ 2) := Nat.mul_le_mul_right _ h4p
        _ = 2 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by ring
        _ < 2 * P.p ^ (P.α + 1) := Nat.mul_lt_mul_of_pos_left hgeom (by decide)
        _ = P.p * (2 * P.p ^ P.α) := by rw [pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hv50 : 6 ^ 25 * (P.v : ℝ) ^ 50 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 25 := by
    have h3r : (3 : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 < 2 * ((P.p ^ P.α : ℕ) : ℝ) := by
      exact_mod_cast h3sv2_lt
    have hpow := pow_lt_pow_left₀ h3r (by positivity) (by decide : 25 ≠ 0)
    have hmul := mul_lt_mul_of_pos_left hpow (by positivity : (0 : ℝ) < 2 ^ 25)
    have hL : (2 : ℝ) ^ 25 * ((3 : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2) ^ 25 =
        (6 ^ 25 * (P.v : ℝ) ^ 50) * (P.s : ℝ) ^ 25 := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have h6 : (2 : ℝ) ^ 25 * (3 : ℝ) ^ 25 = 6 ^ 25 := by rw [← mul_pow]; norm_num
      calc
        2 ^ 25 * (3 ^ 25 * (P.s : ℝ) ^ 25 * (P.v : ℝ) ^ (2 * 25)) =
            (2 ^ 25 * 3 ^ 25) * (P.v : ℝ) ^ 50 * (P.s : ℝ) ^ 25 := by ring
        _ = 6 ^ 25 * (P.v : ℝ) ^ 50 * (P.s : ℝ) ^ 25 := by rw [h6]
    have hR : (2 : ℝ) ^ 25 * (2 * ((P.p ^ P.α : ℕ) : ℝ)) ^ 25 =
        4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25 := by
      rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    rw [hL, hR] at hmul
    have hlt := lt_trans hmul hpa25
    rw [show K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50 = (K (1 / 24) ^ 96 * (P.s : ℝ) ^ 25) * (P.s : ℝ) ^ 25 by
      ring] at hlt
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  have hn_idx : 16 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 192 * (P.index : ℝ) ^ 25 * (P.s : ℝ) ^ 100 := by
    have hn_lt_nat : n < P.index * (P.p ^ P.α) ^ 2 := by
      have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by omega
      calc
        n = P.p ^ P.α * (P.s * P.u * P.v) ^ 2 := P.hn_eq
        _ = (P.s * P.u ^ 2) * (P.p ^ P.α * (P.s * P.v ^ 2)) := by ring
        _ < P.index * (P.p ^ P.α * P.p ^ P.α) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_pos_left hsv2_lt (pow_pos P.hp_prime.pos P.α)) (index_pos_lbt P)
        _ = P.index * (P.p ^ P.α) ^ 2 := by ring
    have hn_r : (n : ℝ) < (P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn_lt_nat
    have hpow := pow_lt_pow_left₀ hn_r (by positivity) (by decide : 25 ≠ 0)
    have hsq := pow_lt_pow_left₀ hpa25 (by positivity) (by decide : 2 ≠ 0)
    have h16 : (16 : ℝ) ^ 25 * (n : ℝ) ^ 25 <
        (P.index : ℝ) ^ 25 * (4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hpow (by positivity : (0 : ℝ) < 16 ^ 25)
      have hR : (16 : ℝ) ^ 25 * ((P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2) ^ 25 =
          (P.index : ℝ) ^ 25 * (4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        have h42 : (4 : ℝ) ^ (25 * 2) = 16 ^ 25 := by norm_num
        rw [h42]
        ring
      rwa [hR] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hsq (pow_pos (Nat.cast_pos.mpr (index_pos_lbt P)) 25)
    have hR2 : (P.index : ℝ) ^ 25 * (K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50) ^ 2 =
        K (1 / 24) ^ 192 * (P.index : ℝ) ^ 25 * (P.s : ℝ) ^ 100 := by ring
    exact lt_trans h16 (hR2 ▸ hmul2)
  have hm_lt_part : P.m < P.p ^ P.α →
      64 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 288 * (P.s : ℝ) ^ 150 := by
    intro hmlt
    have hn_r : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
    have hpow := pow_lt_pow_left₀ hn_r (by positivity) (by decide : 25 ≠ 0)
    have hcube := pow_lt_pow_left₀ hpa25 (by positivity) (by decide : 3 ≠ 0)
    have hL : (64 : ℝ) ^ 25 * (n : ℝ) ^ 25 < (4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25) ^ 3 := by
      have hmul := mul_lt_mul_of_pos_left hpow (by positivity : (0 : ℝ) < 64 ^ 25)
      have hR : (64 : ℝ) ^ 25 * (((P.p ^ P.α : ℕ) : ℝ) ^ 3) ^ 25 =
          (4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h43 : (4 : ℝ) ^ (25 * 3) = 64 ^ 25 := by norm_num
        rw [h43]
      rwa [hR] at hmul
    have hR2 : (K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50) ^ 3 = K (1 / 24) ^ 288 * (P.s : ℝ) ^ 150 := by ring
    exact lt_trans hL (hR2 ▸ hcube)
  have hα9_part : 9 ≤ P.α →
      8 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 50 < K (1 / 24) ^ 144 * (P.s : ℝ) ^ 75 := by
    intro hα9
    have hcube := pow_lt_pow_left₀ h0 (by positivity) (by decide : 3 ≠ 0)
    have hL : (2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52)) ^ 3 =
        8 ^ 25 * (P.p : ℝ) ^ (3 * (23 * P.α - 52)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have h8 : (2 : ℝ) ^ (25 * 3) = 8 ^ 25 := by norm_num
      rw [h8, show (23 * P.α - 52) * 3 = 3 * (23 * P.α - 52) by ring]
    have hR : (K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25) ^ 3 = K (1 / 24) ^ 144 * (P.s : ℝ) ^ 75 := by ring
    rw [hL, hR] at hcube
    have hpow_le : ((P.p ^ P.α : ℕ) : ℝ) ^ 50 ≤ (P.p : ℝ) ^ (3 * (23 * P.α - 52)) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hp_ge1 (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcube
  have hα17_part : 17 ≤ P.α →
      16 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 75 < K (1 / 24) ^ 192 * (P.s : ℝ) ^ 100 := by
    intro hα17
    have h4 := pow_lt_pow_left₀ h0 (by positivity) (by decide : 4 ≠ 0)
    have hL : (2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52)) ^ 4 =
        16 ^ 25 * (P.p : ℝ) ^ (4 * (23 * P.α - 52)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      have h16 : (2 : ℝ) ^ (25 * 4) = 16 ^ 25 := by norm_num
      rw [h16, show (23 * P.α - 52) * 4 = 4 * (23 * P.α - 52) by ring]
    have hR : (K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25) ^ 4 = K (1 / 24) ^ 192 * (P.s : ℝ) ^ 100 := by ring
    rw [hL, hR] at h4
    have hpow_le : ((P.p ^ P.α : ℕ) : ℝ) ^ 75 ≤ (P.p : ℝ) ^ (4 * (23 * P.α - 52)) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hp_ge1 (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by positivity)) h4
  have hlog_from_base : ∀ (c : ℝ), 0 < c → c ≤ (P.p : ℝ) →
      2 ^ 25 * c ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
      ((23 * P.α - 52 : ℕ) : ℝ) * Real.log c + 25 * Real.log 2 <
        48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ) := by
    intro c hc_pos hc_le
    have hbd : 2 ^ 25 * c ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_pos.le hc_le _) (by positivity)) h0
    refine ⟨hbd, ?_⟩
    have hlog := Real.log_lt_log (by positivity) hbd
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hlog5 := (hlog_from_base 5 (by norm_num) (by exact_mod_cast hp5)).2
  have hk3_part : 3 ∣ (P.α + 1) / 2 →
      2 ^ 25 * (13 : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
      ((23 * P.α - 52 : ℕ) : ℝ) * Real.log 13 + 25 * Real.log 2 <
        48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ) := by
    intro hk3
    have hp13 : 13 ≤ P.p := (alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3).2.2.2.2.1
    exact hlog_from_base 13 (by norm_num) (by exact_mod_cast hp13)
  exact ⟨h0, hrad_idx, hrad_m, hm_bd, hp50, hpa25, hv50, hn_idx, hm_lt_part, hα9_part, hα17_part,
    hlog5, hk3_part⟩

/-- **[Bloc 2 — `T5`]** Spécialisation des demi-équations *abc* à `ε = 1 / 24` :
bornes nettes sur `y`, `sB` (`p^(23k-50)`, `(p^α)^3`, `(p^α)^19`, `9 ≤ α → (p^α)^7`, `17 ≤ α → (p^α)^9`),
et sur `x`, `sA` (`9 ≤ α → p^(23k-75)`, `(p^α)^4`, `17 ≤ α → (p^α)^7`). -/
theorem alpha_ge_five_half_equations_abc_one_twentyfourth_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      (y : ℝ) ^ 25 < 2 * K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) ∧
      (P.p : ℝ) ^ (23 * k - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) ^ 19 < 3 ^ 125 * K (1 / 24) ^ 240 * (sB : ℝ) ^ 125 ∧
      (9 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
      (17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
      (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25)) ∧
    (∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
      (x : ℝ) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) ∧
      (9 ≤ P.α →
        (P.p : ℝ) ^ (23 * k - 75) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ∧
        (17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25) ∧
        (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25))) := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hhalf := alpha_ge_five_half_equations_abc_bounds K hABC n P hα5
  dsimp only at hhalf
  constructor
  · intro sB y hsB_pos hy_pos hpk
    have ⟨hy_eps, hsB_eps⟩ := (hhalf.1 sB y hsB_pos hy_pos hpk).1 (1 / 24) (by norm_num)
    have hy25 : (y : ℝ) ^ 25 < 2 * K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) := by
      have hpow := pow_lt_pow_left₀ hy_eps (by positivity) (by decide : 24 ≠ 0)
      rw [rpow_25_24_pow24_lbt (Nat.cast_nonneg y), mul_pow, mul_pow,
        rpow_1_24_pow24_lbt (by norm_num)] at hpow
      have hp_exp : ((P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * (1 / 24 : ℝ))) ^ 24 =
          (P.p : ℝ) ^ (k + 25) := by
        rw [show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 24 : ℝ) = ((k + 25 : ℕ) : ℝ) / 24 by
          push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (k + 25)
      rw [hp_exp] at hpow
      linarith
    have hsB25 : (P.p : ℝ) ^ (23 * k - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
      have hpow := pow_lt_pow_left₀ hsB_eps (by positivity) (by decide : 24 ≠ 0)
      have hL : ((P.p : ℝ) ^ ((1 - (1 / 24 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
          (P.p : ℝ) ^ (23 * k - 50) := by
        have hle : 50 ≤ 23 * k := by omega
        rw [show (1 - (1 / 24 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
            ((23 * k - 50 : ℕ) : ℝ) / 24 by
          rw [Nat.cast_sub hle]; push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (23 * k - 50)
      have hR : (K (1 / 24) ^ 2 * (3 : ℝ) ^ (1 + 1 / 24 : ℝ) * (sB : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
          3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
        rw [mul_pow, mul_pow, ← pow_mul, rpow_25_24_pow24_lbt (by norm_num),
          rpow_25_24_pow24_lbt (Nat.cast_nonneg sB)]
        ring
      rwa [hL, hR] at hpow
    have hpa3 : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ (P.p : ℝ) ^ (23 * k - 50) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hsB25
    have hpa19 : ((P.p ^ P.α : ℕ) : ℝ) ^ 19 < 3 ^ 125 * K (1 / 24) ^ 240 * (sB : ℝ) ^ 125 := by
      have h5 := pow_lt_pow_left₀ hsB25 (by positivity) (by decide : 5 ≠ 0)
      have hL : ((P.p ^ P.α : ℕ) : ℝ) ^ 19 ≤ ((P.p : ℝ) ^ (23 * k - 50)) ^ 5 := by
        rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ^ 5 =
          3 ^ 125 * K (1 / 24) ^ 240 * (sB : ℝ) ^ 125 := by ring
      exact lt_of_le_of_lt hL (hR ▸ h5)
    have hpa7 : 9 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
      intro hα9
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 7 ≤ (P.p : ℝ) ^ (23 * k - 50) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hsB25
    have hpa9 : 17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
      intro hα17
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 9 ≤ (P.p : ℝ) ^ (23 * k - 50) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hsB25
    have hn_lt : P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := by
      intro hmlt
      have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
      exact lt_trans hnr hpa3
    exact ⟨hy25, hsB25, hpa3, hpa19, hpa7, hpa9, hn_lt⟩
  · intro sA x hsA_pos hx_pos hσk
    have hA_pack := hhalf.2 sA x hsA_pos hx_pos hσk
    have hx_eps := hA_pack.1 (1 / 24) (by norm_num)
    have hx25 : (x : ℝ) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) := by
      have hpow := pow_lt_pow_left₀ hx_eps (by positivity) (by decide : 24 ≠ 0)
      rw [rpow_25_24_pow24_lbt (Nat.cast_nonneg x), mul_pow] at hpow
      have hp_exp : ((P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * (1 / 24 : ℝ))) ^ 24 =
          (P.p : ℝ) ^ (k + 25) := by
        rw [show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 / 24 : ℝ) = ((k + 25 : ℕ) : ℝ) / 24 by
          push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (k + 25)
      rwa [hp_exp] at hpow
    refine ⟨hx25, ?_⟩
    intro hα9
    have hsA_eps := (hA_pack.2 hα9).1 (1 / 24) (by norm_num)
    have hsA25 : (P.p : ℝ) ^ (23 * k - 75) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
      have hpow := pow_lt_pow_left₀ hsA_eps (by positivity) (by decide : 24 ≠ 0)
      have hL : ((P.p : ℝ) ^ ((1 - (1 / 24 : ℝ)) * (k : ℝ) - (3 + 3 * (1 / 24 : ℝ)))) ^ 24 =
          (P.p : ℝ) ^ (23 * k - 75) := by
        have hle : 75 ≤ 23 * k := by omega
        rw [show (1 - (1 / 24 : ℝ)) * (k : ℝ) - (3 + 3 * (1 / 24 : ℝ)) =
            ((23 * k - 75 : ℕ) : ℝ) / 24 by
          rw [Nat.cast_sub hle]; push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (23 * k - 75)
      have hR : (K (1 / 24) ^ 2 * (sA : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
          K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
        rw [mul_pow, ← pow_mul, rpow_25_24_pow24_lbt (Nat.cast_nonneg sA)]
      rwa [hL, hR] at hpow
    have hpa4 : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 ≤ (P.p : ℝ) ^ (23 * k - 75) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hsA25
    have hpa7 : 17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
      intro hα17
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 7 ≤ (P.p : ℝ) ^ (23 * k - 75) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hsA25
    have hn_lt : P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
      intro hmlt
      have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by exact_mod_cast pow_pos P.hp_prime.pos P.α) (by decide)
      exact lt_trans (lt_of_lt_of_le hnr hle) hpa4
    exact ⟨hsA25, hpa4, hpa7, hn_lt⟩

/-- **[Bloc 2 — `T6`]** Bornes *abc* individuelles pour les trois facteurs `s₀`, `s₁`, `s₂`
dans le régime `17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2` (`r = k / 3 ≥ 3`, `Q = P.p ^ r`),
à la fois paramétriques pour tout `ε > 0` et spécialisées à `ε = 1 / 24`. -/
theorem alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n)
    (hα17 : 17 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let k := (P.α + 1) / 2
    let r := k / 3
    let Q := P.p ^ r
    3 ≤ r ∧ 3 * r = k ∧ P.α = 6 * r - 1 ∧
    (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ ((1 - ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε) ∧
        (y₀ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε)) ∧
      (P.p : ℝ) ^ (23 * r - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 ∧
      (29 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ∧
      (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75)) ∧
    (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε) ∧
        (z₁ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε)) ∧
      (P.p : ℝ) ^ (44 * r - 50) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25)) ∧
    (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (4 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (s₂ : ℝ) ^ (1 + ε) ∧
        (2 * z₂ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε)) ∧
      4 ^ 25 * (P.p : ℝ) ^ (44 * r - 50) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ∧
      4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ∧
      (P.m < P.p ^ P.α → 4 ^ 25 * (n : ℝ) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25)) := by
  intro k r Q
  have hp5 : 5 ≤ P.p := hp5_lbt P
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have h3r : 3 * r = k := Nat.mul_div_cancel' hk3
  have hr3 : 3 ≤ r := by omega
  have hα_eq : P.α = 6 * r - 1 := by omega
  have hQ4 : Q % 4 = 1 := by
    rw [Nat.pow_mod, P.hp4, one_pow]
    decide
  have hQ5 : 5 ≤ Q := by
    calc
      5 ≤ P.p := hp5
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ r := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  have hQ_pos : 0 < Q := by omega
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ3_eq : Q ^ 3 = P.p ^ (3 * r) := by dsimp only [Q]; rw [← pow_mul, mul_comm]
  refine ⟨hr3, h3r, hα_eq, ?_, ?_, ?_⟩
  · -- Factor s₀: 1 + P.p^r = 2 * s₀ * y₀^2
    intro s₀ y₀ hs₀_pos hy₀_pos hF0
    have hQ2 : 2 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq0 : 1 + Q = 2 * s₀ * y₀ ^ 2 := by
      have h1 := Nat.mul_div_cancel' hQ2
      rw [hF0] at h1
      linarith
    have hparam0 : ∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ ((1 - ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε) ∧
        (y₀ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε) := by
      intro ε hε
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
      have habc := hABC_ineq 1 Q (2 * s₀ * y₀ ^ 2) Nat.zero_lt_one hQ_pos heq0 (Nat.coprime_one_left Q)
      set R₀ : ℕ := 2 * P.p * s₀ * y₀
      have hR₀_pos : 0 < R₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hs₀_pos) hy₀_pos
      have hrad0 : radical (1 * Q * (2 * s₀ * y₀ ^ 2)) ≤ R₀ := by
        refine radical_le_of_primeFactors_dvd_lbt hR₀_pos fun q hq_mem ↦ ?_
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqdvd : q ∣ Q * (2 * s₀ * y₀ ^ 2) := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq_mem
        rcases hq.dvd_mul.mp hqdvd with hqQ | hqc
        · have hqp : q ∣ P.p := hq.dvd_of_dvd_pow hqQ
          exact dvd_trans hqp ⟨2 * s₀ * y₀, by dsimp only [R₀]; ring⟩
        · rcases hq.dvd_mul.mp hqc with hq2s | hqy2
          · rcases hq.dvd_mul.mp hq2s with hq2 | hqs
            · exact dvd_trans hq2 ⟨P.p * s₀ * y₀, by dsimp only [R₀]; ring⟩
            · exact dvd_trans hqs ⟨2 * P.p * y₀, by dsimp only [R₀]; ring⟩
          · exact dvd_trans (hq.dvd_of_dvd_pow hqy2) ⟨2 * P.p * s₀, by dsimp only [R₀]; ring⟩
      have hc_lt : ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) < K ε * (R₀ : ℝ) ^ (1 + ε) :=
        lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad0) (by linarith)) hK_pos.le)
      -- Bound on s₀
      have hR0_sq_nat : R₀ ^ 2 < 3 * P.p ^ (r + 2) * s₀ := by
        have h2Q : 2 * (Q + 1) < 3 * Q := by omega
        calc
          R₀ ^ 2 = 2 * P.p ^ 2 * s₀ * (2 * s₀ * y₀ ^ 2) := by dsimp only [R₀]; ring
          _ = 2 * P.p ^ 2 * s₀ * (Q + 1) := by rw [← heq0, add_comm]
          _ = P.p ^ 2 * s₀ * (2 * (Q + 1)) := by ring
          _ < P.p ^ 2 * s₀ * (3 * Q) :=
              Nat.mul_lt_mul_of_pos_left h2Q (Nat.mul_pos (pow_pos P.hp_prime.pos 2) hs₀_pos)
          _ = 3 * P.p ^ (r + 2) * s₀ := by dsimp only [Q]; rw [pow_add]; ring
      have hQ_lt : (Q : ℝ) < K ε * (R₀ : ℝ) ^ (1 + ε) :=
        lt_trans (by exact_mod_cast (by omega : Q < 2 * s₀ * y₀ ^ 2)) hc_lt
      have hsq := pow_lt_pow_left₀ hQ_lt hQ_rpos.le (by decide : 2 ≠ 0)
      have hsq_R : (K ε * (R₀ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((R₀ : ℝ) ^ (1 + ε)), ← Real.rpow_mul (Nat.cast_nonneg R₀),
          mul_comm (1 + ε), Real.rpow_mul (Nat.cast_nonneg R₀), Real.rpow_natCast, Nat.cast_pow]
      rw [hsq_R] at hsq
      have hR0_sq_r : ((R₀ ^ 2 : ℕ) : ℝ) < 3 * (P.p : ℝ) ^ (r + 2) * (s₀ : ℝ) := by
        exact_mod_cast hR0_sq_nat
      have hsq2 : (Q : ℝ) ^ 2 < K ε ^ 2 * ((3 : ℝ) ^ (1 + ε) *
          ((P.p : ℝ) ^ (r + 2)) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε)) := by
        have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hR0_sq_r (by linarith : (0 : ℝ) < 1 + ε)
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg s₀),
          Real.mul_rpow (by norm_num) (by positivity)] at hrpow
        exact lt_trans hsq (mul_lt_mul_of_pos_left hrpow (by positivity))
      have hs0_bd : (P.p : ℝ) ^ ((1 - ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε) := by
        have hpos_div : (0 : ℝ) < (P.p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * (1 + ε)) := by positivity
        have hL_eq : (Q : ℝ) ^ 2 =
            (P.p : ℝ) ^ ((1 - ε) * (r : ℝ) - (2 + 2 * ε)) *
              (P.p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_add hp_rpos]
          dsimp only [Q]
          rw [Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
          congr 1
          push_cast; ring
        have hR_eq : ((P.p : ℝ) ^ (r + 2)) ^ (1 + ε) =
            (P.p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le]
        rw [hL_eq, hR_eq] at hsq2
        have hR_reord : K ε ^ 2 * ((3 : ℝ) ^ (1 + ε) *
            (P.p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * (1 + ε)) * (s₀ : ℝ) ^ (1 + ε)) =
            (K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε)) *
              (P.p : ℝ) ^ (((r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
        rw [hR_reord] at hsq2
        exact lt_of_mul_lt_mul_right hsq2 hpos_div.le
      -- Bound on y₀
      have hy0_bd : (y₀ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε) := by
        have hc_pos : (0 : ℝ) < ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) := by positivity
        have hmul := mul_lt_mul_of_pos_right hc_lt (by positivity : (0 : ℝ) < (y₀ : ℝ) ^ (1 + ε))
        have hR0y : (R₀ : ℝ) * (y₀ : ℝ) = (P.p : ℝ) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) := by
          dsimp only [R₀]; push_cast; ring
        have hR_rew : K ε * (R₀ : ℝ) ^ (1 + ε) * (y₀ : ℝ) ^ (1 + ε) =
            K ε * (P.p : ℝ) ^ (1 + ε) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
          rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg R₀) (Nat.cast_nonneg y₀), hR0y,
            Real.mul_rpow hp_rpos.le hc_pos.le, ← mul_assoc]
        rw [hR_rew, Real.rpow_add hc_pos, Real.rpow_one] at hmul
        have hlt1 : (y₀ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ε) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) ^ ε := by
          have hmul' : (y₀ : ℝ) ^ (1 + ε) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) <
              (K ε * (P.p : ℝ) ^ (1 + ε) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) ^ ε) *
                ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right hmul' hc_pos.le
        have hc_lt2Q : ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) < 2 * (Q : ℝ) := by
          exact_mod_cast (by omega : 2 * s₀ * y₀ ^ 2 < 2 * Q)
        have hce := Real.rpow_lt_rpow hc_pos.le hc_lt2Q hε
        rw [Real.mul_rpow (by norm_num) hQ_rpos.le] at hce
        have hQ_eps : (P.p : ℝ) ^ (1 + ε) * (Q : ℝ) ^ ε = (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε) := by
          dsimp only [Q]
          rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le,
            ← Real.rpow_add hp_rpos]
          congr 1; push_cast; ring
        calc
          (y₀ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ε) * ((2 * s₀ * y₀ ^ 2 : ℕ) : ℝ) ^ ε := hlt1
          _ < K ε * (P.p : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ε * (Q : ℝ) ^ ε) :=
              mul_lt_mul_of_pos_left hce (by positivity)
          _ = K ε * (2 : ℝ) ^ ε * ((P.p : ℝ) ^ (1 + ε) * (Q : ℝ) ^ ε) := by ring
          _ = K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε) := by rw [hQ_eps]
      exact ⟨hs0_bd, hy0_bd⟩
    have hs0_25 : (P.p : ℝ) ^ (23 * r - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 := by
      have h := (hparam0 (1 / 24) (by norm_num)).1
      have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
      have hL : ((P.p : ℝ) ^ ((1 - (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
          (P.p : ℝ) ^ (23 * r - 50) := by
        have hle : 50 ≤ 23 * r := by omega
        rw [show (1 - (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
            ((23 * r - 50 : ℕ) : ℝ) / 24 by rw [Nat.cast_sub hle]; push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (23 * r - 50)
      have hR : (K (1 / 24) ^ 2 * (3 : ℝ) ^ (1 + 1 / 24 : ℝ) * (s₀ : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
          3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 := by
        rw [mul_pow, mul_pow, ← pow_mul, rpow_25_24_pow24_lbt (by norm_num),
          rpow_25_24_pow24_lbt (Nat.cast_nonneg s₀)]
        ring
      rwa [hL, hR] at hpow
    have hpa1 : ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ≤ (P.p : ℝ) ^ (23 * r - 50) := by
        rw [Nat.cast_pow]; exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hs0_25
    have hpa2 : 29 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 := by
      intro hα29
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 2 ≤ (P.p : ℝ) ^ (23 * r - 50) := by
        rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hs0_25
    have hn_lt : P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75 := by
      intro hmlt
      have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
      have hcube := pow_lt_pow_left₀ hpa1 (by positivity) (by decide : 3 ≠ 0)
      have hR : (3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ^ 3 =
          3 ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75 := by ring
      exact lt_trans hnr (hR ▸ hcube)
    exact ⟨hparam0, hs0_25, hpa1, hpa2, hn_lt⟩
  · -- Factor s₁: 1 + P.p^(3r) = (Q + 1) * s₁ * z₁^2
    intro s₁ z₁ hs₁_pos hz₁_pos hF1
    have hQ_le_sq : Q ≤ Q ^ 2 := by nlinarith
    have heq1 : 1 + P.p ^ (3 * r) = (Q + 1) * s₁ * z₁ ^ 2 := by
      rw [← hQ3_eq]
      have h1 : Q ^ 3 + 1 = (Q + 1) * (Q ^ 2 - Q + 1) := by zify [hQ_le_sq]; ring
      rw [hF1] at h1
      linarith
    have hparam1 : ∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε) ∧
        (z₁ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
      intro ε hε
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
      have habc := hABC_ineq 1 (P.p ^ (3 * r)) ((Q + 1) * s₁ * z₁ ^ 2)
        Nat.zero_lt_one (pow_pos P.hp_prime.pos (3 * r)) heq1 (Nat.coprime_one_left _)
      set R₁ : ℕ := P.p * (Q + 1) * s₁ * z₁
      have hR₁_pos : 0 < R₁ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) hs₁_pos) hz₁_pos
      have hrad1 : radical (1 * P.p ^ (3 * r) * ((Q + 1) * s₁ * z₁ ^ 2)) ≤ R₁ := by
        refine radical_le_of_primeFactors_dvd_lbt hR₁_pos fun q hq_mem ↦ ?_
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqdvd : q ∣ P.p ^ (3 * r) * ((Q + 1) * s₁ * z₁ ^ 2) := by
          simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq_mem
        rcases hq.dvd_mul.mp hqdvd with hqp3 | hqc
        · exact dvd_trans (hq.dvd_of_dvd_pow hqp3) ⟨(Q + 1) * s₁ * z₁, by dsimp only [R₁]; ring⟩
        · rcases hq.dvd_mul.mp hqc with hqQs | hqz2
          · rcases hq.dvd_mul.mp hqQs with hqQ1 | hqs1
            · exact dvd_trans hqQ1 ⟨P.p * s₁ * z₁, by dsimp only [R₁]; ring⟩
            · exact dvd_trans hqs1 ⟨P.p * (Q + 1) * z₁, by dsimp only [R₁]; ring⟩
          · exact dvd_trans (hq.dvd_of_dvd_pow hqz2) ⟨P.p * (Q + 1) * s₁, by dsimp only [R₁]; ring⟩
      have hc_lt : (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) < K ε * (R₁ : ℝ) ^ (1 + ε) :=
        lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad1) (by linarith)) hK_pos.le)
      -- Bound on s₁
      have hR1_sq_nat : R₁ ^ 2 < 2 * P.p ^ (4 * r + 2) * s₁ := by
        have hQ4 : (Q + 1) * (Q ^ 3 + 1) < 2 * Q ^ 4 := by nlinarith
        calc
          R₁ ^ 2 = P.p ^ 2 * s₁ * ((Q + 1) * ((Q + 1) * s₁ * z₁ ^ 2)) := by dsimp only [R₁]; ring
          _ = P.p ^ 2 * s₁ * ((Q + 1) * (Q ^ 3 + 1)) := by rw [← heq1, ← hQ3_eq]; ring
          _ < P.p ^ 2 * s₁ * (2 * Q ^ 4) :=
              Nat.mul_lt_mul_of_pos_left hQ4 (Nat.mul_pos (pow_pos P.hp_prime.pos 2) hs₁_pos)
          _ = 2 * P.p ^ (4 * r + 2) * s₁ := by
              dsimp only [Q]; rw [← pow_mul, pow_add]; ring
      have hQ3_lt : ((P.p ^ (3 * r) : ℕ) : ℝ) < K ε * (R₁ : ℝ) ^ (1 + ε) :=
        lt_trans (by exact_mod_cast (by omega : P.p ^ (3 * r) < (Q + 1) * s₁ * z₁ ^ 2)) hc_lt
      have hsq := pow_lt_pow_left₀ hQ3_lt (by positivity) (by decide : 2 ≠ 0)
      have hsq_R : (K ε * (R₁ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₁ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((R₁ : ℝ) ^ (1 + ε)), ← Real.rpow_mul (Nat.cast_nonneg R₁),
          mul_comm (1 + ε), Real.rpow_mul (Nat.cast_nonneg R₁), Real.rpow_natCast, Nat.cast_pow]
      rw [hsq_R] at hsq
      have hR1_sq_r : ((R₁ ^ 2 : ℕ) : ℝ) < 2 * (P.p : ℝ) ^ (4 * r + 2) * (s₁ : ℝ) := by
        exact_mod_cast hR1_sq_nat
      have hsq2 : ((P.p ^ (3 * r) : ℕ) : ℝ) ^ 2 < K ε ^ 2 * ((2 : ℝ) ^ (1 + ε) *
          ((P.p : ℝ) ^ (4 * r + 2)) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε)) := by
        have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hR1_sq_r (by linarith : (0 : ℝ) < 1 + ε)
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg s₁),
          Real.mul_rpow (by norm_num) (by positivity)] at hrpow
        exact lt_trans hsq (mul_lt_mul_of_pos_left hrpow (by positivity))
      have hs1_bd : (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε) := by
        have hpos_div : (0 : ℝ) < (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by positivity
        have hL_eq : ((P.p ^ (3 * r) : ℕ) : ℝ) ^ 2 =
            (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) *
              (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_add hp_rpos, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        have hR_eq : ((P.p : ℝ) ^ (4 * r + 2)) ^ (1 + ε) =
            (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le]
        rw [hL_eq, hR_eq] at hsq2
        have hR_reord : K ε ^ 2 * ((2 : ℝ) ^ (1 + ε) *
            (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) * (s₁ : ℝ) ^ (1 + ε)) =
            (K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε)) *
              (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
        rw [hR_reord] at hsq2
        exact lt_of_mul_lt_mul_right hsq2 hpos_div.le
      -- Bound on z₁
      have hz1_bd : (z₁ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
        have hc_pos : (0 : ℝ) < (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) := by positivity
        have hmul := mul_lt_mul_of_pos_right hc_lt (by positivity : (0 : ℝ) < (z₁ : ℝ) ^ (1 + ε))
        have hR1z : (R₁ : ℝ) * (z₁ : ℝ) = (P.p : ℝ) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) := by
          dsimp only [R₁]; push_cast; ring
        have hR_rew : K ε * (R₁ : ℝ) ^ (1 + ε) * (z₁ : ℝ) ^ (1 + ε) =
            K ε * (P.p : ℝ) ^ (1 + ε) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
          rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg R₁) (Nat.cast_nonneg z₁), hR1z,
            Real.mul_rpow hp_rpos.le hc_pos.le, ← mul_assoc]
        rw [hR_rew, Real.rpow_add hc_pos, Real.rpow_one] at hmul
        have hlt1 : (z₁ : ℝ) ^ (1 + ε) <
            K ε * (P.p : ℝ) ^ (1 + ε) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) ^ ε := by
          have hmul' : (z₁ : ℝ) ^ (1 + ε) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) <
              (K ε * (P.p : ℝ) ^ (1 + ε) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) ^ ε) *
                (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) := by linarith
          exact lt_of_mul_lt_mul_right hmul' hc_pos.le
        have hc_lt2 : (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) < 2 * ((P.p ^ (3 * r) : ℕ) : ℝ) := by
          have : 1 + P.p ^ (3 * r) < 2 * P.p ^ (3 * r) := by
            have : 1 < P.p ^ (3 * r) := by rw [← hQ3_eq]; nlinarith
            omega
          exact_mod_cast (heq1 ▸ this)
        have hce := Real.rpow_lt_rpow hc_pos.le hc_lt2 hε
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hce
        have hp_eps : (P.p : ℝ) ^ (1 + ε) * ((P.p ^ (3 * r) : ℕ) : ℝ) ^ ε =
            (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le,
            ← Real.rpow_add hp_rpos]
          congr 1; push_cast; ring
        calc
          (z₁ : ℝ) ^ (1 + ε) <
              K ε * (P.p : ℝ) ^ (1 + ε) * (((Q + 1) * s₁ * z₁ ^ 2 : ℕ) : ℝ) ^ ε := hlt1
          _ < K ε * (P.p : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ε * ((P.p ^ (3 * r) : ℕ) : ℝ) ^ ε) :=
              mul_lt_mul_of_pos_left hce (by positivity)
          _ = K ε * (2 : ℝ) ^ ε * ((P.p : ℝ) ^ (1 + ε) * ((P.p ^ (3 * r) : ℕ) : ℝ) ^ ε) := by ring
          _ = K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by rw [hp_eps]
      exact ⟨hs1_bd, hz1_bd⟩
    have hs1_25 : (P.p : ℝ) ^ (44 * r - 50) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 := by
      have h := (hparam1 (1 / 24) (by norm_num)).1
      have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
      have hL : ((P.p : ℝ) ^ ((2 - 4 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
          (P.p : ℝ) ^ (44 * r - 50) := by
        have hle : 50 ≤ 44 * r := by omega
        rw [show (2 - 4 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
            ((44 * r - 50 : ℕ) : ℝ) / 24 by rw [Nat.cast_sub hle]; push_cast; ring]
        exact rpow_div24_pow24_lbt hp_rpos.le (44 * r - 50)
      have hR : (K (1 / 24) ^ 2 * (2 : ℝ) ^ (1 + 1 / 24 : ℝ) * (s₁ : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
          2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 := by
        rw [mul_pow, mul_pow, ← pow_mul, rpow_25_24_pow24_lbt (by norm_num),
          rpow_25_24_pow24_lbt (Nat.cast_nonneg s₁)]
        ring
      rwa [hL, hR] at hpow
    have hpa4 : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 ≤ (P.p : ℝ) ^ (44 * r - 50) := by
        rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hs1_25
    have hn_lt : P.m < P.p ^ P.α → (n : ℝ) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 := by
      intro hmlt
      have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by exact_mod_cast pow_pos P.hp_prime.pos P.α) (by decide)
      exact lt_trans (lt_of_lt_of_le hnr hle) hpa4
    exact ⟨hparam1, hs1_25, hpa4, hn_lt⟩
  · -- Factor s₂: 1 + (Q - 1) * s₂ * z₂^2 = P.p^(3r)
    intro s₂ z₂ hs₂_pos hz₂_pos hF2
    have hQm1_pos : 0 < Q - 1 := by omega
    have h2_Qm1 : 2 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hQm1_half_pos : 0 < (Q - 1) / 2 := by omega
    have heq2 : 1 + (Q - 1) * s₂ * z₂ ^ 2 = P.p ^ (3 * r) := by
      rw [← hQ3_eq]
      have h1 : 1 + (Q - 1) * (Q ^ 2 + Q + 1) = Q ^ 3 := by
        zify [(by omega : 1 ≤ Q)]; ring
      rw [hF2] at h1
      linarith
    have hparam2 : ∀ ε : ℝ, 0 < ε →
        (4 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (s₂ : ℝ) ^ (1 + ε) ∧
        (2 * z₂ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
      intro ε hε
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
      have hb_pos : 0 < (Q - 1) * s₂ * z₂ ^ 2 :=
        Nat.mul_pos (Nat.mul_pos hQm1_pos hs₂_pos) (pow_pos hz₂_pos 2)
      have habc := hABC_ineq 1 ((Q - 1) * s₂ * z₂ ^ 2) (P.p ^ (3 * r))
        Nat.zero_lt_one hb_pos heq2 (Nat.coprime_one_left _)
      set R₂ : ℕ := P.p * ((Q - 1) / 2) * s₂ * z₂
      have hR₂_pos : 0 < R₂ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hQm1_half_pos) hs₂_pos) hz₂_pos
      have hrad2 : radical (1 * ((Q - 1) * s₂ * z₂ ^ 2) * P.p ^ (3 * r)) ≤ R₂ := by
        refine radical_le_of_primeFactors_dvd_lbt hR₂_pos fun q hq_mem ↦ ?_
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqdvd : q ∣ ((Q - 1) * s₂ * z₂ ^ 2) * P.p ^ (3 * r) := by
          simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq_mem
        rcases hq.dvd_mul.mp hqdvd with hqb | hqp3
        · rcases hq.dvd_mul.mp hqb with hqQs | hqz2
          · rcases hq.dvd_mul.mp hqQs with hqQm1 | hqs2
            · exact dvd_trans (rad_sub_one_dvd_half_lbt hQ4 hq hqQm1)
                ⟨P.p * s₂ * z₂, by dsimp only [R₂]; ring⟩
            · exact dvd_trans hqs2 ⟨P.p * ((Q - 1) / 2) * z₂, by dsimp only [R₂]; ring⟩
          · exact dvd_trans (hq.dvd_of_dvd_pow hqz2) ⟨P.p * ((Q - 1) / 2) * s₂, by dsimp only [R₂]; ring⟩
        · exact dvd_trans (hq.dvd_of_dvd_pow hqp3) ⟨((Q - 1) / 2) * s₂ * z₂, by dsimp only [R₂]; ring⟩
      have hc_lt : ((P.p ^ (3 * r) : ℕ) : ℝ) < K ε * (R₂ : ℝ) ^ (1 + ε) :=
        lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad2) (by linarith)) hK_pos.le)
      have h2half : 2 * ((Q - 1) / 2) = Q - 1 := Nat.mul_div_cancel' h2_Qm1
      -- Bound on s₂
      have h4R2_sq_nat : 4 * R₂ ^ 2 < P.p ^ (4 * r + 2) * s₂ := by
        have hmul_eq : 4 * R₂ ^ 2 = P.p ^ 2 * s₂ * ((Q - 1) * ((Q - 1) * s₂ * z₂ ^ 2)) := by
          have h1 : 4 * R₂ ^ 2 = P.p ^ 2 * s₂ * ((2 * ((Q - 1) / 2)) * ((2 * ((Q - 1) / 2)) * s₂ * z₂ ^ 2)) := by
            dsimp only [R₂]; ring
          rwa [h2half] at h1
        have hlt_prod : (Q - 1) * ((Q - 1) * s₂ * z₂ ^ 2) < Q * P.p ^ (3 * r) := by
          have h1 : Q - 1 < Q := by omega
          have h2 : (Q - 1) * s₂ * z₂ ^ 2 < P.p ^ (3 * r) := by omega
          exact Nat.mul_lt_mul_of_lt_of_lt h1 h2
        calc
          4 * R₂ ^ 2 = P.p ^ 2 * s₂ * ((Q - 1) * ((Q - 1) * s₂ * z₂ ^ 2)) := hmul_eq
          _ < P.p ^ 2 * s₂ * (Q * P.p ^ (3 * r)) :=
              Nat.mul_lt_mul_of_pos_left hlt_prod (Nat.mul_pos (pow_pos P.hp_prime.pos 2) hs₂_pos)
          _ = P.p ^ (4 * r + 2) * s₂ := by
              dsimp only [Q]
              rw [← pow_add, show r + 3 * r = 4 * r by omega,
                show P.p ^ (4 * r + 2) = P.p ^ 2 * P.p ^ (4 * r) by rw [pow_add, mul_comm]]
              ring
      have hsq := pow_lt_pow_left₀ hc_lt (by positivity) (by decide : 2 ≠ 0)
      have hsq_R : (K ε * (R₂ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((R₂ : ℝ) ^ (1 + ε)), ← Real.rpow_mul (Nat.cast_nonneg R₂),
          mul_comm (1 + ε), Real.rpow_mul (Nat.cast_nonneg R₂), Real.rpow_natCast, Nat.cast_pow]
      rw [hsq_R] at hsq
      have hmul4 := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < (4 : ℝ) ^ (1 + ε))
      have h4R_rew : (4 : ℝ) ^ (1 + ε) * (K ε ^ 2 * ((R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε)) =
          K ε ^ 2 * ((4 * R₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        rw [Nat.cast_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        push_cast; ring
      rw [h4R_rew] at hmul4
      have h4R2_sq_r : ((4 * R₂ ^ 2 : ℕ) : ℝ) < (P.p : ℝ) ^ (4 * r + 2) * (s₂ : ℝ) := by
        exact_mod_cast h4R2_sq_nat
      have hsq2 : (4 : ℝ) ^ (1 + ε) * ((P.p ^ (3 * r) : ℕ) : ℝ) ^ 2 <
          K ε ^ 2 * (((P.p : ℝ) ^ (4 * r + 2)) ^ (1 + ε) * (s₂ : ℝ) ^ (1 + ε)) := by
        have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) h4R2_sq_r (by linarith : (0 : ℝ) < 1 + ε)
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg s₂)] at hrpow
        exact lt_trans hmul4 (mul_lt_mul_of_pos_left hrpow (by positivity))
      have hs2_bd : (4 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (s₂ : ℝ) ^ (1 + ε) := by
        have hpos_div : (0 : ℝ) < (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by positivity
        have hL_eq : ((P.p ^ (3 * r) : ℕ) : ℝ) ^ 2 =
            (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) *
              (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_add hp_rpos, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        have hR_eq : ((P.p : ℝ) ^ (4 * r + 2)) ^ (1 + ε) =
            (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le]
        rw [hL_eq, hR_eq] at hsq2
        have hL_reord : (4 : ℝ) ^ (1 + ε) * ((P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) *
            (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε))) =
            ((4 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε))) *
              (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
        have hR_reord : K ε ^ 2 * ((P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) * (s₂ : ℝ) ^ (1 + ε)) =
            (K ε ^ 2 * (s₂ : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (((4 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
        rw [hL_reord, hR_reord] at hsq2
        exact lt_of_mul_lt_mul_right hsq2 hpos_div.le
      -- Bound on 2 * z₂
      have hz2_bd : (2 * z₂ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
        have hc_pos : (0 : ℝ) < ((P.p ^ (3 * r) : ℕ) : ℝ) := by positivity
        have hmul := mul_lt_mul_of_pos_right hc_lt (by positivity : (0 : ℝ) < (2 * z₂ : ℝ) ^ (1 + ε))
        have h2R2z_nat : R₂ * (2 * z₂) < P.p * P.p ^ (3 * r) := by
          have heq_l : R₂ * (2 * z₂) = P.p * ((Q - 1) * s₂ * z₂ ^ 2) := by
            have h1 : R₂ * (2 * z₂) = P.p * ((2 * ((Q - 1) / 2)) * s₂ * z₂ ^ 2) := by
              dsimp only [R₂]; ring
            rwa [h2half] at h1
          rw [heq_l]
          exact Nat.mul_lt_mul_of_pos_left (by omega) P.hp_prime.pos
        have h2R2z_r : (R₂ : ℝ) * (2 * z₂ : ℝ) < (P.p : ℝ) * ((P.p ^ (3 * r) : ℕ) : ℝ) := by
          have h1 : ((R₂ * (2 * z₂) : ℕ) : ℝ) < ((P.p * P.p ^ (3 * r) : ℕ) : ℝ) := by
            exact_mod_cast h2R2z_nat
          push_cast at h1 ⊢
          linarith
        have hR_rew : K ε * (R₂ : ℝ) ^ (1 + ε) * (2 * z₂ : ℝ) ^ (1 + ε) =
            K ε * ((R₂ : ℝ) * (2 * z₂ : ℝ)) ^ (1 + ε) := by
          rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg R₂) (by positivity)]
        rw [hR_rew] at hmul
        have hrpow := Real.rpow_lt_rpow (by positivity) h2R2z_r (by linarith : (0 : ℝ) < 1 + ε)
        have hlt2 := lt_trans hmul (mul_lt_mul_of_pos_left hrpow hK_pos)
        rw [Real.mul_rpow hp_rpos.le hc_pos.le, Real.rpow_add hc_pos, Real.rpow_one] at hlt2
        have hp_eps : (P.p : ℝ) ^ (1 + ε) * ((P.p ^ (3 * r) : ℕ) : ℝ) ^ ε =
            (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le,
            ← Real.rpow_add hp_rpos]
          congr 1; push_cast; ring
        have hlt3 : (2 * z₂ : ℝ) ^ (1 + ε) * ((P.p ^ (3 * r) : ℕ) : ℝ) <
            (K ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε)) * ((P.p ^ (3 * r) : ℕ) : ℝ) := by
          rw [← hp_eps]; linarith
        exact lt_of_mul_lt_mul_right hlt3 hc_pos.le
      exact ⟨hs2_bd, hz2_bd⟩
    have hs2_25 : 4 ^ 25 * (P.p : ℝ) ^ (44 * r - 50) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
      have h := (hparam2 (1 / 24) (by norm_num)).1
      have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
      have hL : ((4 : ℝ) ^ (1 + 1 / 24 : ℝ) *
          (P.p : ℝ) ^ ((2 - 4 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
          4 ^ 25 * (P.p : ℝ) ^ (44 * r - 50) := by
        have hle : 50 ≤ 44 * r := by omega
        rw [mul_pow, rpow_25_24_pow24_lbt (by norm_num),
          show (2 - 4 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
            ((44 * r - 50 : ℕ) : ℝ) / 24 by rw [Nat.cast_sub hle]; push_cast; ring,
          rpow_div24_pow24_lbt hp_rpos.le (44 * r - 50)]
      have hR : (K (1 / 24) ^ 2 * (s₂ : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
          K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
        rw [mul_pow, ← pow_mul, rpow_25_24_pow24_lbt (Nat.cast_nonneg s₂)]
      rwa [hL, hR] at hpow
    have hpa4 : 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 ≤ (P.p : ℝ) ^ (44 * r - 50) := by
        rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hs2_25
    have hn_lt : P.m < P.p ^ P.α → 4 ^ 25 * (n : ℝ) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
      intro hmlt
      have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by exact_mod_cast pow_pos P.hp_prime.pos P.α) (by decide)
      exact lt_trans (mul_lt_mul_of_pos_left (lt_of_lt_of_le hnr hle) (by positivity)) hpa4
    exact ⟨hparam2, hs2_25, hpa4, hn_lt⟩

/-- **[Bloc 2 — `T7`]** Propagation des bornes phares de `T4–T6` vers `BakerExplicitABCStmt`
(en conservant `effectiveABCConstOfBaker C (1 / 24)` symbolique, zéro `IMP-04`) et vers
`NTermABCConjectureStmt K` (via `K 3`). -/
theorem lock_b_tight_baker_and_nterm_abc_bounds :
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε →
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) *
            (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        let K := effectiveABCConstOfBaker C
        let k := (P.α + 1) / 2
        2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
        (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
        (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25) ∧
        (17 ≤ P.α → 3 ∣ k →
          let r := k / 3
          let Q := P.p ^ r
          (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ∧
          (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25) ∧
          (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
            4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25))) ∧
    (∀ K : ℕ → ℝ → ℝ, NTermABCConjectureStmt K →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        let k := (P.α + 1) / 2
        2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K 3 (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
        (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K 3 (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
        (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K 3 (1 / 24) ^ 48 * (sA : ℝ) ^ 25) ∧
        (17 ≤ P.α → 3 ∣ k →
          let r := k / 3
          let Q := P.p ^ r
          (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K 3 (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ∧
          (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K 3 (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25) ∧
          (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
            4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K 3 (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25))) := by
  have hcore : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        let k := (P.α + 1) / 2
        2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
        (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
        (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
          ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25) ∧
        (17 ≤ P.α → 3 ∣ k →
          let r := k / 3
          let Q := P.p ^ r
          (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ∧
          (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 →
            ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25) ∧
          (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
            4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25)) := by
    intro K hABC n hodd hperf P hα5 k
    refine ⟨(alpha_ge_five_euler_abc_one_twentyfourth_bounds K hABC n hodd hperf P hα5).1,
      fun sB y hsB hy hpk ↦
        ((alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5).1
          sB y hsB hy hpk).2.2.1,
      fun hα9 sA x hsA hx hσk ↦
        (((alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5).2
          sA x hsA hx hσk).2 hα9).2.1,
      fun hα17 hk3 ↦ by
        dsimp only
        have h6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds K hABC n P hα17 hk3
        dsimp only at h6
        exact ⟨fun s₀ y₀ hs₀ hy₀ hF0 ↦ (h6.2.2.2.1 s₀ y₀ hs₀ hy₀ hF0).2.2.1,
          fun s₁ z₁ hs₁ hz₁ hF1 ↦ (h6.2.2.2.2.1 s₁ z₁ hs₁ hz₁ hF1).2.2.1,
          fun s₂ z₂ hs₂ hz₂ hF2 ↦ (h6.2.2.2.2.2 s₂ z₂ hs₂ hz₂ hF2).2.2.1⟩⟩
  exact ⟨fun C hC hBaker ↦ hcore (effectiveABCConstOfBaker C)
      (baker_explicit_abc_imp_effective_abc.1 C hC hBaker),
    fun K hNT ↦ hcore (K 3) (effective_abc_of_nterm_abc K hNT)⟩

/-! ### Bloc 3 — Finitude élargie, réduction anti-`IMP-12`, Baker et filtre anti-*spoof* -/

private theorem radical_le_prod_filter_prime_lbt {m : ℕ} {S_p : Finset ℕ}
    (hsub : m.primeFactors ⊆ S_p) :
    radical m ≤ ∏ q ∈ S_p.filter Nat.Prime, q := by
  have hsub' : m.primeFactors ⊆ S_p.filter Nat.Prime := fun q hq ↦
    Finset.mem_filter.mpr ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  have hprod_pos : 0 < ∏ q ∈ S_p.filter Nat.Prime, q :=
    Finset.prod_pos fun q hq ↦ (Finset.mem_filter.mp hq).2.pos
  exact Nat.le_of_dvd hprod_pos (Finset.prod_dvd_prod_of_subset _ _ _ hsub')

private theorem squarefree_dvd_of_mul_sq_eq_lbt {s t w₁ w₂ : ℕ}
    (hs_sf : Squarefree s) (hs_pos : 0 < s) (ht_pos : 0 < t) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s * w₁ ^ 2 = t * w₂ ^ 2) : s ∣ t := by
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hprod_eq : (∏ q ∈ s.primeFactors, q ^ s.factorization q) = s := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hs_ne
  rw [← hprod_eq]
  have hprime_dvd : ∀ q ∈ s.primeFactors, q ^ s.factorization q ∣ t := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqs : q ∣ s := Nat.dvd_of_mem_primeFactors hq_mem
    have hfs_le : s.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbt hs_sf hq
    have hfs_pos : 1 ≤ s.factorization q :=
      (hq.pow_dvd_iff_le_factorization hs_ne).mp (by simpa only [pow_one] using hqs)
    have hfs_eq : s.factorization q = 1 := by omega
    rw [hfs_eq, pow_one]
    have hL : (s * w₁ ^ 2).factorization q = s.factorization q + 2 * w₁.factorization q := by
      rw [Nat.factorization_mul hs_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hR : (t * w₂ ^ 2).factorization q = t.factorization q + 2 * w₂.factorization q := by
      rw [Nat.factorization_mul ht_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hLR : (s * w₁ ^ 2).factorization q = (t * w₂ ^ 2).factorization q := by rw [heq]
    have hft_pos : 1 ≤ t.factorization q := by omega
    simpa only [pow_one] using (hq.pow_dvd_iff_le_factorization ht_ne).mpr hft_pos
  have hcop_pair : Set.Pairwise (s.primeFactors : Set ℕ) fun a b ↦
      Nat.Coprime (a ^ s.factorization a) (b ^ s.factorization b) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  exact prod_dvd_of_nat_coprime_lbt hcop_pair hprime_dvd

private theorem s_factor_abc_lt_M_lbt {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (S : ℕ) :
    let M : ℝ := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25
    let k := (P.α + 1) / 2
    (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 → sB ≤ S →
      ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
    (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → sA ≤ S →
      ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
    (17 ≤ P.α → 3 ∣ k →
      let Q := P.p ^ (k / 3)
      (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 → s₀ ≤ S →
        ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
      (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 → s₁ ≤ S →
        ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
      (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 → s₂ ≤ S →
        ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3))) := by
  intro M k
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)
  have hM_of_pa : ((P.p ^ P.α : ℕ) : ℝ) < M →
      ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3) := by
    intro hlt
    refine ⟨hlt, fun hmlt ↦ ?_⟩
    have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast n_lt_euler_pow_cube_lbt P hmlt
    exact lt_trans hnr (pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0))
  have h5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
  dsimp only at h5
  refine ⟨?_, ?_, ?_⟩
  · intro sB y hsB hy hpk hsB_le
    have hlt := (h5.1 sB y hsB hy hpk).2.2.1
    have hs_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hsB_le (le_max_left S 1)
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hpα_ge1 (by decide : 1 ≤ 3)
    have h2 : 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 ≤ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg sB) hs_r 25) (by positivity)
    exact hM_of_pa (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))
  · intro hα9 sA x hsA hx hσk hsA_le
    have hlt := ((h5.2 sA x hsA hx hσk).2 hα9).2.1
    have hs_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hsA_le (le_max_left S 1)
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hpα_ge1 (by decide : 1 ≤ 4)
    have h2 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤ M := by
      have h3 : (1 : ℝ) ≤ 3 ^ 25 := by norm_num
      calc
        K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤ K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg sA) hs_r 25) (by positivity)
        _ = 1 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) := (one_mul _).symm
        _ ≤ 3 ^ 25 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = M := by dsimp only [M]; ring
    exact hM_of_pa (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))
  · intro hα17 hk3 Q
    have h6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds K hABC n P hα17 hk3
    dsimp only at h6
    refine ⟨?_, ?_, ?_⟩
    · intro s₀ y₀ hs₀ hy₀ hF0 hs₀_le
      have hlt := (h6.2.2.2.1 s₀ y₀ hs₀ hy₀ hF0).2.2.1
      have hs_r : (s₀ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hs₀_le (le_max_left S 1)
      have h2 : 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 ≤ M :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs_r 25) (by positivity)
      exact hM_of_pa (lt_of_lt_of_le hlt h2)
    · intro s₁ z₁ hs₁ hz₁ hF1 hs₁_le
      have hlt := (h6.2.2.2.2.1 s₁ z₁ hs₁ hz₁ hF1).2.2.1
      have hs_r : (s₁ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hs₁_le (le_max_left S 1)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
        simpa only [pow_one] using pow_le_pow_right₀ hpα_ge1 (by decide : 1 ≤ 4)
      have h2 : 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤ M := by
        have h23 : (2 : ℝ) ^ 25 ≤ 3 ^ 25 := by norm_num
        calc
          2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25
            ≤ 2 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₁) hs_r 25) (by positivity)
          _ = 2 ^ 25 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) := by ring
          _ ≤ 3 ^ 25 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) :=
              mul_le_mul_of_nonneg_right h23 (by positivity)
          _ = M := by dsimp only [M]; ring
      exact hM_of_pa (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))
    · intro s₂ z₂ hs₂ hz₂ hF2 hs₂_le
      have hlt := (h6.2.2.2.2.2 s₂ z₂ hs₂ hz₂ hF2).2.2.1
      have hs_r : (s₂ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans hs₂_le (le_max_left S 1)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
        have h4 : (1 : ℝ) ≤ 4 ^ 25 := by norm_num
        have hp4 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
          simpa only [pow_one] using pow_le_pow_right₀ hpα_ge1 (by decide : 1 ≤ 4)
        calc
          ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := mul_le_mul h4 hp4 (by positivity) (by positivity)
      have h2 : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤ M := by
        have h3 : (1 : ℝ) ≤ 3 ^ 25 := by norm_num
        calc
          K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤ K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₂) hs_r 25) (by positivity)
          _ = 1 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) := (one_mul _).symm
          _ ≤ 3 ^ 25 * (K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = M := by dsimp only [M]; ring
      exact hM_of_pa (lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2))

private theorem individual_factors_captured_finite_core_lbt (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S : ℕ) (S_p : Finset ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
          0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
          Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
          ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
          ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
          ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
          P.s = sA * sB ∧ P.v = x * y ∧
          (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
            (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))) ∧
          t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
      (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
            (17 ≤ P.α ∧
              ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
               (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                  s₁ ≤ S) ∨
               (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                  s₂ ≤ S))))))}.Finite := by
  set M : ℝ := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25
  set R₀ : ℕ := max R (∏ q ∈ S_p.filter Nat.Prime, q)
  obtain ⟨B_S, hB_S⟩ := exists_nat_gt (max M (M ^ 3))
  obtain ⟨B_C, hB_C⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R₀
  obtain ⟨B_s, hB_s⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  have hM_lt : M < (B_S : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB_S
  have hM3_lt : M ^ 3 < (B_S : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB_S
  set B : ℕ := max (max B_S B_C) B_s
  constructor
  · refine ((Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ
        Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B :
          Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
    rintro t ⟨n, hodd, hperf, P, hα5, hk3, s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, hF0, hF1, hF2, hA_fac, hB_fac, hs_eq, hv_eq, hcond, rfl⟩
    have hsf := s_factor_abc_lt_M_lbt hABC P hα5 S
    dsimp only at hsf
    have hpα_lt : P.p ^ P.α < B := by
      have hB_S_le : B_S ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      have hB_C_le : B_C ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      have hpa_of_M : ((P.p ^ P.α : ℕ) : ℝ) < M → P.p ^ P.α < B := fun h ↦
        lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans h hM_lt)) hB_S_le
      rcases hcond with hsB_le | hs01_le | hs_le | hrad | hsub | ⟨hα9, hsA_le⟩ | ⟨hα17, h17⟩
      · exact hpa_of_M (hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).1
      · set k := (P.α + 1) / 2
        set r := k / 3
        set Q := P.p ^ r
        have h3r : 3 * r = k := Nat.mul_div_cancel' hk3
        have hQ_pos : 0 < Q := pow_pos P.hp_prime.pos r
        have hQ_le_sq : Q ≤ Q ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right Q hQ_pos
        have hQ_odd : Q % 2 = 1 := by
          have : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
          exact Nat.odd_iff.mp this.pow
        have hB_half : sB * y ^ 2 = (s₀ * s₁) * (y₀ * z₁) ^ 2 := by
          have h2 : 2 * (sB * y ^ 2) = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by
            have hQ3 : P.p ^ k = Q ^ 3 := by dsimp only [Q]; rw [← h3r, mul_comm 3 r, pow_mul]
            have hsplit : P.p ^ k + 1 = (Q + 1) * (Q ^ 2 - Q + 1) := by
              rw [hQ3]; zify [hQ_le_sq]; ring
            calc
              2 * (sB * y ^ 2) = 2 * sB * y ^ 2 := by ring
              _ = P.p ^ k + 1 := hB_fac.symm
              _ = (Q + 1) * (Q ^ 2 - Q + 1) := hsplit
              _ = (2 * ((Q + 1) / 2)) * (Q ^ 2 - Q + 1) := by
                  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))]
              _ = (2 * (s₀ * y₀ ^ 2)) * (s₁ * z₁ ^ 2) := by rw [hF0, hF1]
              _ = 2 * ((s₀ * s₁) * (y₀ * z₁) ^ 2) := by ring
          omega
        have hsB_dvd : sB ∣ s₀ * s₁ := squarefree_dvd_of_mul_sq_eq_lbt hsB_sf hsB_pos
          (Nat.mul_pos hs₀_pos hs₁_pos) hy_pos (Nat.mul_pos hy₀_pos hz₁_pos) hB_half
        have hsB_le : sB ≤ S := le_trans (Nat.le_of_dvd (Nat.mul_pos hs₀_pos hs₁_pos) hsB_dvd) hs01_le
        exact hpa_of_M (hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).1
      · have hsB_le : sB ≤ S :=
          le_trans (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hs_eq, mul_comm]⟩) hs_le
        exact hpa_of_M (hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).1
      · have hn_lt := hB_C n hodd hperf P (le_trans hrad (le_max_left _ _))
        have hpα_le_n : P.p ^ P.α ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact Nat.le_mul_of_pos_right _ (pow_pos (m_pos_lbt P) 2)
        exact lt_of_le_of_lt hpα_le_n (lt_of_lt_of_le hn_lt hB_C_le)
      · have hn_lt := hB_C n hodd hperf P
          (le_trans (radical_le_prod_filter_prime_lbt hsub) (le_max_right _ _))
        have hpα_le_n : P.p ^ P.α ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact Nat.le_mul_of_pos_right _ (pow_pos (m_pos_lbt P) 2)
        exact lt_of_le_of_lt hpα_le_n (lt_of_lt_of_le hn_lt hB_C_le)
      · exact hpa_of_M (hsf.2.1 hα9 sA x hsA_pos hx_pos hA_fac hsA_le).1
      · rcases h17 with hs₀_le | hs₁_le | hs₂_le
        · exact hpa_of_M ((hsf.2.2 hα17 hk3).1 s₀ y₀ hs₀_pos hy₀_pos hF0 hs₀_le).1
        · exact hpa_of_M ((hsf.2.2 hα17 hk3).2.1 s₁ z₁ hs₁_pos hz₁_pos hF1 hs₁_le).1
        · exact hpa_of_M ((hsf.2.2 hα17 hk3).2.2 s₂ z₂ hs₂_pos hz₂_pos hF2 hs₂_le).1
    have hp5 : 5 ≤ P.p := hp5_lbt P
    have hk_eq : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
    have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
    have hr1 : 1 ≤ (P.α + 1) / 2 / 3 := by omega
    have hp_lt : P.p < B := lt_of_le_of_lt
      (by simpa only [pow_one] using Nat.pow_le_pow_right P.hp_prime.pos (by omega : 1 ≤ P.α)) hpα_lt
    have hα_lt : P.α < B := lt_trans (Nat.lt_pow_self P.hp_prime.one_lt) hpα_lt
    have hstruct := alpha_ge_five_s_arith_structure n hodd hperf P hα5
    have hs_lt : P.s < B := lt_trans hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpα_lt
    have hv_lt : P.v < B := by
      have hv_le : P.v ≤ P.s * P.v ^ 2 := by
        have h1 : P.v ≤ P.v ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right P.v P.hv_pos
        exact le_trans h1 (Nat.le_mul_of_pos_left (P.v ^ 2) P.hs_pos)
      exact lt_trans (lt_of_le_of_lt hv_le hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hpα_lt
    have hsB_lt : sB < B := lt_of_le_of_lt (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hs_eq, mul_comm]⟩) hs_lt
    set Q := P.p ^ ((P.α + 1) / 2 / 3)
    have hQ_ge2 : 2 ≤ Q := by
      calc
        2 ≤ P.p := by omega
        _ = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ Q := Nat.pow_le_pow_right P.hp_prime.pos hr1
    have hQ2_lt : 2 * Q ^ 2 < P.p ^ P.α := by
      have h2lt : 2 * Q ^ 2 < P.p * Q ^ 2 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega : 0 < Q) 2)
      have hpow : P.p * Q ^ 2 = P.p ^ (2 * ((P.α + 1) / 2 / 3) + 1) := by
        dsimp only [Q]; rw [← pow_mul, mul_comm ((P.α + 1) / 2 / 3) 2, ← pow_succ']
      rw [hpow] at h2lt
      exact lt_of_lt_of_le h2lt (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
    have hQ1_le : Q + 1 ≤ Q ^ 2 := by nlinarith
    have hs₀_lt : s₀ < B := by
      have hs₀_le : s₀ ≤ (Q + 1) / 2 := by
        have h1 : s₀ ≤ s₀ * y₀ ^ 2 := Nat.le_mul_of_pos_right s₀ (pow_pos hy₀_pos 2)
        omega
      exact lt_trans (by omega : s₀ < P.p ^ P.α) hpα_lt
    have hs₁_lt : s₁ < B := by
      have hs₁_le : s₁ ≤ Q ^ 2 - Q + 1 := by
        have h1 : s₁ ≤ s₁ * z₁ ^ 2 := Nat.le_mul_of_pos_right s₁ (pow_pos hz₁_pos 2)
        omega
      exact lt_trans (by omega : s₁ < P.p ^ P.α) hpα_lt
    have hs₂_lt : s₂ < B := by
      have hs₂_le : s₂ ≤ Q ^ 2 + Q + 1 := by
        have h1 : s₂ ≤ s₂ * z₂ ^ 2 := Nat.le_mul_of_pos_right s₂ (pow_pos hz₂_pos 2)
        omega
      exact lt_trans (by omega : s₂ < P.p ^ P.α) hpα_lt
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    exact ⟨hp_lt, hα_lt, hs₀_lt, hs₁_lt, hs₂_lt, hsB_lt, hs_lt, hv_lt⟩
  · refine (Finset.range B).finite_toSet.subset ?_
    rintro n ⟨hodd, hperf, P, hα5, hk3, hcap⟩
    rw [Finset.mem_coe, Finset.mem_range]
    have hB_S_le : B_S ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    have hB_C_le : B_C ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
    have hB_s_le : B_s ≤ B := le_max_right _ _
    rcases hcap with hrad | hsub | ⟨hm_lt, hclause⟩
    · exact lt_of_lt_of_le (hB_C n hodd hperf P (le_trans hrad (le_max_left _ _))) hB_C_le
    · exact lt_of_lt_of_le (hB_C n hodd hperf P
        (le_trans (radical_le_prod_filter_prime_lbt hsub) (le_max_right _ _))) hB_C_le
    · have hsf := s_factor_abc_lt_M_lbt hABC P hα5 S
      dsimp only at hsf
      have hn_of_M3 : (n : ℝ) < M ^ 3 → n < B := fun h ↦
        lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans h hM3_lt)) hB_S_le
      rcases hclause with hsb | hs_le | ⟨sB, y, hsB, hy, hpk, hsB_le⟩ |
          ⟨hα9, sA, x, hsA, hx, hσk, hsA_le⟩ | ⟨hα17, h17⟩
      · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
          5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
        rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
        exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_s)) hB_s_le
      · obtain ⟨_, _, _, _, sA, sB, x, y, _, hsB, _, hy, _, _, _, _, _, _, _, _, hPs, _, _, hpk, _⟩ :=
          alpha_ge_five_cyclotomic_half_factorization n P hα5
        have hsB_le : sB ≤ S := le_trans (Nat.le_of_dvd P.hs_pos ⟨sA, by rw [hPs, mul_comm]⟩) hs_le
        exact hn_of_M3 ((hsf.1 sB y hsB hy hpk hsB_le).2 hm_lt)
      · exact hn_of_M3 ((hsf.1 sB y hsB hy hpk hsB_le).2 hm_lt)
      · exact hn_of_M3 ((hsf.2.1 hα9 sA x hsA hx hσk hsA_le).2 hm_lt)
      · rcases h17 with ⟨s₀, y₀, hs₀, hy₀, hF0, hs₀_le⟩ | ⟨s₁, z₁, hs₁, hz₁, hF1, hs₁_le⟩ |
            ⟨s₂, z₂, hs₂, hz₂, hF2, hs₂_le⟩
        · exact hn_of_M3 (((hsf.2.2 hα17 hk3).1 s₀ y₀ hs₀ hy₀ hF0 hs₀_le).2 hm_lt)
        · exact hn_of_M3 (((hsf.2.2 hα17 hk3).2.1 s₁ z₁ hs₁ hz₁ hF1 hs₁_le).2 hm_lt)
        · exact hn_of_M3 (((hsf.2.2 hα17 hk3).2.2 s₂ z₂ hs₂ hz₂ hF2 hs₂_le).2 hm_lt)

/-- **[Bloc 3 — `T8`]** Finitude simultanée sous les quatre variantes *abc*
(`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) du 8-uplet
`(P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)` et des parfaits impairs capturés dans le régime
`5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2`, incluant les facteurs individuels `s₀, s₁, s₂ ≤ S` pour `17 ≤ P.α`. -/
theorem alpha_mod_six_eq_five_individual_factors_captured_finite_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ) (S_p : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S))))))}.Finite) ∧
    (ABCConjectureStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S))))))}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S))))))}.Finite) ∧
    (BakerExplicitABCStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
          ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
            0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
            Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
            ((P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2) ∧
            ((P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
            P.s = sA * sB ∧ P.v = x * y ∧
            (sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
              (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))) ∧
            t = (P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
          (P.m < P.p ^ P.α ∧
            (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S))))))}.Finite) := by
  refine ⟨fun K hABC ↦ individual_factors_captured_finite_core_lbt K hABC a b hb_pos hab R S S_p,
    fun hABC ↦ ?_,
    fun K hNT ↦ individual_factors_captured_finite_core_lbt (K 3) (effective_abc_of_nterm_abc K hNT)
      a b hb_pos hab R S S_p,
    fun hBaker ↦ ?_⟩
  · classical
    obtain ⟨K, hEff⟩ : ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K :=
      ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ by
        simp only [dite_eq_left, hε]
        exact (hABC ε hε).choose_spec⟩
    exact individual_factors_captured_finite_core_lbt K hEff a b hb_pos hab R S S_p
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact individual_factors_captured_finite_core_lbt K hEff a b hb_pos hab R S S_p

private theorem lock_b_tight_split_bound_core_lbt (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
        S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  by_cases hrad : radical P.index ≤ R
  · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
      hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
    exact lt_of_le_of_lt hn_le hB_C
  · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
    · exfalso
      refine hResC n hodd hperf P hlt hR_lt fun hα1 ↦ ?_
      have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
      exact (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
    · have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hcases with hα1 | hα5
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
        exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
      · by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
        · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
            5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
          rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
          exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s)
        · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
          have hcoup := alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5
          have h15s : 15 * P.s ≤ P.m := hcoup.1
          have hm57 : 57915 ≤ P.m := hcoup.2.1
          have hΩ17 : 17 ≤ bigOmega n := hcoup.2.2.2.2.1
          have hsf := s_factor_abc_lt_M_lbt hABC P hα5 S
          dsimp only at hsf
          by_cases hk3 : 3 ∣ (P.α + 1) / 2
          · have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
            have h3m : 3 ∣ P.m := hsr.1
            have h3n : 3 ∣ n := hsr.2.1
            have hn36 : n % 36 = 9 := hsr.2.2.1
            have hp13 : 13 ≤ P.p := hsr.2.2.2.2.1
            have hcoup3 := hcoup.2.2.2.2.2.2 hk3
            have h217 : 217 ≤ P.s := hcoup3.1
            have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
            dsimp only at h3f
            rcases h3f with ⟨hr_odd, hr1, h3r, _, _, _, _, _, _, _, _, _, _, _,
              s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
              hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
            have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
              n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
              hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos hx_pos hy_pos
              hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf hF0 hF1 hF2 hA_fac hB_fac hPs hPv
            have hp32_clause : P.p % 3 = 2 →
                3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
              have h := hT1.2.2.2.2.2.2.2 hp32
              exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
                (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
            have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos hs₁_sf hs₂_sf hF1 hF2
            by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
            · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
              by_cases hsB_le : sB ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le ((hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).2 hm_lt) hB_S)
              · exfalso
                obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                  hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                  hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, _, hF0', hF1', hF2', hB_fac', hsBy2',
                  hPs', hPv', _⟩ := alpha_five_exact_three_factorization n P hα_eq5
                have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
                have hk3_eq : (P.α + 1) / 2 = 3 := by omega
                have hs₀_eq : s₀' = s₀ := eq_of_squarefree_mul_sq_eq_lbt hs₀'_sf hs₀_sf hy₀'_pos hy₀_pos
                  (hF0'.symm.trans (by rwa [hQ1] at hF0))
                have hs₁_eq : s₁' = s₁ := eq_of_squarefree_mul_sq_eq_lbt hs₁'_sf hs₁_sf hz₁'_pos hz₁_pos
                  (hF1'.symm.trans (by rwa [hQ1] at hF1))
                have hs₂_eq : s₂' = s₂ := eq_of_squarefree_mul_sq_eq_lbt hs₂'_sf hs₂_sf hz₂'_pos hz₂_pos
                  (hF2'.symm.trans (by rwa [hQ1] at hF2))
                have hsB_eq : sB' = sB := eq_of_squarefree_mul_sq_eq_lbt hsB'_sf hsB_sf hy'_pos hy_pos (by
                  have hB' : 2 * sB' * y' ^ 2 = 2 * sB * y ^ 2 :=
                    hB_fac'.symm.trans (by rw [← hk3_eq]; exact hB_fac)
                  have h1 : 2 * (sB' * y' ^ 2) = 2 * (sB * y ^ 2) := by linarith
                  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1)
                subst hs₀_eq hs₁_eq hs₂_eq hsB_eq
                exact hResB_alpha5 n hodd hperf P hα_eq5 hp13 h3m h3n hn36
                  (hα_eq5 ▸ hm_lt) (hα_eq5 ▸ hsb_lt) hR_lt h217 h15s hm57 hΩ17
                  ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                    hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                    hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                    hPs', hPv', h219_5m.1, h219_5m.2, Nat.lt_of_not_ge hsB_le, hp32_clause⟩
            · have hα_ge17 : 17 ≤ P.α := by
                have := Nat.odd_iff.mp hr_odd
                have := P.hα4
                omega
              by_cases hs₀_le : s₀ ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le
                  (((hsf.2.2 hα_ge17 hk3).1 s₀ y₀ hs₀_pos hy₀_pos hF0 hs₀_le).2 hm_lt) hB_S)
              · by_cases hs₁_le : s₁ ≤ S
                · exact Nat.cast_lt.mp (lt_of_lt_of_le
                    (((hsf.2.2 hα_ge17 hk3).2.1 s₁ z₁ hs₁_pos hz₁_pos hF1 hs₁_le).2 hm_lt) hB_S)
                · by_cases hs₂_le : s₂ ≤ S
                  · exact Nat.cast_lt.mp (lt_of_lt_of_le
                      (((hsf.2.2 hα_ge17 hk3).2.2 s₂ z₂ hs₂_pos hz₂_pos hF2 hs₂_le).2 hm_lt) hB_S)
                  · by_cases hsA_le : sA ≤ S
                    · exact Nat.cast_lt.mp (lt_of_lt_of_le
                        ((hsf.2.1 (by omega) sA x hsA_pos hx_pos hA_fac hsA_le).2 hm_lt) hB_S)
                    · by_cases hsB_le : sB ≤ S
                      · exact Nat.cast_lt.mp (lt_of_lt_of_le
                          ((hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).2 hm_lt) hB_S)
                      · exfalso
                        exact hResB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hp13 h3m h3n hn36
                          hm_lt hsb_lt hR_lt h217 h15s hm57 hΩ17
                          ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                            hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
                            hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                            hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                            h219_5m.1, hs12_dvd, h219_5m.2,
                            Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                            Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hp32_clause⟩
          · have hT3 := alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hk3
            dsimp only at hT3
            have hα9 : 9 ≤ P.α := hT3.1
            obtain ⟨_, _, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hsA_sf, hsB_sf, _, _, _, _, _, _, hPs, hPv, hA_fac, hB_fac, _⟩ :=
              alpha_ge_five_cyclotomic_half_factorization n P hα5
            by_cases hsA_le : sA ≤ S
            · exact Nat.cast_lt.mp (lt_of_lt_of_le
                ((hsf.2.1 hα9 sA x hsA_pos hx_pos hA_fac hsA_le).2 hm_lt) hB_S)
            · by_cases hsB_le : sB ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le
                  ((hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).2 hm_lt) hB_S)
              · exfalso
                have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
                exact hResB_not3 n hodd hperf P hα9 hk3 hm_lt hsb_lt hR_lt h15s hm57 hΩ17
                  ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                    hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                    hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                    Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le⟩

/-- **[Bloc 3 — `T9` (Réduction anti-`IMP-12` stricte vers `OddPerfectTarget`)]** :
sous `EffectiveABCConjectureStmt K`, l'unique borne unifiée `hB_S` à `ε = 1 / 24` et l'unique
vérification finie `GoalNoOddPerfectBelowStmt B`, réduit `OddPerfectTarget` aux trois strates
enrichies du Verrou B (`¬(3 ∣ k)`, `α = 5`, `17 ≤ α ∧ 3 ∣ k`) et au Verrou C. -/
theorem no_odd_perfect_of_effective_abc_and_lock_b_tight (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
        S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
    OddPerfectTarget := fun n hodd hperf ↦
  hBelow n (lock_b_tight_split_bound_core_lbt K hABC a b hb_pos hab R S B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_A hB_s hB_S hB_C
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC n hodd hperf) hodd hperf

/-- **[Bloc 3 — `T10`]** Borne effective globale et finitude des nombres parfaits impairs sous
`BakerExplicitABCStmt` dès que les trois strates enrichies du Verrou B et le Verrou C sont exclus. -/
theorem two_tight_lock_b_split_bound_and_finite_of_baker_abc
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
        S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  have hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
    lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  have hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
    lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  have hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
    lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_C : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B : ℕ := max (max B_A B_s) (max B_S B_C)
  have hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ) := le_trans hB_A₀.le
    (by exact_mod_cast le_trans (le_max_left B_A B_s) (le_max_left _ _))
  have hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ) :=
    le_trans hB_s₀.le (by exact_mod_cast le_trans (le_max_right B_A B_s) (le_max_left _ _))
  have hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ) :=
    le_trans hB_S₀.le (by exact_mod_cast le_trans (le_max_left B_S B_C) (le_max_right _ _))
  have hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right B_S B_C) (le_max_right _ _))
  have hbound : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B :=
    lock_b_tight_split_bound_core_lbt K hABC a b hb_pos hab R S B₁ B_p B₂ B
      (le_max_right _ _) hB₁ hBp (le_max_right _ _) hB₂ hB_A hB_s hB_S hB_C
      hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC
  refine ⟨⟨B, hbound⟩, (Finset.range B).finite_toSet.subset fun n ⟨hodd, hperf⟩ ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_range]
  exact hbound n hodd hperf

/-- **[Bloc 3 — `T11` (Filtre anti-*spoof* et témoins frontières `IMP-13`, 100 % symbolique)]** :
certifie `descartesSpoof` (`198585576189 < 19538715893697`, `¬ (15 * rad(3003) ≤ 3003)`,
`91 < 217`, `3003 < 57915`, `¬ (5 ≤ 1)`), ainsi que les témoins frontières sharp `p = 5`
(`σ 1 (5^5) = 2 * 217 * 3^2`, `217^25 < 2^25 * 13^63`, `2^25 * 5^63 < 217^25`), `p = 313`
(`313^2 + 313 + 1 = 3 * 181^2`), `p = 41` et `p = 89` (`p % 24 = 17`), `k = 5, p = 41` (`5 ∣ sA`)
et `k = 5, p = 17` (`17 % 9 = 8`, `v₃ = 2`, `3 ∤ sB`). -/
theorem descartesSpoof_and_boundary_lock_b_tight_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      198585576189 < 19538715893697 ∧
      radical 3003 = 3003 ∧ ¬ (15 * radical 3003 ≤ 3003) ∧
      91 < 217 ∧ 3003 < 57915 ∧ ¬ (5 ≤ 1)) ∧
    (σ 1 (5 ^ 5) = 2 * 217 * 3 ^ 2 ∧ 21 * 31 = 651 ∧
      217 ^ 25 < 2 ^ 25 * 13 ^ 63 ∧ 2 ^ 25 * 5 ^ 63 < 217 ^ 25) ∧
    (Nat.Prime 313 ∧ 313 % 24 = 1 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
    (Nat.Prime 41 ∧ 41 % 24 = 17 ∧ (41 + 1) / 2 = 21 ∧ 21 % 12 = 9 ∧ 21 % 12 ≠ 1 ∧
      Nat.Prime 89 ∧ 89 % 24 = 17 ∧ (89 + 1) / 2 = 45 ∧ 45 = 5 * 3 ^ 2 ∧ 5 % 12 = 5 ∧ 5 % 12 ≠ 1) ∧
    (σ 1 (41 ^ 4) = 5 * 579281 ∧ 5 ∣ σ 1 (41 ^ 4) ∧ ¬ (25 ∣ σ 1 (41 ^ 4))) ∧
    (Nat.Prime 17 ∧ 17 % 9 = 8 ∧ (17 ^ 5 + 1) / 2 = 9 * 78881 ∧ ¬ (27 ∣ (17 ^ 5 + 1) / 2)) := by
  have hspoof_val : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  have hrad3003 : radical 3003 = 3003 := by
    unfold radical
    have hpf : (3003 : ℕ).primeFactors = {3, 7, 11, 13} := by
      rw [show (3003 : ℕ) = 3 * (7 * (11 * 13)) by decide,
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_three.primeFactors,
        (by norm_num : Nat.Prime 7).primeFactors,
        (by norm_num : Nat.Prime 11).primeFactors,
        (by norm_num : Nat.Prime 13).primeFactors]
      decide
    rw [hpf]
    decide
  have hσ55 : σ 1 (5 ^ 5) = 2 * 217 * 3 ^ 2 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
    norm_num
  have h217_lt_13 : 217 ^ 25 < 2 ^ 25 * 13 ^ 63 := by
    have h1 : 217 < 2 * 13 ^ 2 := by decide
    have h2 : 217 ^ 25 < (2 * 13 ^ 2) ^ 25 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : (2 * 13 ^ 2) ^ 25 = 2 ^ 25 * 13 ^ 50 := by ring
    have h4 : 13 ^ 50 ≤ 13 ^ 63 := Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le (h3 ▸ h2) (Nat.mul_le_mul_left _ h4)
  have h5_lt_217 : 2 ^ 25 * 5 ^ 63 < 217 ^ 25 := by
    have h1 : 2 ^ 5 * 5 ^ 13 < 217 ^ 5 := by norm_num
    have h2 : (2 ^ 5 * 5 ^ 13) ^ 5 < (217 ^ 5) ^ 5 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : 2 ^ 25 * 5 ^ 63 ≤ (2 ^ 5 * 5 ^ 13) ^ 5 := by
      rw [show (2 ^ 5 * 5 ^ 13) ^ 5 = 2 ^ 25 * 5 ^ 65 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))
    have h4 : (217 ^ 5) ^ 5 = 217 ^ 25 := by ring
    exact lt_of_le_of_lt h3 (h4 ▸ h2)
  have hσ41 : σ 1 (41 ^ 4) = 5 * 579281 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 41)]
    norm_num
  refine ⟨⟨hspoof_val, by decide, hrad3003, by rw [hrad3003]; decide, by decide, by decide, by decide⟩,
    ⟨hσ55, by decide, h217_lt_13, h5_lt_217⟩,
    ⟨by norm_num, by decide, by norm_num⟩,
    ⟨by norm_num, by decide, by decide, by decide, by decide,
      by norm_num, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨hσ41, by rw [hσ41]; exact dvd_mul_right 5 579281, by rw [hσ41]; decide⟩,
    ⟨by norm_num, by decide, by norm_num, by norm_num⟩⟩

end Strategy.Proofs
