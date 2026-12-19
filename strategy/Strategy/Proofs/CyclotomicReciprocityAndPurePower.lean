module

public import Strategy.Proofs.LockCEoOneCore

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Réciprocité cyclotomique pure `ℕ` et verrouillage `ALL-PURE-POWER-V_out` (`T20` Bloc 1)

Formalise en Lean `v4.37.0` (zéro `sorry`, zéro `axiom`, zéro `instance`) :
1. `super_cyclotomic_reciprocity_pure_nat` : réciprocité cyclotomique forte pure `ℕ`
   (`q ^ b ∣ M ^ 2 - M + 1` et `q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2)`).
2. `general_cyclotomic_reciprocity_sq_dvd_pure_nat` : cas `q ^ 2 ∣ Φ₃(q₀)` donnant
   `q < D ∧ 2 * q₀ ^ a < 3 * q ^ (2 * e - 1)` via `5 q² - 6 q - 3` mod `9`.
3. `modular_bound_of_dvd_phi3_add_cofactor_general_e` : borne modulaire
   `q₀ ^ (2 * a) < 4 * (g + 3) ^ a * q ^ (4 * e - 1)` pour tout `e ≥ 1`, `a ∈ {1, 2}`.
4. `lock_c_any_k_all_extra_prime_power_nielsen_bound` : percée `ALL-PURE-POWER-V_out`
   pour tout `k` sous `EffectiveABCConjectureStmt` seul (sans hypothèse `Poly = 0`).
5. `descartesSpoof_cyclotomic_reciprocity_filter` : filtre anti-*spoof* `100 % ℕ`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

/-- 1a. **Super-Réciprocité Cyclotomique pure `ℕ` (constante `1`, tout `e ≥ 1`, `a ∈ {1, 2}`, `1 ≤ b ≤ 2 e + 1`)** :
Si `D * q₀ ^ a = σ 1 (q ^ (2 * e))` et `q ^ b ∣ q₀ ^ 2 + q₀ + 1`, alors `q ^ b ∣ M ^ 2 - M + 1`
(où `M = (q - 1) * D`) et `q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2)`. -/
theorem super_cyclotomic_reciprocity_pure_nat
    {q₀ q e a b D : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq0 : 2 ≤ q₀)
    (_he1 : 1 ≤ e) (ha : a = 1 ∨ a = 2) (_hb1 : 1 ≤ b) (hb_le : b ≤ 2 * e + 1)
    (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e)))
    (hgb : q ^ b ∣ q₀ ^ 2 + q₀ + 1) :
    let M := (q - 1) * D
    q ^ b ∣ M ^ 2 - M + 1 ∧ q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2) := by
  dsimp only
  set M : ℕ := (q - 1) * D
  have hM_eq : M * q₀ ^ a + 1 = q ^ (2 * e + 1) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    have hmul : (q - 1) * (D * q₀ ^ a) = (q - 1) * σ 1 (q ^ (2 * e)) := congrArg ((q - 1) * ·) hσ
    have h1 : M * q₀ ^ a = (q - 1) * σ 1 (q ^ (2 * e)) := by dsimp only [M]; linarith
    omega
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hp
    · dsimp only [M] at hM_eq; simp only [mul_zero, zero_mul, zero_add] at hM_eq
      have : 3 ≤ q ^ (2 * e + 1) := le_trans hq3 (Nat.le_self_pow (by omega) q)
      omega
    · exact hp
  have hM_ge2 : 2 ≤ M := by
    have hq1 : 2 ≤ q - 1 := by omega
    have : 2 * 1 ≤ (q - 1) * D := Nat.mul_le_mul hq1 hD_pos
    simpa only [M, mul_one] using this
  have hqb_dvd_R : (q : ℤ) ^ b ∣ (M : ℤ) * (q₀ : ℤ) ^ a + 1 := by
    have hnat : q ^ b ∣ q ^ (2 * e + 1) := pow_dvd_pow q hb_le
    rw [← hM_eq] at hnat
    exact_mod_cast hnat
  have hqb_dvd_P : (q : ℤ) ^ b ∣ (q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1 := by exact_mod_cast hgb
  have hqb_dvd_z : (q : ℤ) ^ b ∣ (M : ℤ) ^ 2 - (M : ℤ) + 1 := by
    rcases ha with rfl | rfl
    · rw [pow_one] at hqb_dvd_R
      have hid : (M : ℤ) ^ 2 - (M : ℤ) + 1 =
          (M : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) - ((M : ℤ) * q₀ + 1) * ((M : ℤ) * q₀ + M - 1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hqb_dvd_P _) (dvd_mul_of_dvd_left hqb_dvd_R _)
    · set Pz : ℤ := (q₀ : ℤ) ^ 2 + q₀ + 1
      set Rz : ℤ := (M : ℤ) * (q₀ : ℤ) ^ 2 + 1
      have hid : (M : ℤ) ^ 2 - (M : ℤ) + 1 =
          2 * ((M : ℤ) - 1) * ((M : ℤ) * Pz - Rz) + (M : ℤ) * Rz - ((M : ℤ) * Pz - Rz) ^ 2 := by
        dsimp only [Pz, Rz]; ring
      have hPR : (q : ℤ) ^ b ∣ (M : ℤ) * Pz - Rz :=
        dvd_sub (dvd_mul_of_dvd_right hqb_dvd_P _) hqb_dvd_R
      rw [hid]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hPR _) (dvd_mul_of_dvd_right hqb_dvd_R _))
        (dvd_trans hPR (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have hqb_dvd_nat : q ^ b ∣ M ^ 2 - M + 1 := by
    have hle : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have hcast : ((M ^ 2 - M + 1 : ℕ) : ℤ) = (M : ℤ) ^ 2 - (M : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
    rw [← hcast] at hqb_dvd_z
    exact_mod_cast hqb_dvd_z
  have hqb_lt_M2 : q ^ b < M ^ 2 := by
    have hleM : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
    have hpos : 0 < M ^ 2 - M + 1 := by omega
    have hle : q ^ b ≤ M ^ 2 - M + 1 := Nat.le_of_dvd hpos hqb_dvd_nat
    omega
  have hM_q0_lt : M * q₀ ^ a < q ^ (2 * e + 1) := by omega
  have hmul_lt : q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2) := by
    have hq0_pos : 0 < q₀ ^ (2 * a) := pow_pos (by omega) _
    calc q ^ b * q₀ ^ (2 * a)
        < M ^ 2 * q₀ ^ (2 * a) := Nat.mul_lt_mul_of_pos_right hqb_lt_M2 hq0_pos
      _ = (M * q₀ ^ a) ^ 2 := by symm; rw [mul_pow, ← pow_mul, mul_comm a 2]
      _ < (q ^ (2 * e + 1)) ^ 2 := Nat.pow_lt_pow_left hM_q0_lt (by decide)
      _ = q ^ (4 * e + 2) := by rw [← pow_mul]; congr 1; ring
  exact ⟨hqb_dvd_nat, hmul_lt⟩

/-- 1b. **Réciprocité `q ^ 2 ∣ q₀ ^ 2 + q₀ + 1` pure `ℕ` (`q < D` exact via `5 q^2 - 6 q - 3` mod `9`)** :
pour tout `e ≥ 1`, `a ∈ {1, 2}`, `q ≥ 3` premier, `q ^ 2 ∣ q₀ ^ 2 + q₀ + 1 ∧ D * q₀ ^ a = σ 1 (q ^ (2 * e))`
implique `q < D ∧ 2 * q₀ ^ a < 3 * q ^ (2 * e - 1)`. -/
theorem general_cyclotomic_reciprocity_sq_dvd_pure_nat
    {q₀ q e a D : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he1 : 1 ≤ e) (ha : a = 1 ∨ a = 2)
    (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e))) (hgb : q ^ 2 ∣ q₀ ^ 2 + q₀ + 1) :
    q < D ∧ 2 * q₀ ^ a < 3 * q ^ (2 * e - 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hp
    · rw [zero_mul] at hσ; omega
    · exact hp
  have hq0_pos : 0 < q₀ := by
    rcases Nat.eq_zero_or_pos q₀ with rfl | hp
    · rcases ha with rfl | rfl
      · simp only [pow_one, mul_zero] at hσ; omega
      · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hσ; omega
    · exact hp
  have hσ_mod : q ^ 2 ∣ D * q₀ ^ a - (1 + q) := by
    have hsum : σ 1 (q ^ (2 * e)) = 1 + q + q ^ 2 * ∑ j ∈ Finset.range (2 * e - 1), q ^ j := by
      rw [sigma_one_prime_pow hq]
      have h2e : 2 * e + 1 = 2 + (2 * e - 1) := by omega
      rw [h2e, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]
    rw [hσ, hsum]
    exact ⟨∑ j ∈ Finset.range (2 * e - 1), q ^ j, by omega⟩
  have h1q_le : 1 + q ≤ D * q₀ ^ a := by
    rw [hσ, sigma_one_prime_pow hq]
    have hsub : Finset.range 2 ⊆ Finset.range (2 * e + 1) := Finset.range_mono (by omega)
    have hle : ∑ i ∈ Finset.range 2, q ^ i ≤ ∑ i ∈ Finset.range (2 * e + 1), q ^ i :=
      Finset.sum_le_sum_of_subset hsub
    have h2 : ∑ i ∈ Finset.range 2, q ^ i = 1 + q := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    rwa [h2] at hle
  have hq2_dvd_Q2 : (q : ℤ) ^ 2 ∣ (D : ℤ) * (q₀ : ℤ) ^ a - 1 - (q : ℤ) := by
    have hcast : ((D * q₀ ^ a - (1 + q) : ℕ) : ℤ) = (D : ℤ) * (q₀ : ℤ) ^ a - 1 - (q : ℤ) := by
      rw [Nat.cast_sub h1q_le]; push_cast; ring
    rw [← hcast]; exact_mod_cast hσ_mod
  have hq2_dvd_P : (q : ℤ) ^ 2 ∣ (q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1 := by exact_mod_cast hgb
  have hq2_dvd_poly_z : (q : ℤ) ^ 2 ∣ ((D : ℤ) + 2) * q + ((D : ℤ) ^ 2 + D + 1) := by
    rcases ha with rfl | rfl
    · rw [pow_one] at hq2_dvd_Q2
      obtain ⟨K, hK⟩ := hq2_dvd_Q2
      have hDq : (D : ℤ) * q₀ = 1 + q + (q : ℤ) ^ 2 * K := by linarith
      have h1 : (q : ℤ) ^ 2 ∣ (D : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) := dvd_mul_of_dvd_right hq2_dvd_P _
      have h2 : (D : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) - (((D : ℤ) + 2) * q + ((D : ℤ) ^ 2 + D + 1)) =
          (q : ℤ) ^ 2 * (K ^ 2 * q ^ 2 + 2 * K * q + (D + 2) * K + 1) := by
        have : (D : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) =
            ((D : ℤ) * q₀) ^ 2 + (D : ℤ) * ((D : ℤ) * q₀) + (D : ℤ) ^ 2 := by ring
        rw [this, hDq]; ring
      have h3 : (q : ℤ) ^ 2 ∣ (D : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) -
          (((D : ℤ) + 2) * q + ((D : ℤ) ^ 2 + D + 1)) := ⟨_, h2⟩
      have h4 := dvd_sub h1 h3
      simpa only [sub_sub_cancel] using h4
    · set Pz : ℤ := (q₀ : ℤ) ^ 2 + q₀ + 1
      set Q2 : ℤ := (D : ℤ) * (q₀ : ℤ) ^ 2 - 1 - q
      have hid : ((D : ℤ) + 2) * q + ((D : ℤ) ^ 2 + D + 1) =
          2 * ((D : ℤ) + 1 + q) * ((D : ℤ) * Pz - Q2) + (D : ℤ) * Q2 - ((D : ℤ) * Pz - Q2) ^ 2 - (q : ℤ) ^ 2 := by
        dsimp only [Pz, Q2]; ring
      have hPQ : (q : ℤ) ^ 2 ∣ (D : ℤ) * Pz - Q2 :=
        dvd_sub (dvd_mul_of_dvd_right hq2_dvd_P _) hq2_dvd_Q2
      rw [hid]
      exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hPQ _) (dvd_mul_of_dvd_right hq2_dvd_Q2 _))
        (dvd_trans hPQ (dvd_pow_self _ (by decide : 2 ≠ 0)))) dvd_rfl
  have hq2_dvd_poly : q ^ 2 ∣ (D + 2) * q + (D ^ 2 + D + 1) := by exact_mod_cast hq2_dvd_poly_z
  have hq_lt_D : q < D := by
    by_contra hle; push Not at hle
    rcases (by omega : D = q ∨ D = q - 1 ∨ D ≤ q - 2) with hDq | hqm1 | hqm2
    · rw [hDq] at hq2_dvd_poly
      obtain ⟨t, ht⟩ := hq2_dvd_poly
      have : (q + 2) * q + (q ^ 2 + q + 1) = 2 * q ^ 2 + 3 * q + 1 := by ring
      rw [this] at ht
      have ht2 : t ≤ 2 ∨ 3 ≤ t := by omega
      rcases ht2 with h2 | h3
      · nlinarith
      · rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | hq4
        · omega
        · have h3q : q ^ 2 * 3 ≤ q ^ 2 * t := Nat.mul_le_mul_left (q ^ 2) h3
          nlinarith
    · rw [hqm1] at hq2_dvd_poly
      obtain ⟨t, ht⟩ := hq2_dvd_poly
      have hval : (q - 1 + 2) * q + ((q - 1) ^ 2 + (q - 1) + 1) = 2 * q ^ 2 + 1 := by zify [show 1 ≤ q by omega]; ring
      rw [hval] at ht
      have ht_ge2 : 2 ≤ t := by nlinarith
      have : q ^ 2 ∣ 1 := ⟨t - 2, by zify [ht_ge2] at ht ⊢; linarith⟩
      have := Nat.le_of_dvd (by decide) this; nlinarith
    · have hlt2 : (D + 2) * q + (D ^ 2 + D + 1) < 2 * q ^ 2 := by
        zify [show 2 ≤ q by omega] at hqm2 ⊢; nlinarith
      obtain ⟨t, ht⟩ := hq2_dvd_poly
      have ht_eq1 : t = 1 := by
        have hpos : 0 < (D + 2) * q + (D ^ 2 + D + 1) := by positivity
        have ht1 : 1 ≤ t := by nlinarith
        nlinarith
      rw [ht_eq1, mul_one] at ht
      have hdisc_z : (2 * (D : ℤ) + q + 1) ^ 2 = 5 * (q : ℤ) ^ 2 - 6 * (q : ℤ) - 3 := by
        have hz : ((D : ℤ) + 2) * q + ((D : ℤ) ^ 2 + D + 1) = (q : ℤ) ^ 2 := by exact_mod_cast ht
        nlinarith
      set a9 : ℤ := (2 * (D : ℤ) + q + 1) % 9
      set b9 : ℤ := (q : ℤ) % 9
      have ha9_0 : 0 ≤ a9 := Int.emod_nonneg _ (by decide)
      have ha9_9 : a9 < 9 := Int.emod_lt_of_pos _ (by decide)
      have hb9_0 : 0 ≤ b9 := Int.emod_nonneg _ (by decide)
      have hb9_9 : b9 < 9 := Int.emod_lt_of_pos _ (by decide)
      have h9dvd : (9 : ℤ) ∣ a9 ^ 2 - (5 * b9 ^ 2 - 6 * b9 - 3) := by
        have hqa := Int.mul_ediv_add_emod (2 * (D : ℤ) + q + 1) 9
        have hqb := Int.mul_ediv_add_emod (q : ℤ) 9
        set ka := (2 * (D : ℤ) + q + 1) / 9; set kb := (q : ℤ) / 9
        have h1 : (2 * (D : ℤ) + q + 1) = 9 * ka + a9 := by linarith
        have h2 : (q : ℤ) = 9 * kb + b9 := by linarith
        rw [h1, h2] at hdisc_z
        exact ⟨-(9 * ka ^ 2 + 2 * ka * a9) + (45 * kb ^ 2 + 10 * kb * b9 - 6 * kb), by linarith⟩
      interval_cases a9 <;> interval_cases b9 <;> revert h9dvd <;> decide
  have h2σ : 2 * σ 1 (q ^ (2 * e)) < 3 * q ^ (2 * e) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    have hmul : (q - 1) * (2 * σ 1 (q ^ (2 * e))) < (q - 1) * (3 * q ^ (2 * e)) := by
      have h1 : (q - 1) * (2 * σ 1 (q ^ (2 * e))) = 2 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
      have h3 : q ^ (2 * e + 1) = q * q ^ (2 * e) := by rw [pow_succ, mul_comm]
      have hpos : 1 ≤ q ^ (2 * e) := pow_pos hq.pos _
      have hq1 : 1 ≤ q := by omega
      zify [hq1] at hgeom ⊢
      have h3z : (q : ℤ) ^ (2 * e + 1) = (q : ℤ) * (q : ℤ) ^ (2 * e) := by exact_mod_cast h3
      have hposz : (1 : ℤ) ≤ (q : ℤ) ^ (2 * e) := by exact_mod_cast hpos
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_mul : q * (2 * q₀ ^ a) < q * (3 * q ^ (2 * e - 1)) := by
    have h1 : q * (2 * q₀ ^ a) < 2 * (D * q₀ ^ a) := by
      have hlt := Nat.mul_lt_mul_of_pos_right hq_lt_D (Nat.mul_pos (by decide : 0 < 2) (pow_pos hq0_pos a))
      linarith
    have h2 : q * (3 * q ^ (2 * e - 1)) = 3 * q ^ (2 * e) := by
      have hpow : q * q ^ (2 * e - 1) = q ^ (2 * e) := by
        rw [← pow_succ', show 2 * e - 1 + 1 = 2 * e by omega]
      linarith
    rw [hσ] at h1; linarith
  exact ⟨hq_lt_D, Nat.lt_of_mul_lt_mul_left hq_mul⟩

/-- 1c. **Borne modulaire `q ∣ q₀ ^ 2 + q₀ + 1 + g` pure `ℕ` pour tout `e ≥ 1`, `a ∈ {1, 2}`** :
`q₀ ^ (2 * a) < 4 * (g + 3) ^ a * q ^ (4 * e - 1)`. -/
theorem modular_bound_of_dvd_phi3_add_cofactor_general_e
    {q₀ q e a D g : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he1 : 1 ≤ e) (hg1 : 1 ≤ g)
    (ha : a = 1 ∨ a = 2) (hdvd : q ∣ q₀ ^ 2 + q₀ + 1 + g) (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e))) :
    q₀ ^ (2 * a) < 4 * (g + 3) ^ a * q ^ (4 * e - 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hD_pos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | hp
    · rw [zero_mul] at hσ; omega
    · exact hp
  have hσ_mod1 : q ∣ D * q₀ ^ a - 1 := by
    have hsum : σ 1 (q ^ (2 * e)) = 1 + q * ∑ j ∈ Finset.range (2 * e), q ^ j := by
      rw [sigma_one_prime_pow hq, show 2 * e + 1 = 1 + 2 * e by omega, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add, pow_one]
    rw [hσ, hsum]; exact ⟨∑ j ∈ Finset.range (2 * e), q ^ j, by omega⟩
  have h1_le : 1 ≤ D * q₀ ^ a := by omega
  have hq_dvd_R : (q : ℤ) ∣ (D : ℤ) * (q₀ : ℤ) ^ a - 1 := by
    have hcast : ((D * q₀ ^ a - 1 : ℕ) : ℤ) = (D : ℤ) * (q₀ : ℤ) ^ a - 1 := by
      rw [Nat.cast_sub h1_le]; push_cast; ring
    rw [← hcast]; exact_mod_cast hσ_mod1
  have hq_dvd_P : (q : ℤ) ∣ (q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1 + (g : ℤ) := by exact_mod_cast hdvd
  have h2σ : σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    have hmul : (q - 1) * σ 1 (q ^ (2 * e)) < (q - 1) * (2 * q ^ (2 * e)) := by
      have h3 : q ^ (2 * e + 1) = q * q ^ (2 * e) := by rw [pow_succ, mul_comm]
      have hpos : 1 ≤ q ^ (2 * e) := pow_pos hq.pos _
      zify [show 1 ≤ q by omega] at hgeom ⊢
      have h3z : (q : ℤ) ^ (2 * e + 1) = (q : ℤ) * (q : ℤ) ^ (2 * e) := by exact_mod_cast h3
      have hposz : (1 : ℤ) ≤ (q : ℤ) ^ (2 * e) := by exact_mod_cast hpos
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  rcases ha with rfl | rfl
  · rw [pow_one] at hσ hq_dvd_R ⊢
    have hq_dvd_D : (q : ℤ) ∣ ((g : ℤ) + 1) * (D : ℤ) ^ 2 + (D : ℤ) + 1 := by
      have hid : ((g : ℤ) + 1) * (D : ℤ) ^ 2 + (D : ℤ) + 1 =
          (D : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - ((D : ℤ) * q₀ - 1) * ((D : ℤ) * q₀ + D + 1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hq_dvd_P _) (dvd_mul_of_dvd_left hq_dvd_R _)
    have hq_dvd_nat : q ∣ (g + 1) * D ^ 2 + D + 1 := by exact_mod_cast hq_dvd_D
    have hq_le : q ≤ (g + 3) * D ^ 2 := by
      have h1 : q ≤ (g + 1) * D ^ 2 + D + 1 := Nat.le_of_dvd (by positivity) hq_dvd_nat
      have : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
      have : 1 ≤ D ^ 2 := pow_pos hD_pos 2
      nlinarith
    have hq_mul : q * q₀ ^ 2 < q * (4 * (g + 3) * q ^ (4 * e - 1)) := by
      have hq4e : q * q ^ (4 * e - 1) = q ^ (4 * e) := by
        rw [← pow_succ', show 4 * e - 1 + 1 = 4 * e by omega]
      calc q * q₀ ^ 2
          ≤ (g + 3) * D ^ 2 * q₀ ^ 2 := Nat.mul_le_mul_right _ hq_le
        _ = (g + 3) * (D * q₀) ^ 2 := by ring
        _ = (g + 3) * (σ 1 (q ^ (2 * e))) ^ 2 := by rw [hσ]
        _ < (g + 3) * (2 * q ^ (2 * e)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2σ (by decide)) (by omega)
        _ = 4 * (g + 3) * (q ^ (2 * e)) ^ 2 := by ring
        _ = 4 * (g + 3) * q ^ (4 * e) := by rw [← pow_mul, show 2 * e * 2 = 4 * e by ring]
        _ = q * (4 * (g + 3) * q ^ (4 * e - 1)) := by rw [← hq4e]; ring
    exact Nat.lt_of_mul_lt_mul_left hq_mul
  · have hq_dvd_D : (q : ℤ) ∣ (((g : ℤ) + 1) * (D : ℤ) + 1) ^ 2 - (D : ℤ) := by
      set Pz : ℤ := (q₀ : ℤ) ^ 2 + q₀ + 1 + g
      set Rz : ℤ := (D : ℤ) * (q₀ : ℤ) ^ 2 - 1
      have h1 : (q : ℤ) ∣ (D : ℤ) * Pz - Rz := dvd_sub (dvd_mul_of_dvd_right hq_dvd_P _) hq_dvd_R
      have hid : (((g : ℤ) + 1) * (D : ℤ) + 1) ^ 2 - (D : ℤ) =
          ((D : ℤ) * Pz - Rz) ^ 2 - 2 * (D : ℤ) * (q₀ : ℤ) * ((D : ℤ) * Pz - Rz) + (D : ℤ) * Rz := by
        dsimp only [Pz, Rz]; ring
      rw [hid]
      exact dvd_add (dvd_sub (dvd_trans h1 (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_right h1 _))
        (dvd_mul_of_dvd_right hq_dvd_R _)
    have hlt_D : D < ((g + 1) * D + 1) ^ 2 := by
      have : 2 * D ≤ (g + 1) * D := Nat.mul_le_mul_right D (by omega)
      nlinarith
    have hpos_val : 0 < ((g + 1) * D + 1) ^ 2 - D := by omega
    have hq_dvd_nat : q ∣ ((g + 1) * D + 1) ^ 2 - D := by
      have hle : D ≤ ((g + 1) * D + 1) ^ 2 := hlt_D.le
      have hcast : ((((g + 1) * D + 1) ^ 2 - D : ℕ) : ℤ) = (((g : ℤ) + 1) * (D : ℤ) + 1) ^ 2 - (D : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [← hcast] at hq_dvd_D
      exact_mod_cast hq_dvd_D
    have hq_le : q ≤ (g + 3) ^ 2 * D ^ 2 := by
      have h1 : q ≤ ((g + 1) * D + 1) ^ 2 - D := Nat.le_of_dvd hpos_val hq_dvd_nat
      have h2 : (g + 1) * D + 1 ≤ (g + 3) * D := by nlinarith
      have h3 : ((g + 1) * D + 1) ^ 2 ≤ ((g + 3) * D) ^ 2 := Nat.pow_le_pow_left h2 2
      have h4 : ((g + 3) * D) ^ 2 = (g + 3) ^ 2 * D ^ 2 := by ring
      omega
    have hq_mul : q * q₀ ^ 4 < q * (4 * (g + 3) ^ 2 * q ^ (4 * e - 1)) := by
      have hq4e : q * q ^ (4 * e - 1) = q ^ (4 * e) := by
        rw [← pow_succ', show 4 * e - 1 + 1 = 4 * e by omega]
      calc q * q₀ ^ 4
          ≤ (g + 3) ^ 2 * D ^ 2 * q₀ ^ 4 := Nat.mul_le_mul_right _ hq_le
        _ = (g + 3) ^ 2 * (D * q₀ ^ 2) ^ 2 := by ring
        _ = (g + 3) ^ 2 * (σ 1 (q ^ (2 * e))) ^ 2 := by rw [hσ]
        _ < (g + 3) ^ 2 * (2 * q ^ (2 * e)) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2σ (by decide)) (by positivity)
        _ = 4 * (g + 3) ^ 2 * (q ^ (2 * e)) ^ 2 := by ring
        _ = 4 * (g + 3) ^ 2 * q ^ (4 * e) := by rw [← pow_mul, show 2 * e * 2 = 4 * e by ring]
        _ = q * (4 * (g + 3) ^ 2 * q ^ (4 * e - 1)) := by rw [← hq4e]; ring
    exact Nat.lt_of_mul_lt_mul_left hq_mul

/-- 2. **Percée `ALL-PURE-POWER-V_out` (`EffectiveABC` seul, tout `k`, zéro `Poly = 0`)** :
si tout `r ∈ V_out` vérifie `σ 1 (r ^ (2 * e_r)) = q ^ c` (`q ∈ P.index.primeFactors`, `1 ≤ c`),
alors `n < 2 ^ (4 ^ (1 + k * (R_max + 1)))`. -/
theorem lock_c_any_k_all_extra_prime_power_nielsen_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index = k →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        ∃ q ∈ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c) →
      n < B_fin := by
  classical
  set M : ℝ := max (K (1 / 24)) 1
  set Q_max : ℕ := max (Nat.ceil ((24 : ℝ) ^ 17 * M ^ 16)) 11
  set R_max : ℕ := max Q_max (Nat.ceil (K (1 / 24) ^ 9))
  have hR_ge11 : 11 ≤ R_max := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 ^ (4 ^ (1 + k * (R_max + 1))), fun n hodd hperf P hα1 hωk hpow ↦ ?_⟩
  set V_out : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
  have hm_pos : 0 < P.m := by
    dsimp only [OddPerfectParams.m]; exact Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq; have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq_m2 : q ∣ P.m ^ 2 := by
      have h1 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by
        dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring⟩
      exact dvd_trans hqd h1
    exact Nat.mem_primeFactors.mpr ⟨hqp, hqp.dvd_of_dvd_pow hq_m2, hm_pos.ne'⟩
  have hω_n : omega n = P.m.primeFactors.card + 1 := by
    unfold omega
    have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
      have hcop : Nat.Coprime P.p (P.m ^ 2) := P.hcop.pow_right 2
      have h1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
      conv_lhs => rw [h1]
      rw [hcop.primeFactors_mul, P.hp_prime.primeFactors,
        Nat.primeFactors_pow P.m (by decide : 2 ≠ 0), Finset.singleton_union]
    rw [hpf, Finset.card_insert_of_notMem]
    intro hp_m
    exact P.hp_prime.not_dvd_one
      (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hp_m))
  have hV_card : V_out.card + k = P.m.primeFactors.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hd_sub_m
    have h2 : P.index.primeFactors.card = k := hωk
    change (P.m.primeFactors \ P.index.primeFactors).card + k = P.m.primeFactors.card; omega
  have hm_n : P.m ∣ n := ⟨P.p ^ P.α * P.m, P.hn_eq.trans (by ring)⟩
  have hodd_m : ∀ x ∈ P.m.primeFactors, Odd x := fun x hx ↦
    Odd.of_dvd_nat hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hm_n)
  let Vq : ℕ → Finset ℕ := fun q ↦
    V_out.filter (fun r ↦ ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c)
  have hV_sub_biUnion : V_out ⊆ P.index.primeFactors.biUnion Vq := by
    intro r hr
    obtain ⟨q, hq_d, c, hc1, hσ⟩ := hpow r hr
    exact Finset.mem_biUnion.mpr ⟨q, hq_d, Finset.mem_filter.mpr ⟨hr, c, hc1, hσ⟩⟩
  have hVq_le : ∀ q ∈ P.index.primeFactors, (Vq q).card ≤ R_max := by
    intro q hq_d
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_d
    have hq_odd : Odd q := hodd_m q (hd_sub_m hq_d)
    have hq_ge3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
    by_cases h2 : 2 ≤ (Vq q).card
    · obtain ⟨r₁, hr₁, r₂, hr₂, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Vq q).card)
      have hinfo : ∀ r ∈ Vq q, r.Prime ∧ 3 ≤ r ∧ 1 ≤ P.m.factorization r ∧
          ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c := fun r hr ↦ by
        have hmem := Finset.mem_filter.mp hr
        have hrm := (Finset.mem_sdiff.mp hmem.1).1
        have hrp := Nat.prime_of_mem_primeFactors hrm
        have hro := hodd_m r hrm
        exact ⟨hrp, by have := hrp.two_le; have := Nat.odd_iff.mp hro; omega,
          (hrp.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hrm), hmem.2⟩
      have hq_le : q ≤ R_max := by
        obtain ⟨hr1p, hr1ge3, he1, c₁, hc1, hσ1⟩ := hinfo r₁ hr₁
        obtain ⟨hr2p, hr2ge3, he2, c₂, hc2, hσ2⟩ := hinfo r₂ hr₂
        have hge2 : ∀ {r c : ℕ}, r.Prime → 3 ≤ r → 1 ≤ P.m.factorization r → 2 ≤ c →
            σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c → q ≤ R_max := by
          intro r c hrp hr3 her hc2' hσ'
          rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
          · rcases (by have := hrp.eq_two_or_odd; omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
            · rcases (sq_sigma_three_pow_even_iff.mp hσ') with ⟨h0, _⟩ | ⟨_, h11⟩
              · omega
              · rw [h11]; exact hR_ge11
            · exfalso
              exact no_sq_sigma_prime_pow_even_of_prime_ge_five hrp hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
                (by simpa only [Nat.add_sub_cancel] using hσ')
          · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hrp hr3 hq_p hq_ge3 her hc3 hσ').2
            have hq_le_rq : (q : ℝ) ≤ ((r * q : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q hrp.pos
            exact le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hq_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
        by_cases hc12 : 2 ≤ c₁
        · exact hge2 hr1p hr1ge3 he1 hc12 hσ1
        · by_cases hc22 : 2 ≤ c₂
          · exact hge2 hr2p hr2ge3 he2 hc22 hσ2
          · have h1 : c₁ = 1 := by omega
            have h2' : c₂ = 1 := by omega
            rw [h1, pow_one] at hσ1; rw [h2', pow_one] at hσ2
            have he_ne : P.m.factorization r₁ ≠ P.m.factorization r₂ := by
              intro heq
              have hσ_eq : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) = σ 1 (r₂ ^ (2 * P.m.factorization r₁)) := by
                rw [hσ1, ← hσ2, heq]
              rw [sigma_one_prime_pow hr1p, sigma_one_prime_pow hr2p] at hσ_eq
              rcases lt_or_gt_of_ne hr12 with hlt | hgt
              · have hs : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i <
                    ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i :=
                  Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i)
                    ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩
                omega
              · have hs : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i <
                    ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i :=
                  Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hgt.le i)
                    ⟨1, Finset.mem_range.mpr (by omega), by simpa using hgt⟩
                omega
            rcases lt_or_gt_of_ne he_ne with hlt | hgt
            · have hg := goormaghtigh_complete_abc_bound K hABC hr2p hr1p hr2ge3 hr1ge3
                ⟨P.m.factorization r₁, rfl⟩ ⟨P.m.factorization r₂, rfl⟩
                (by omega) (by omega) (by simpa only [Nat.add_sub_cancel] using hσ2) (by simpa only [Nat.add_sub_cancel] using hσ1)
              exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
            · have hg := goormaghtigh_complete_abc_bound K hABC hr1p hr2p hr1ge3 hr2ge3
                ⟨P.m.factorization r₂, rfl⟩ ⟨P.m.factorization r₁, rfl⟩
                (by omega) (by omega) (by simpa only [Nat.add_sub_cancel] using hσ1) (by simpa only [Nat.add_sub_cancel] using hσ2)
              exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
      have hVq_sub : Vq q ⊆ (Finset.range (R_max + 1)).erase 0 := by
        intro r hr
        obtain ⟨hrp, hr3, her, c, hc1, hσ⟩ := hinfo r hr
        refine Finset.mem_erase.mpr ⟨hrp.ne_zero, Finset.mem_range.mpr ?_⟩
        rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc3
        · rw [pow_one] at hσ
          have h1 : r < r ^ (2 * P.m.factorization r) := by
            simpa only [pow_one] using Nat.pow_lt_pow_right hrp.one_lt (by omega : 1 < 2 * P.m.factorization r)
          have h2 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [sigma_one_prime_pow hrp, Finset.sum_range_succ]
            have hs : 0 < ∑ i ∈ Finset.range (2 * P.m.factorization r), r ^ i :=
              Finset.sum_pos (fun i _ ↦ pow_pos hrp.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
            omega
          omega
        · rcases (by have := hrp.eq_two_or_odd; omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
          · omega
          · exfalso
            exact no_sq_sigma_prime_pow_even_of_prime_ge_five hrp hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ)
        · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hrp hr3 hq_p hq_ge3 her hc3 hσ).2
          have hr_le_rq : (r : ℝ) ≤ ((r * q : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hq_p.pos
          have hr_le : r ≤ R_max := le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hr_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
          omega
      have hcard := Finset.card_le_card hVq_sub
      have h4 : ((Finset.range (R_max + 1)).erase 0).card = R_max := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), Finset.card_range]; omega
      omega
    · omega
  have hV_le_kR : V_out.card ≤ k * R_max := by
    calc V_out.card ≤ (P.index.primeFactors.biUnion Vq).card := Finset.card_le_card hV_sub_biUnion
      _ ≤ ∑ q ∈ P.index.primeFactors, (Vq q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ P.index.primeFactors, R_max := Finset.sum_le_sum hVq_le
      _ = P.index.primeFactors.card * R_max := by simp
      _ = k * R_max := by rw [show P.index.primeFactors.card = k from hωk]
  have hω_le : omega n ≤ 1 + k * (R_max + 1) := by
    have : k * (R_max + 1) = k * R_max + k := by ring
    omega
  exact lt_of_lt_of_le (nielsen_upper_bound n hodd hperf)
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hω_le))

/-- 3. **Filtre anti-*spoof* `100 % ℕ` pour `CyclotomicReciprocityAndPurePower.lean`** :
certifie le *spoof* de Descartes (`(spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2`,
`22021` composé, `¬ Nat.Perfect (spoofValue descartesSpoof).natAbs`, `22021 ∤ q² + q + 1`
pour `q ∈ {3, 7, 11, 13}`) ainsi que des témoins exacts `ℕ` des identités de réciprocité
(`13² + 13 + 1 = 3 · 61`, `3 ∣ 2² - 2 + 1`, `13 ∣ 36² - 36 + 1`, `313² + 313 + 1 = 3 · 181²`). -/
theorem descartesSpoof_cyclotomic_reciprocity_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ q ^ 2 + q + 1)) ∧
    (Nat.Prime 13 ∧ Nat.Prime 61 ∧ 13 ^ 2 + 13 + 1 = 3 * 61 ∧
      3 ∣ 2 ^ 2 - 2 + 1 ∧ 13 ∣ 36 ^ 2 - 36 + 1) ∧
    (Nat.Prime 313 ∧ Nat.Prime 181 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) := by
  have h1 := descartesSpoof_and_eo_two_complete_filter.1
  have hnotperf := descartesSpoof_true_radical_eq_and_not_perfect.2
  refine ⟨⟨h1.1, h1.2.1, hnotperf, fun q hq ↦ ?_⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by decide⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

end Strategy.Proofs
