module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoOneGOneVoletADeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCEoTwoComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCEoOneOmegaThreeMod3Eq2

/-!
# Verrou C (`P.α = 1`, `e₀ = 1`, `ω(d) = 3`) — Volet B (`q₀ % 3 = 1`, `B1–B4`) et pont `V10`

Sous `EffectiveABCConjectureStmt K` seul (`N = 480`, `0 Poly = 0`, zéro coût sur `R` et `B`) :
1. **`alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc`** : ferme `4/5` scissions
   (`B1–B4`) du cas `q₀ % 3 = 1`, `P.index.primeFactors = {q₀, q₁, 3}` avec `rad(d) < K(1/480)^107`.
2. **`assembly_v10_e0_one_omega_three_bridge_of_partA`** : pont exact vers `AssemblyStatusV10.lean`
   isolant l'unique scission résiduelle `B5` sur `ResLockCOmegaGe3GGt1V10`.
3. **`descartesSpoof_t26_v10_filter`** : filtre anti-*spoof* et témoins exacts `100 % ℕ`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Auxiliaires locaux (`_t26c`) -/

private theorem abc_nat_pow_gcd_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (N : ℕ) (hN : 0 < N) {a b c R : ℕ}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ N < (Nat.gcd a b : ℝ) ^ N * K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgc : g ∣ c := habc ▸ dvd_add hga hgb
  set a' := a / g; set b' := b / g; set c' := c / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
  have hb_eq : g * b' = b := Nat.mul_div_cancel' hgb
  have hc_eq : g * c' = c := Nat.mul_div_cancel' hgc
  have ha'_pos : 0 < a' := by nlinarith
  have hb'_pos : 0 < b' := by nlinarith
  have habc' : a' + b' = c' := Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrad' : radical (a' * b' * c') ≤ R := by
    have hdvd : a' * b' * c' ∣ a * b * c := ⟨g ^ 3, by calc a * b * c = (g * a') * (g * b') * (g * c') := by rw [ha_eq, hb_eq, hc_eq]
      _ = a' * b' * c' * g ^ 3 := by ring⟩
    have hr1 : radical (a' * b' * c') ∣ radical (a * b * c) := by
      unfold radical
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hdvd, (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'⟩
    exact le_trans (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos) hr1) hrad
  have h1 := abc_nat_pow_e1o3 K hABC N ha'_pos hb'_pos habc' hcop' hrad' hN
  calc (c : ℝ) ^ N = ((g : ℝ) * (c' : ℝ)) ^ N := by rw [← hc_eq]; push_cast; rfl
    _ = (g : ℝ) ^ N * (c' : ℝ) ^ N := mul_pow _ _ _
    _ < (g : ℝ) ^ N * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
        mul_lt_mul_of_pos_left h1 (pow_pos (Nat.cast_pos.mpr hg_pos) N)
    _ = (g : ℝ) ^ N * K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by ring

private theorem abc_480_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  simpa only [Nat.cast_ofNat] using abc_nat_pow_e1o3 K hABC 480 ha hb habc hcop hrad (by decide)

private theorem abc_480_gcd_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hrad : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 480 < (Nat.gcd a b : ℝ) ^ 480 * K (1 / (480 : ℝ)) ^ 480 * (R : ℝ) ^ 481 := by
  simpa only [Nat.cast_ofNat] using abc_nat_pow_gcd_t26c K hABC 480 (by decide) ha hb habc hrad

private theorem pow_add_eq_t26c {x : ℝ} {a b c : ℕ} (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

private theorem pow_mul_eq_t26c {x : ℝ} {a b c : ℕ} (h : a * b = c) : (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

private theorem not_nine_dvd_phi3_t26c (x : ℕ) : ¬ (9 ∣ x ^ 2 + x + 1) := by
  intro hd
  have h0 : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hm : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 := by
    simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hm] at h0
  have hlt : x % 9 < 9 := Nat.mod_lt x (by decide)
  interval_cases (x % 9) <;> norm_num at h0

private theorem not_three_dvd_phi5_t26c (x : ℕ) : ¬ (3 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1) := by
  intro hd
  have h0 : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hm : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 3 =
      ((x % 3) ^ 4 + (x % 3) ^ 3 + (x % 3) ^ 2 + (x % 3) + 1) % 3 := by
    simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
  rw [hm] at h0
  have hlt : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases (x % 3) <;> norm_num at h0

private theorem rad_bound_t26c (K0 : ℝ) (hK10 : 10 < K0) {d q₀ q₁ : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hrad_eq : radical d = 3 * q₀ * q₁)
    (E₀ E₁ : ℕ) (h0 : (q₀ : ℝ) < K0 ^ E₀) (h1 : (q₁ : ℝ) < K0 ^ E₁) (hsum : E₀ + E₁ + 1 ≤ 107) :
    (radical d : ℝ) < K0 ^ 107 := by
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hq₀_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  rw [hrad_eq]; push_cast
  calc (3 : ℝ) * (q₀ : ℝ) * (q₁ : ℝ)
      < K0 * K0 ^ E₀ * K0 ^ E₁ :=
        mul_lt_mul'' (mul_lt_mul'' (by linarith) h0 (by norm_num) hq₀_r.le) h1
          (mul_nonneg (by norm_num) hq₀_r.le) hq₁_r.le
    _ = K0 ^ (1 + E₀ + E₁) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    _ ≤ K0 ^ 107 := pow_le_pow_right₀ hK1 (by omega)

private theorem abc_480_elim_pow_t26c {x B C K0 : ℝ} {eK k D eC : ℕ}
    (hx : 0 < x) (hK10 : 10 < K0) (hC_nn : 0 ≤ C)
    (hxB : x ^ (k * 481 + D) ≤ B ^ 480)
    (hBC : B ^ 480 < K0 ^ eK * (C * x ^ k) ^ 481)
    (hC : C ≤ K0 ^ eC) :
    x ^ D < K0 ^ (eK + 481 * eC) := by
  have hK_pos : 0 < K0 := by linarith
  have hCK : C ^ 481 ≤ K0 ^ (481 * eC) := by
    calc C ^ 481 ≤ (K0 ^ eC) ^ 481 := pow_le_pow_left₀ hC_nn hC 481
      _ = K0 ^ (481 * eC) := by rw [← pow_mul, mul_comm]
  have hmul : x ^ (k * 481) * x ^ D < x ^ (k * 481) * K0 ^ (eK + 481 * eC) := by
    calc x ^ (k * 481) * x ^ D = x ^ (k * 481 + D) := by rw [← pow_add]
      _ ≤ B ^ 480 := hxB
      _ < K0 ^ eK * (C * x ^ k) ^ 481 := hBC
      _ = K0 ^ eK * (C ^ 481 * x ^ (k * 481)) := by rw [mul_pow, ← pow_mul]
      _ ≤ K0 ^ eK * (K0 ^ (481 * eC) * x ^ (k * 481)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCK (pow_nonneg hx.le _)) (pow_nonneg hK_pos.le _)
      _ = x ^ (k * 481) * K0 ^ (eK + 481 * eC) := by rw [← mul_assoc, ← pow_add]; ring
  exact lt_of_mul_lt_mul_left hmul (pow_pos hx _).le

private theorem abc_480_elim_t26c {x B C K0 : ℝ} {eK k D eC F : ℕ}
    (hx : 0 < x) (hK10 : 10 < K0) (hC_nn : 0 ≤ C) (hD : 0 < D)
    (hxB : x ^ (k * 481 + D) ≤ B ^ 480)
    (hBC : B ^ 480 < K0 ^ eK * (C * x ^ k) ^ 481)
    (hC : C ≤ K0 ^ eC) (hF : eK + 481 * eC ≤ F * D) :
    x < K0 ^ F :=
  lt_pow_of_pow_lt_pow_e1o3 (by linarith) hD
    (abc_480_elim_pow_t26c hx hK10 hC_nn hxB hBC hC) hF

private theorem sigma_prime_pow_eq_three_pow_n480_t26c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₁ e₁ d₂ : ℕ} (hq₁ : q₁.Prime) (he₁ : 1 ≤ e₁)
    (hσ : σ 1 (q₁ ^ (2 * e₁)) = 3 ^ d₂) :
    2 ≤ e₁ ∧ (q₁ : ℝ) < K (1 / (480 : ℝ)) ∧ ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 5 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.pos
  have he₁_ge2 : 2 ≤ e₁ := by
    by_contra hlt
    have he1 : e₁ = 1 := by omega
    rw [he1, mul_one, sigma_one_prime_pow hq₁] at hσ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσ
    have hphi3 : q₁ ^ 2 + q₁ + 1 = 3 ^ d₂ := by linarith
    rcases (by omega : d₂ ≤ 1 ∨ 2 ≤ d₂) with hd1 | hd2
    · have h3le : 3 ^ d₂ ≤ 3 := by interval_cases d₂ <;> decide
      have : 2 ≤ q₁ := hq₁.two_le; nlinarith
    · exact not_nine_dvd_phi3_t26c q₁
        (by rw [hphi3]; exact dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 hd2))
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁ (2 * e₁)
  rw [hσ] at hgeom
  have hrad : radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1)) ≤ 3 * q₁ ^ 2 := by
    have hpos : 0 < 3 * (q₁ - 1) * q₁ :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by have := hq₁.two_le; omega)) hq₁.pos
    have hd : radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1)) ∣ 3 * (q₁ - 1) * q₁ := by
      refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr h ↦ ?_
      rw [one_mul] at h
      rcases hr.dvd_mul.mp h with h1 | h2
      · rcases hr.dvd_mul.mp h1 with hsub | h3p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub 3) q₁
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) _) q₁
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2) _
    calc radical (1 * ((q₁ - 1) * 3 ^ d₂) * q₁ ^ (2 * e₁ + 1))
        ≤ 3 * (q₁ - 1) * q₁ := Nat.le_of_dvd hpos hd
      _ ≤ 3 * q₁ * q₁ := Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (Nat.sub_le q₁ 1))
      _ = 3 * q₁ ^ 2 := by ring
  have habc := abc_480_t26c K hABC (by decide)
    (Nat.mul_pos (by have := hq₁.two_le; omega) (pow_pos (by decide : 0 < 3) d₂))
    hgeom (Nat.coprime_one_left _) hrad
  have hmain : (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) < K0 ^ 961 := by
    have hxB : (q₁ : ℝ) ^ (2 * 481 + (480 * (2 * e₁ - 1) - 2)) ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 := by
      push_cast; rw [← pow_mul]; exact le_of_eq (congrArg ((q₁ : ℝ) ^ ·) (by omega))
    have hBC : ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((3 : ℝ) * (q₁ : ℝ) ^ 2) ^ 481 := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using habc
    exact abc_480_elim_pow_t26c hq₁_r hK10 (by norm_num) hxB hBC (by rw [pow_one]; linarith)
  have hq₁_lt : (q₁ : ℝ) < K0 := by
    have h1 : (q₁ : ℝ) ^ 1438 < K0 ^ 961 := lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hmain
    simpa only [pow_one] using lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 1438) h1 (by decide : 961 ≤ 1 * 1438)
  have hq₁_2e₁_lt : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K0 ^ 5 := by
    have h1 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) ^ 239 < K0 ^ 961 := by
      calc ((q₁ ^ (2 * e₁) : ℕ) : ℝ) ^ 239 = (q₁ : ℝ) ^ (2 * e₁ * 239) := by push_cast; rw [← pow_mul]
        _ ≤ (q₁ : ℝ) ^ (480 * (2 * e₁ - 1) - 2) := pow_le_pow_right₀ hq₁_ge1 (by omega)
        _ < K0 ^ 961 := hmain
    exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 239) h1 (by decide : 961 ≤ 5 * 239)
  exact ⟨he₁_ge2, hq₁_lt, hq₁_2e₁_lt⟩

private theorem b1_split_n480_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {d q₀ q₁ e₁ e₂ c₁ d₂ : ℕ}
    (hq₀_p : q₀.Prime) (hq₁_p : q₁.Prime) (he₁ : 1 ≤ e₁)
    (hrad_eq : radical d = 3 * q₀ * q₁)
    (hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = 3 ^ d₂)
    (hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ ^ 2 * q₁ ^ c₁) :
    (radical d : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hq₀_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₁_1 : (q₁ : ℝ) < K0 := (sigma_prime_pow_eq_three_pow_n480_t26c K hABC hq₁_p he₁ hσ1_eq).2.1
  have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
  rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
  have hrad3 : radical (1 * (2 * (q₀ ^ 2 * q₁ ^ c₁)) * 3 ^ (2 * e₂ + 1)) ≤ 6 * q₀ * q₁ := by
    have hpos : 0 < 6 * q₀ * q₁ := Nat.mul_pos (Nat.mul_pos (by decide) hq₀_p.pos) hq₁_p.pos
    refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_)
    rw [one_mul] at hd
    rcases hr.dvd_mul.mp hd with h1 | h3p
    · rcases hr.dvd_mul.mp h1 with h2 | hqq
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _) _
      · rcases hr.dvd_mul.mp hqq with hq0p | hq1p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _) _
  have habc3 := abc_480_t26c K hABC (by decide)
    (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos hq₁_p.pos c₁)))
    hgeom3 (Nat.coprime_one_left _) hrad3
  have hq₀_2_le : q₀ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
    have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; nlinarith
  have h6q1 : (6 : ℝ) * (q₁ : ℝ) < K0 ^ 2 := by
    calc (6 : ℝ) * (q₁ : ℝ) < K0 * K0 := mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le
      _ = K0 ^ 2 := by ring
  have hq₀_4 : (q₀ : ℝ) < K0 ^ 4 := by
    have hxB : (q₀ : ℝ) ^ (1 * 481 + 479) ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := by
      rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₀_2_le) 480
    rw [show ((6 * q₀ * q₁ : ℕ) : ℝ) = (6 * (q₁ : ℝ)) * (q₀ : ℝ) ^ 1 by push_cast; ring] at habc3
    exact abc_480_elim_t26c hq₀_r hK10 (by positivity) (by decide) hxB habc3 h6q1.le (by decide)
  exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq 4 1 hq₀_4 (by simpa only [pow_one] using hq₁_1) (by decide)

private theorem b2_split_n480_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {d q₀ q₁ e₁ e₂ c₁ d₂ : ℕ}
    (hq₀_p : q₀.Prime) (hq₁_p : q₁.Prime) (hne03 : q₀ ≠ 3) (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂)
    (hrad_eq : radical d = 3 * q₀ * q₁)
    (hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ ^ 2 * 3 ^ d₂)
    (hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₁ ^ c₁) :
    (radical d : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hq₀_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  have hc₁_ge1 : 1 ≤ c₁ := by
    by_contra hz
    have h0 : c₁ = 0 := by omega
    rw [h0, pow_zero] at hσ3_eq
    have := prime_pow_lt_sigma_e1o3 Nat.prime_three (by omega : 1 ≤ 2 * e₂)
    have := pow_pos (by decide : 0 < 3) (2 * e₂); omega
  have hrad1 : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ≤ 3 * q₁ ^ 2 * q₀ := by
    have hpos : 0 < 3 * (q₁ - 1) * q₁ * q₀ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by have := hq₁_p.two_le; omega)) hq₁_p.pos) hq₀_p.pos
    have hd : radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1)) ∣ 3 * (q₁ - 1) * q₁ * q₀ := by
      refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr h ↦ ?_
      rw [one_mul] at h
      rcases hr.dvd_mul.mp h with h1 | hq1p
      · rcases hr.dvd_mul.mp h1 with hsub | hqq
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsub 3) q₁) q₀
        · rcases hr.dvd_mul.mp hqq with hq0p | h3p
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _) _
    calc radical (1 * ((q₁ - 1) * (q₀ ^ 2 * 3 ^ d₂)) * q₁ ^ (2 * e₁ + 1))
        ≤ 3 * (q₁ - 1) * q₁ * q₀ := Nat.le_of_dvd hpos hd
      _ ≤ 3 * q₁ * q₁ * q₀ :=
          Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (Nat.sub_le q₁ 1)))
      _ = 3 * q₁ ^ 2 * q₀ := by ring
  rcases (by omega : 2 ≤ c₁ ∨ c₁ = 1) with hc₁_ge2 | hc₁_eq1
  · have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
    have hrad3 : radical (1 * (2 * q₁ ^ c₁) * 3 ^ (2 * e₂ + 1)) ≤ 6 * q₁ := by
      have hpos : 0 < 6 * q₁ := Nat.mul_pos (by decide) hq₁_p.pos
      refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_)
      rw [one_mul] at hd
      rcases hr.dvd_mul.mp hd with h1 | h3p
      · rcases hr.dvd_mul.mp h1 with h2 | hq1p
        · exact dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq1p) _
      · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
    have habc3 := abc_480_t26c K hABC (by decide)
      (Nat.mul_pos (by decide) (pow_pos hq₁_p.pos c₁)) hgeom3 (Nat.coprime_one_left _) hrad3
    have hq₁_sq_le : q₁ ^ 2 ≤ 3 ^ (2 * e₂ + 1) := by
      have hpow : q₁ ^ 2 ≤ q₁ ^ c₁ := Nat.pow_le_pow_right hq₁_p.pos hc₁_ge2; omega
    have hq₁_3 : (q₁ : ℝ) < K0 ^ 3 := by
      have hxB : (q₁ : ℝ) ^ (1 * 481 + 479) ≤ ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := by
        rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₁_sq_le) 480
      have hBC : ((3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 : ℝ) * (q₁ : ℝ) ^ 1) ^ 481 := by
        simpa only [pow_one, Nat.cast_mul, Nat.cast_ofNat] using habc3
      exact abc_480_elim_t26c hq₁_r hK10 (by norm_num) (by decide) hxB hBC (by rw [pow_one]; linarith) (by decide)
    have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσ1_eq] at hgeom1
    have habc1 := abc_480_t26c K hABC (by decide)
      (Nat.mul_pos (by have := hq₁_p.two_le; omega) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos (by decide : 0 < 3) d₂)))
      hgeom1 (Nat.coprime_one_left _) hrad1
    have hq₀_2_le : q₀ ^ 2 ≤ q₁ ^ (2 * e₁ + 1) := by
      have h1 : 1 ≤ q₁ - 1 := by have := hq₁_p.two_le; omega
      have h2 : 1 ≤ 3 ^ d₂ := pow_pos (by decide : 0 < 3) d₂
      nlinarith
    have h3q1sq : (3 : ℝ) * (q₁ : ℝ) ^ 2 < K0 ^ 7 := by
      calc (3 : ℝ) * (q₁ : ℝ) ^ 2 < K0 * (K0 ^ 3) ^ 2 :=
            mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hq₁_3 hq₁_r.le (by decide)) (by norm_num) (pow_nonneg hq₁_r.le 2)
        _ = K0 ^ 7 := by rw [pow_mul_eq_t26c (by decide : 3 * 2 = 6), ← pow_succ']
    have hq₀_9 : (q₀ : ℝ) < K0 ^ 9 := by
      have hxB : (q₀ : ℝ) ^ (1 * 481 + 479) ≤ ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 := by
        rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq₀_2_le) 480
      have hBC : ((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((3 * (q₁ : ℝ) ^ 2) * (q₀ : ℝ) ^ 1) ^ 481 := by
        simpa only [pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using habc1
      exact abc_480_elim_t26c hq₀_r hK10 (by positivity) (by decide) hxB hBC h3q1sq.le (by decide)
    exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq 9 3 hq₀_9 hq₁_3 (by decide)
  · rw [hc₁_eq1, pow_one] at hσ3_eq
    rcases (by omega : e₁ = 1 ∨ 2 ≤ e₁) with he₁_1 | he₁_2
    · have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
      rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
      have hphi3_1 : q₁ ^ 2 + q₁ + 1 = q₀ ^ 2 * 3 ^ d₂ := by
        have h := hσ1_eq
        rw [he₁_1, mul_one, sigma_one_prime_pow hq₁_p] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
      have hsq3 : 3 ^ (4 * e₂ + 2) + 3 = 4 * q₀ ^ 2 * 3 ^ d₂ := by
        have h1 : (2 * q₁ + 1) ^ 2 + 3 = 4 * (q₁ ^ 2 + q₁ + 1) := by ring
        have h2 : 2 * q₁ + 1 = 3 ^ (2 * e₂ + 1) := by omega
        rw [h2, ← pow_mul, show (2 * e₂ + 1) * 2 = 4 * e₂ + 2 by ring, hphi3_1] at h1; linarith
      have hd₂_eq1 : d₂ = 1 := by
        have hd_le1 : d₂ ≤ 1 := by
          by_contra hgt
          exact not_nine_dvd_phi3_t26c q₁
            (by rw [hphi3_1]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
        have h3dvd : 3 ∣ 4 * q₀ ^ 2 * 3 ^ d₂ := by
          rw [← hsq3]; exact dvd_add (dvd_pow_self 3 (by omega)) dvd_rfl
        by_contra hne1
        have h0 : d₂ = 0 := by omega
        rw [h0, pow_zero, mul_one] at h3dvd
        rcases Nat.prime_three.dvd_mul.mp h3dvd with h4 | hq02
        · exact absurd h4 (by decide)
        · exact hne03 (((hq₀_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hq02)).resolve_left (by decide)).symm)
      have habc_eq : 1 + 3 ^ (4 * e₂ + 1) = 4 * q₀ ^ 2 := by
        rw [hd₂_eq1, pow_one] at hsq3
        have : 3 * (1 + 3 ^ (4 * e₂ + 1)) = 3 * (4 * q₀ ^ 2) := by
          calc 3 * (1 + 3 ^ (4 * e₂ + 1)) = 3 ^ (4 * e₂ + 2) + 3 := by rw [pow_succ']; ring
            _ = 4 * q₀ ^ 2 * 3 := hsq3
            _ = 3 * (4 * q₀ ^ 2) := by ring
        omega
      have hrad : radical (1 * 3 ^ (4 * e₂ + 1) * (4 * q₀ ^ 2)) ≤ 6 * q₀ := by
        have hpos : 0 < 6 * q₀ := Nat.mul_pos (by decide) hq₀_p.pos
        refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_)
        rw [one_mul] at hd
        rcases hr.dvd_mul.mp hd with h3p | h4q
        · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
        · rcases hr.dvd_mul.mp h4q with h4 | hq0p
          · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)) (by decide : 2 ∣ 6)) _
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq0p) _
      have habc := abc_480_t26c K hABC (by decide) (pow_pos (by decide) _)
        habc_eq (Nat.coprime_one_left _) hrad
      have hq₀_3 : (q₀ : ℝ) < K0 ^ 3 := by
        have hxB : (q₀ : ℝ) ^ (1 * 481 + 479) ≤ ((4 * q₀ ^ 2 : ℕ) : ℝ) ^ 480 := by
          rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by nlinarith : q₀ ^ 2 ≤ 4 * q₀ ^ 2)) 480
        have hBC : ((4 * q₀ ^ 2 : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 : ℝ) * (q₀ : ℝ) ^ 1) ^ 481 := by
          simpa only [pow_one, Nat.cast_mul, Nat.cast_ofNat] using habc
        exact abc_480_elim_t26c hq₀_r hK10 (by norm_num) (by decide) hxB hBC (by rw [pow_one]; linarith) (by decide)
      have hq₁_lt_2q₀ : q₁ < 2 * q₀ := by
        have hsq : q₁ ^ 2 < (2 * q₀) ^ 2 := by rw [hd₂_eq1, pow_one] at hphi3_1; nlinarith
        by_contra hge
        have hle : (2 * q₀) ^ 2 ≤ q₁ ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hq₁_4 : (q₁ : ℝ) < K0 ^ 4 := by
        calc (q₁ : ℝ) < 2 * (q₀ : ℝ) := by exact_mod_cast hq₁_lt_2q₀
          _ < K0 * K0 ^ 3 := mul_lt_mul'' (by linarith) hq₀_3 (by norm_num) hq₀_r.le
          _ = K0 ^ 4 := by rw [← pow_succ']
      exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq 3 4 hq₀_3 hq₁_4 (by decide)
    · have hK1 : (1 : ℝ) ≤ K0 := by linarith
      have hK_pos : 0 < K0 := by linarith
      have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
      rw [hσ1_eq] at hgeom1
      have habc1 := abc_480_t26c K hABC (by decide)
        (Nat.mul_pos (by have := hq₁_p.two_le; omega) (Nat.mul_pos (pow_pos hq₀_p.pos 2) (pow_pos (by decide : 0 < 3) d₂)))
        hgeom1 (Nat.coprime_one_left _) hrad1
      have hq₀_sq_lt : q₀ ^ 2 < 2 * q₁ ^ (2 * e₁) := by
        have h1 : q₀ ^ 2 ≤ q₀ ^ 2 * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 3) d₂)
        exact lt_of_le_of_lt (hσ1_eq ▸ h1) (sigma_prime_pow_lt_two_pow_e1o3 hq₁_p)
      have hsq := pow_lt_pow_left₀ habc1 (by positivity) (by decide : 2 ≠ 0)
      have hR2 : ((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 2 < 18 * (q₁ : ℝ) ^ (2 * e₁ + 4) := by
        push_cast
        have hq0r : (q₀ : ℝ) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast hq₀_sq_lt
        calc ((3 : ℝ) * (q₁ : ℝ) ^ 2 * (q₀ : ℝ)) ^ 2 = 9 * (q₁ : ℝ) ^ 4 * (q₀ : ℝ) ^ 2 := by ring
          _ < 9 * (q₁ : ℝ) ^ 4 * (2 * (q₁ : ℝ) ^ (2 * e₁)) :=
              mul_lt_mul_of_pos_left hq0r (mul_pos (by norm_num) (pow_pos hq₁_r 4))
          _ = 18 * (q₁ : ℝ) ^ (2 * e₁ + 4) := by rw [pow_add]; ring
      have h18K : (18 : ℝ) ^ 481 < K0 ^ 962 := by
        calc (18 : ℝ) ^ 481 < (K0 ^ 2) ^ 481 := pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
          _ = K0 ^ 962 := pow_mul_eq_t26c (by decide : 2 * 481 = 962)
      have hmain : (q₁ : ℝ) ^ (958 * e₁ - 964) < K0 ^ 1922 := by
        have hL : (((q₁ ^ (2 * e₁ + 1) : ℕ) : ℝ) ^ 480) ^ 2 =
            (q₁ : ℝ) ^ (962 * e₁ + 1924) * (q₁ : ℝ) ^ (958 * e₁ - 964) := by
          push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]
          exact congrArg ((q₁ : ℝ) ^ ·) (by omega)
        have hR : (K0 ^ 480 * ((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 481) ^ 2 <
            (q₁ : ℝ) ^ (962 * e₁ + 1924) * K0 ^ 1922 := by
          rw [mul_pow, pow_mul_eq_t26c (by decide : 480 * 2 = 960), ← pow_mul, mul_comm 481 2, pow_mul]
          calc K0 ^ 960 * (((3 * q₁ ^ 2 * q₀ : ℕ) : ℝ) ^ 2) ^ 481
              < K0 ^ 960 * (18 * (q₁ : ℝ) ^ (2 * e₁ + 4)) ^ 481 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 960)
            _ = K0 ^ 960 * ((18 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 1924)) := by
                rw [mul_pow, ← pow_mul, show (2 * e₁ + 4) * 481 = 962 * e₁ + 1924 by ring]
            _ < K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 1924)) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h18K (pow_pos hq₁_r _)) (pow_pos hK_pos 960)
            _ = (q₁ : ℝ) ^ (962 * e₁ + 1924) * K0 ^ 1922 := by
                rw [← mul_assoc, pow_add_eq_t26c (by decide : 960 + 962 = 1922), mul_comm]
        exact lt_of_mul_lt_mul_left (lt_trans (lt_of_eq_of_lt hL.symm hsq) hR) (pow_pos hq₁_r _).le
      have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K0 ^ 1922 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 = (q₁ : ℝ) ^ (476 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ - 964) := pow_le_pow_right₀ hq₁_ge1 (by omega)
          _ < K0 ^ 1922 := hmain
      have hq₁e_5 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 5 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 476) h476 (by decide : 1922 ≤ 5 * 476)
      have hq₁_5 : (q₁ : ℝ) < K0 ^ 5 :=
        lt_of_le_of_lt (by exact_mod_cast Nat.le_self_pow (by omega : e₁ ≠ 0) q₁) hq₁e_5
      have hq₀_6 : (q₀ : ℝ) < K0 ^ 6 := by
        have hsq0 : (q₀ : ℝ) ^ 2 < (K0 ^ 6) ^ 2 := by
          calc (q₀ : ℝ) ^ 2 < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by
                exact_mod_cast (show q₀ ^ 2 < 2 * (q₁ ^ e₁) ^ 2 by rw [← pow_mul, mul_comm e₁ 2]; exact hq₀_sq_lt)
            _ < K0 ^ 2 * (K0 ^ 5) ^ 2 :=
                mul_lt_mul'' (by nlinarith) (pow_lt_pow_left₀ hq₁e_5 (by positivity) (by decide))
                  (by norm_num) (by positivity)
            _ = (K0 ^ 6) ^ 2 := by rw [← mul_pow, ← pow_succ']
        exact lt_of_pow_lt_pow_left₀ 2 (pow_nonneg hK_pos.le 6) hsq0
      exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq 6 5 hq₀_6 hq₁_5 (by decide)

private theorem b3_e1_1_c1_0_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ e₂ d₂ : ℕ} (hq₁_p : q₁.Prime)
    (hgeom3_0 : 1 + 2 * q₀ = 3 ^ (2 * e₂ + 1))
    (hσ1_2 : σ 1 (q₁ ^ 2) = q₀ * 3 ^ d₂) :
    (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 4 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hphi3_1 : q₁ ^ 2 + q₁ + 1 = q₀ * 3 ^ d₂ := by
    rw [sigma_one_prime_pow hq₁_p] at hσ1_2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσ1_2
    linarith
  have hd₂_le1 : d₂ ≤ 1 := by
    by_contra hgt
    exact not_nine_dvd_phi3_t26c q₁
      (by rw [hphi3_1]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
  rcases (by omega : d₂ = 0 ∨ d₂ = 1) with hd0' | hd1'
  · rw [hd0', pow_zero, mul_one] at hphi3_1
    have heq5 : 5 + (2 * q₁ + 1) ^ 2 = 2 * 3 ^ (2 * e₂ + 1) := by nlinarith
    have hrad5 : radical (5 * (2 * q₁ + 1) ^ 2 * (2 * 3 ^ (2 * e₂ + 1))) ≤ 30 * (2 * q₁ + 1) := by
      have hpos : 0 < 30 * (2 * q₁ + 1) := Nat.mul_pos (by decide) (by omega)
      refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_)
      rcases hr.dvd_mul.mp hd with h1 | h2
      · rcases hr.dvd_mul.mp h1 with h5 | hsq
        · exact dvd_mul_of_dvd_left (dvd_trans h5 (by decide : 5 ∣ 30)) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hsq) _
      · rcases hr.dvd_mul.mp h2 with h2' | h3p
        · exact dvd_mul_of_dvd_left (dvd_trans h2' (by decide : 2 ∣ 30)) _
        · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 30)) _
    have hcop5 : Nat.Coprime 5 ((2 * q₁ + 1) ^ 2) := by
      refine Nat.prime_five.coprime_iff_not_dvd.mpr fun h5 ↦ ?_
      have h5_rhs : 5 ∣ 2 * 3 ^ (2 * e₂ + 1) := heq5 ▸ dvd_add dvd_rfl h5
      rcases Nat.prime_five.dvd_mul.mp h5_rhs with h2 | h3p
      · exact absurd h2 (by decide)
      · exact absurd (Nat.prime_five.dvd_of_dvd_pow h3p) (by decide)
    have habc5 := abc_480_t26c K hABC (by decide) (by positivity) heq5 hcop5 hrad5
    set y := 2 * q₁ + 1
    have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hy_4 : (y : ℝ) < K0 ^ 4 := by
      have hxB : (y : ℝ) ^ (1 * 481 + 479) ≤ ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 := by
        rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : y ^ 2 ≤ 2 * 3 ^ (2 * e₂ + 1))) 480
      have hBC : ((2 * 3 ^ (2 * e₂ + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((30 : ℝ) * (y : ℝ) ^ 1) ^ 481 := by
        simpa only [pow_one, Nat.cast_mul, Nat.cast_ofNat] using habc5
      exact abc_480_elim_t26c (eC := 2) hy_r hK10 (by norm_num) (by decide) hxB hBC (by nlinarith) (by decide)
    exact lt_of_le_of_lt (by exact_mod_cast (by omega : q₁ ≤ y)) hy_4
  · rw [hd1', pow_one] at hphi3_1
    have h3dvd_y : 3 ∣ 2 * q₁ + 1 := by
      have hsq : (2 * q₁ + 1) ^ 2 + 3 = 12 * q₀ := by linarith
      exact Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ (2 * q₁ + 1) ^ 2 by omega)
    obtain ⟨y, hy⟩ := h3dvd_y
    have hy_pos : 0 < y := by omega
    have heq1 : 1 + y ^ 2 = 2 * 3 ^ (2 * e₂) := by
      have h1 : (2 * q₁ + 1) ^ 2 + 9 = 2 * 3 ^ (2 * e₂ + 2) := by
        have h3 : 3 ^ (2 * e₂ + 2) = 3 * 3 ^ (2 * e₂ + 1) := by rw [pow_succ']
        linarith
      have h2 : 3 ^ (2 * e₂ + 2) = 9 * 3 ^ (2 * e₂) := by rw [pow_add]; ring
      rw [hy, h2] at h1; nlinarith
    have hrad1 : radical (1 * y ^ 2 * (2 * 3 ^ (2 * e₂))) ≤ 6 * y := by
      have hpos : 0 < 6 * y := Nat.mul_pos (by decide) hy_pos
      refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_)
      rw [one_mul] at hd
      rcases hr.dvd_mul.mp hd with hsq | h23
      · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hsq) _
      · rcases hr.dvd_mul.mp h23 with h2' | h3p
        · exact dvd_mul_of_dvd_left (dvd_trans h2' (by decide : 2 ∣ 6)) _
        · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
    have habc1 := abc_480_t26c K hABC (by decide) (pow_pos hy_pos 2)
      heq1 (Nat.coprime_one_left _) hrad1
    have hy_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
    have hy_3 : (y : ℝ) < K0 ^ 3 := by
      have hxB : (y : ℝ) ^ (1 * 481 + 479) ≤ ((2 * 3 ^ (2 * e₂) : ℕ) : ℝ) ^ 480 := by
        rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : y ^ 2 ≤ 2 * 3 ^ (2 * e₂))) 480
      have hBC : ((2 * 3 ^ (2 * e₂) : ℕ) : ℝ) ^ 480 < K0 ^ 480 * ((6 : ℝ) * (y : ℝ) ^ 1) ^ 481 := by
        simpa only [pow_one, Nat.cast_mul, Nat.cast_ofNat] using habc1
      exact abc_480_elim_t26c hy_r hK10 (by norm_num) (by decide) hxB hBC (by rw [pow_one]; linarith) (by decide)
    calc (q₁ : ℝ) < 3 * (y : ℝ) := by exact_mod_cast (by omega : q₁ < 3 * y)
      _ < K0 * K0 ^ 3 := mul_lt_mul'' (by linarith) hy_3 (by norm_num) hy_r.le
      _ = K0 ^ 4 := by rw [← pow_succ']

private theorem b3_split_n480_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {d q₀ q₁ e₁ e₂ c₁ d₂ : ℕ}
    (hq₀_p : q₀.Prime) (hq₀_odd : Odd q₀) (hq₁_p : q₁.Prime) (hq₁_odd : Odd q₁) (hne13 : q₁ ≠ 3)
    (he₁ : 1 ≤ e₁) (hc₁_le : c₁ ≤ 2 * e₁) (hd₂_le : d₂ ≤ 2 * e₂)
    (hrad_eq : radical d = 3 * q₀ * q₁)
    (hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ * q₁ ^ c₁) :
    (radical d : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁_p.pos
  have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
  rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
  have hgeom1 := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
  rw [hσ1_eq] at hgeom1
  have hrad_of_q1e : ∀ E : ℕ, ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ E → 3 * E + 2 ≤ 107 →
      (radical d : ℝ) < K0 ^ 107 := by
    intro E hq1e hsum
    have hq1_E : (q₁ : ℝ) < K0 ^ E :=
      lt_of_le_of_lt (by exact_mod_cast Nat.le_self_pow (by omega : e₁ ≠ 0) q₁) hq1e
    have hq0_lt : (q₀ : ℝ) < K0 ^ (2 * E + 1) := by
      have h0 : q₀ < 2 * (q₁ ^ e₁) ^ 2 := by
        have hle : q₀ ≤ q₀ * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 3) d₂)
        have hlt := lt_of_le_of_lt (hσ1_eq ▸ hle) (sigma_prime_pow_lt_two_pow_e1o3 hq₁_p)
        rwa [← pow_mul, mul_comm e₁ 2]
      calc (q₀ : ℝ) < 2 * ((q₁ ^ e₁ : ℕ) : ℝ) ^ 2 := by exact_mod_cast h0
        _ < K0 * (K0 ^ E) ^ 2 :=
            mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hq1e (by positivity) (by decide))
              (by norm_num) (by positivity)
        _ = K0 ^ (2 * E + 1) := by rw [← pow_mul, mul_comm E 2, ← pow_succ']
    exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq (2 * E + 1) E hq0_lt hq1_E (by omega)
  obtain ⟨h1, hh1⟩ : ∃ h1 : ℕ, q₁ - 1 = 2 * h1 := by
    obtain ⟨k, hk⟩ := hq₁_odd; exact ⟨k, by omega⟩
  have hh1_pos : 0 < h1 := by have := hq₁_p.two_le; omega
  set A' := h1 * 3 ^ (2 * e₂ + 1 + d₂)
  set B' := q₁ ^ (2 * e₁ + 1 + c₁)
  set U₁ := q₁ ^ c₁
  set U₂ := h1 * 3 ^ d₂
  have hAB_eq : A' + U₁ = B' + U₂ := by
    have h2eq : 2 * (A' + U₁) = 2 * (B' + U₂) := by
      have hm1 : (q₁ - 1) * 3 ^ d₂ * (1 + 2 * (q₀ * q₁ ^ c₁)) = (q₁ - 1) * 3 ^ d₂ * 3 ^ (2 * e₂ + 1) :=
        congrArg ((q₁ - 1) * 3 ^ d₂ * ·) hgeom3
      have hm2 : 2 * q₁ ^ c₁ * (1 + (q₁ - 1) * (q₀ * 3 ^ d₂)) = 2 * q₁ ^ c₁ * q₁ ^ (2 * e₁ + 1) :=
        congrArg (2 * q₁ ^ c₁ * ·) hgeom1
      dsimp only [A', B', U₁, U₂]
      rw [pow_add 3 (2 * e₂ + 1) d₂, pow_add q₁ (2 * e₁ + 1) c₁]
      rw [hh1] at hm1 hm2
      linarith
    omega
  have hcop_AB : Nat.Coprime A' B' := by
    have hcop_h1 : Nat.Coprime h1 q₁ := by
      have h1' : Nat.Coprime (q₁ - 1) q₁ :=
        (Nat.coprime_self_sub_left (by have := hq₁_p.two_le; omega)).mpr (Nat.coprime_one_left q₁)
      rw [hh1] at h1'; exact (Nat.coprime_mul_iff_left.mp h1').2
    have hcop_3 : Nat.Coprime 3 q₁ := (Nat.coprime_primes Nat.prime_three hq₁_p).mpr hne13.symm
    exact (hcop_h1.mul_left (hcop_3.pow_left _)).pow_right _
  have hU_ne : U₁ ≠ U₂ := by
    intro heq
    rcases (by omega : c₁ = 0 ∨ 1 ≤ c₁) with hc0' | hc1'
    · dsimp only [U₁, U₂] at heq; rw [hc0', pow_zero] at heq
      have hh1_1 : h1 = 1 := by have : 1 ≤ 3 ^ d₂ := pow_pos (by decide : 0 < 3) d₂; nlinarith
      omega
    · have hq1_dvd : q₁ ∣ h1 * 3 ^ d₂ :=
        show q₁ ∣ U₂ from heq ▸ (show q₁ ∣ U₁ from dvd_pow_self q₁ (by omega))
      rcases hq₁_p.dvd_mul.mp hq1_dvd with hd1 | hd3
      · exact absurd (Nat.le_of_dvd hh1_pos hd1) (by omega)
      · exact hne13 ((Nat.prime_three.eq_one_or_self_of_dvd q₁ (hq₁_p.dvd_of_dvd_pow hd3)).resolve_left hq₁_p.ne_one)
  have hrad_AB_dvd : ∀ W : ℕ, 0 < W → radical (A' * B' * W) ∣ 3 * h1 * q₁ * W := by
    intro W hW
    have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW
    refine radical_dvd_of_prime_dvd_e1o3 hpos fun r hr hd ↦ ?_
    rcases hr.dvd_mul.mp hd with hAB | hW'
    · rcases hr.dvd_mul.mp hAB with hA | hB
      · rcases hr.dvd_mul.mp hA with hh | h3p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) q₁) W
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h3p) h1) q₁) W
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hB) _) W
    · exact dvd_mul_of_dvd_right hW' _
  rcases lt_or_gt_of_ne hU_ne with hU1_lt | hU2_lt
  · set W := U₂ - U₁
    have hW_pos : 0 < W := by dsimp only [W]; omega
    have hBWA : B' + W = A' := Nat.add_right_cancel (by
      calc B' + W + U₁ = B' + (U₂ - U₁ + U₁) := by dsimp only [W]; ring
        _ = B' + U₂ := by rw [Nat.sub_add_cancel hU1_lt.le]
        _ = A' + U₁ := hAB_eq.symm)
    have hcop_BW : Nat.Coprime B' W := Nat.coprime_self_add_right.mp (hBWA ▸ hcop_AB.symm)
    have hW_lt : W < h1 * 3 ^ d₂ := by dsimp only [W, U₁, U₂]; have : 0 < q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; omega
    have hrad_W : radical (B' * W * A') ≤ 3 * q₁ ^ 3 * 3 ^ d₂ := by
      rw [show B' * W * A' = A' * B' * W by ring]
      have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW_pos
      calc radical (A' * B' * W) ≤ 3 * h1 * q₁ * W := Nat.le_of_dvd hpos (hrad_AB_dvd W hW_pos)
        _ ≤ 3 * q₁ * q₁ * (q₁ * 3 ^ d₂) := by
            have hh1_le : h1 ≤ q₁ := by omega
            exact Nat.mul_le_mul (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 hh1_le))
              (le_trans hW_lt.le (Nat.mul_le_mul_right _ hh1_le))
        _ = 3 * q₁ ^ 3 * 3 ^ d₂ := by ring
    have habc_A := abc_480_t26c K hABC
      (pow_pos hq₁_p.pos _) hW_pos hBWA hcop_BW hrad_W
    have habc_B : (B' : ℝ) ^ 480 < K0 ^ 480 * ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 481 :=
      lt_of_le_of_lt
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hBWA ▸ Nat.le_add_right B' W)) 480)
        habc_A
    have h3d2_sq : (3 ^ d₂) ^ 2 < 2 * q₁ ^ (2 * e₁ + c₁) := by
      have h1' : q₀ * 3 ^ d₂ < 2 * q₁ ^ (2 * e₁) := hσ1_eq ▸ sigma_prime_pow_lt_two_pow_e1o3 hq₁_p
      have h2' : 3 ^ d₂ < q₀ * q₁ ^ c₁ := by
        have h3p : 3 ^ d₂ ≤ 3 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) hd₂_le
        have h3lt : 3 * 3 ^ (2 * e₂) = 1 + 2 * (q₀ * q₁ ^ c₁) := by
          dsimp only [U₁] at hgeom3; rw [mul_comm 3 _, ← pow_succ, hgeom3]
        have hq0_ge3 : 3 ≤ q₀ := by
          have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
        have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁
        nlinarith
      have hmul : q₀ * (3 ^ d₂) ^ 2 < q₀ * (2 * q₁ ^ (2 * e₁ + c₁)) := by
        calc q₀ * (3 ^ d₂) ^ 2 = (q₀ * 3 ^ d₂) * 3 ^ d₂ := by ring
          _ < (2 * q₁ ^ (2 * e₁)) * (q₀ * q₁ ^ c₁) := Nat.mul_lt_mul'' h1' h2'
          _ = q₀ * (2 * q₁ ^ (2 * e₁ + c₁)) := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq_bound : 1926 ≤ 958 * e₁ + 479 * c₁ →
        (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) < K0 ^ 1922 := by
      intro hge
      have hsq := pow_lt_pow_left₀ habc_B (by positivity) (by decide : 2 ≠ 0)
      have hR2 : ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 2 < 18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6) := by
        push_cast
        have h3r : ((3 : ℝ) ^ d₂) ^ 2 < 2 * (q₁ : ℝ) ^ (2 * e₁ + c₁) := by exact_mod_cast h3d2_sq
        calc ((3 : ℝ) * (q₁ : ℝ) ^ 3 * (3 : ℝ) ^ d₂) ^ 2 = 9 * (q₁ : ℝ) ^ 6 * ((3 : ℝ) ^ d₂) ^ 2 := by ring
          _ < 9 * (q₁ : ℝ) ^ 6 * (2 * (q₁ : ℝ) ^ (2 * e₁ + c₁)) :=
              mul_lt_mul_of_pos_left h3r (mul_pos (by norm_num) (pow_pos hq₁_r 6))
          _ = 18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6) := by rw [pow_add]; ring
      have h18K : (18 : ℝ) ^ 481 < K0 ^ 962 := by
        calc (18 : ℝ) ^ 481 < (K0 ^ 2) ^ 481 := pow_lt_pow_left₀ (by nlinarith) (by norm_num) (by decide)
          _ = K0 ^ 962 := pow_mul_eq_t26c (by decide : 2 * 481 = 962)
      have hL : ((B' : ℝ) ^ 480) ^ 2 =
          (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) := by
        dsimp only [B']; push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]
        exact congrArg ((q₁ : ℝ) ^ ·) (by omega)
      have hR : (K0 ^ 480 * ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 481) ^ 2 <
          (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
        rw [mul_pow, pow_mul_eq_t26c (by decide : 480 * 2 = 960), ← pow_mul, mul_comm 481 2, pow_mul]
        calc K0 ^ 960 * (((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 2) ^ 481
            < K0 ^ 960 * (18 * (q₁ : ℝ) ^ (2 * e₁ + c₁ + 6)) ^ 481 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 960)
          _ = K0 ^ 960 * ((18 : ℝ) ^ 481 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886)) := by
              rw [mul_pow, ← pow_mul, show (2 * e₁ + c₁ + 6) * 481 = 962 * e₁ + 481 * c₁ + 2886 by ring]
          _ < K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h18K (pow_pos hq₁_r _)) (pow_pos hK_pos 960)
          _ = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
              calc K0 ^ 960 * (K0 ^ 962 * (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886))
                  = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * (K0 ^ 960 * K0 ^ 962) := by ring
                _ = (q₁ : ℝ) ^ (962 * e₁ + 481 * c₁ + 2886) * K0 ^ 1922 := by
                    rw [pow_add_eq_t26c (by decide : 960 + 962 = 1922)]
      exact lt_of_mul_lt_mul_left (lt_trans (lt_of_eq_of_lt hL.symm hsq) hR) (pow_pos hq₁_r _).le
    rcases (by omega : 3 ≤ e₁ ∨ (e₁ = 2 ∧ 1 ≤ c₁) ∨ (e₁ = 2 ∧ c₁ = 0) ∨
        (e₁ = 1 ∧ 1 ≤ c₁) ∨ (e₁ = 1 ∧ c₁ = 0)) with
        he₁_3 | ⟨he₁_2, hc₁_1⟩ | ⟨he₁_2, hc₁_0⟩ | ⟨he₁_1, hc₁_1⟩ | ⟨he₁_1, hc₁_0⟩
    · have hb := hsq_bound (by omega)
      have h316 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 316 < K0 ^ 1922 := by
        calc ((q₁ ^ e₁ : ℕ) : ℝ) ^ 316 = (q₁ : ℝ) ^ (316 * e₁) := by push_cast; rw [← pow_mul, mul_comm]
          _ ≤ (q₁ : ℝ) ^ (958 * e₁ + 479 * c₁ - 1926) := pow_le_pow_right₀ hq₁_ge1 (by omega)
          _ < K0 ^ 1922 := hb
      exact hrad_of_q1e 7 (lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 316) h316 (by decide : 1922 ≤ 7 * 316)) (by decide)
    · have hb := hsq_bound (by omega)
      have h469 : (q₁ : ℝ) ^ 469 < K0 ^ 1922 :=
        lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hb
      have hq₁_5 : (q₁ : ℝ) < K0 ^ 5 :=
        lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 469) h469 (by decide : 1922 ≤ 5 * 469)
      have hq₁e_10 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 10 := by
        rw [he₁_2]; push_cast
        calc (q₁ : ℝ) ^ 2 < (K0 ^ 5) ^ 2 := pow_lt_pow_left₀ hq₁_5 hq₁_r.le (by decide)
          _ = K0 ^ 10 := pow_mul_eq_t26c (by decide)
      exact hrad_of_q1e 10 hq₁e_10 (by decide)
    · have hd₂_0 : d₂ = 0 := by
        by_contra hne0
        have h3dvd : 3 ∣ σ 1 (q₁ ^ 4) := by
          rw [show 4 = 2 * e₁ by omega, hσ1_eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
        rw [sigma_one_prime_pow hq₁_p] at h3dvd
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h3dvd
        exact not_three_dvd_phi5_t26c q₁
          (by rw [show q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 = 1 + q₁ + q₁ ^ 2 + q₁ ^ 3 + q₁ ^ 4 by ring]; exact h3dvd)
      rw [hd₂_0, pow_zero, mul_one] at habc_B
      have hq₁_2 : (q₁ : ℝ) < K0 ^ 2 := by
        have hxB : (q₁ : ℝ) ^ (3 * 481 + 957) ≤ (B' : ℝ) ^ 480 := by
          dsimp only [B']; rw [he₁_2, hc₁_0]; push_cast; rw [← pow_mul]
        have hBC : (B' : ℝ) ^ 480 < K0 ^ 480 * ((3 : ℝ) * (q₁ : ℝ) ^ 3) ^ 481 := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using habc_B
        exact abc_480_elim_t26c hq₁_r hK10 (by norm_num) (by decide) hxB hBC (by rw [pow_one]; linarith) (by decide)
      have hq₁e_4 : ((q₁ ^ e₁ : ℕ) : ℝ) < K0 ^ 4 := by
        rw [he₁_2]; push_cast
        calc (q₁ : ℝ) ^ 2 < (K0 ^ 2) ^ 2 := pow_lt_pow_left₀ hq₁_2 hq₁_r.le (by decide)
          _ = K0 ^ 4 := pow_mul_eq_t26c (by decide)
      exact hrad_of_q1e 4 hq₁e_4 (by decide)
    · have hd₂_le1 : d₂ ≤ 1 := by
        by_contra hgt
        have h9dvd : 9 ∣ σ 1 (q₁ ^ 2) := by
          rw [show 2 = 2 * e₁ by omega, hσ1_eq]
          exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _
        rw [sigma_one_prime_pow hq₁_p] at h9dvd
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h9dvd
        exact not_nine_dvd_phi3_t26c q₁
          (by rw [show q₁ ^ 2 + q₁ + 1 = 1 + q₁ + q₁ ^ 2 by ring]; exact h9dvd)
      have h3d2_le3 : 3 ^ d₂ ≤ 3 := by interval_cases d₂ <;> decide
      have hq₁_3 : (q₁ : ℝ) < K0 ^ 3 := by
        have hxB : (q₁ : ℝ) ^ (3 * 481 + 477) ≤ (B' : ℝ) ^ 480 := by
          dsimp only [B']
          calc (q₁ : ℝ) ^ (3 * 481 + 477) = ((q₁ ^ 4 : ℕ) : ℝ) ^ 480 := by
                push_cast; rw [← pow_mul]
            _ ≤ (B' : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos (by omega : 4 ≤ 2 * e₁ + 1 + c₁)) 480
        have hBC : (B' : ℝ) ^ 480 < K0 ^ 480 * ((9 : ℝ) * (q₁ : ℝ) ^ 3) ^ 481 := by
          have h39 : 3 * q₁ ^ 3 * 3 ^ d₂ ≤ 9 * q₁ ^ 3 :=
            calc 3 * q₁ ^ 3 * 3 ^ d₂ ≤ 3 * q₁ ^ 3 * 3 := Nat.mul_le_mul_left _ h3d2_le3
              _ = 9 * q₁ ^ 3 := by ring
          calc (B' : ℝ) ^ 480 < K0 ^ 480 * ((3 * q₁ ^ 3 * 3 ^ d₂ : ℕ) : ℝ) ^ 481 := habc_B
            _ ≤ K0 ^ 480 * ((9 : ℝ) * (q₁ : ℝ) ^ 3) ^ 481 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h39) 481) (pow_nonneg hK_pos.le 480)
        exact abc_480_elim_t26c hq₁_r hK10 (by norm_num) (by decide) hxB hBC (by rw [pow_one]; linarith) (by decide)
      exact hrad_of_q1e 3 (by rw [he₁_1, pow_one]; exact hq₁_3) (by decide)
    · dsimp only [U₁] at hgeom3
      rw [hc₁_0, pow_zero, mul_one] at hgeom3
      rw [he₁_1, mul_one] at hσ1_eq
      exact hrad_of_q1e 4 (by rw [he₁_1, pow_one]; exact b3_e1_1_c1_0_t26c K hABC hq₁_p hgeom3 hσ1_eq) (by decide)
  · set W := U₁ - U₂
    have hW_pos : 0 < W := by dsimp only [W]; omega
    have hAWB : A' + W = B' := Nat.add_right_cancel (by
      calc A' + W + U₂ = A' + (U₁ - U₂ + U₂) := by dsimp only [W]; ring
        _ = A' + U₁ := by rw [Nat.sub_add_cancel hU2_lt.le]
        _ = B' + U₂ := hAB_eq)
    have hcop_AW : Nat.Coprime A' W := Nat.coprime_self_add_right.mp (hAWB ▸ hcop_AB)
    have hW_lt : W < q₁ ^ c₁ := by dsimp only [W, U₁, U₂]; have : 0 < h1 * 3 ^ d₂ := Nat.mul_pos hh1_pos (pow_pos (by decide : 0 < 3) d₂); omega
    have hrad_W : radical (A' * W * B') ≤ 3 * q₁ ^ (c₁ + 2) := by
      rw [show A' * W * B' = A' * B' * W by ring]
      have hpos : 0 < 3 * h1 * q₁ * W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh1_pos) hq₁_p.pos) hW_pos
      calc radical (A' * B' * W) ≤ 3 * h1 * q₁ * W := Nat.le_of_dvd hpos (hrad_AB_dvd W hW_pos)
        _ ≤ 3 * q₁ * q₁ * q₁ ^ c₁ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 3 (by omega : h1 ≤ q₁))) hW_lt.le
        _ = 3 * q₁ ^ (c₁ + 2) := by rw [pow_add]; ring
    have habc_B := abc_480_t26c K hABC (Nat.mul_pos hh1_pos (pow_pos (by decide) _)) hW_pos hAWB hcop_AW hrad_W
    have h476 : ((q₁ ^ e₁ : ℕ) : ℝ) ^ 476 < K0 ^ 961 := by
      have hxB : (q₁ : ℝ) ^ ((c₁ + 2) * 481 + 476 * e₁) ≤ (B' : ℝ) ^ 480 := by
        dsimp only [B']
        calc (q₁ : ℝ) ^ ((c₁ + 2) * 481 + 476 * e₁) ≤ (q₁ : ℝ) ^ ((2 * e₁ + 1 + c₁) * 480) :=
              pow_le_pow_right₀ hq₁_ge1 (by omega)
          _ = (B' : ℝ) ^ 480 := by dsimp only [B']; push_cast; rw [← pow_mul]
      have hBC : (B' : ℝ) ^ 480 < K0 ^ 480 * ((3 : ℝ) * (q₁ : ℝ) ^ (c₁ + 2)) ^ 481 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using habc_B
      have hpow := abc_480_elim_pow_t26c hq₁_r hK10 (by norm_num) hxB hBC (by rw [pow_one]; linarith)
      simpa only [Nat.cast_pow, ← pow_mul, mul_comm e₁ 476] using hpow
    exact hrad_of_q1e 3 (lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 476) h476 (by decide : 961 ≤ 3 * 476)) (by decide)

private theorem b4_er_eq1_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ e₂ c₁ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (hr_p : r.Prime)
    (hc₁_le : c₁ ≤ 2 * e₁) (hf₁_le : f₁ ≤ 2 * e₁)
    (hq₁_1 : (q₁ : ℝ) < K (1 / (480 : ℝ)))
    (hq₁_2e₁_5 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 5)
    (hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ * q₁ ^ c₁)
    (hσr_1 : σ 1 (r ^ 2) = q₀ * q₁ ^ f₁ * 3 ^ f₂) :
    (r : ℝ) < K (1 / (480 : ℝ)) ^ 16 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
  rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
  have hphi3_r : r ^ 2 + r + 1 = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
    rw [sigma_one_prime_pow hr_p] at hσr_1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσr_1
    linarith
  have hf₂_le1 : f₂ ≤ 1 := by
    by_contra hgt
    exact not_nine_dvd_phi3_t26c r
      (by rw [hphi3_r]; exact dvd_mul_of_dvd_right (dvd_trans (by decide : 9 ∣ 3 ^ 2) (Nat.pow_dvd_pow 3 (by omega))) _)
  have h3f₂_le3 : 3 ^ f₂ ≤ 3 := by interval_cases f₂ <;> decide
  set m := min c₁ f₁
  set c₁' := c₁ - m
  set f₁' := f₁ - m
  have hc₁'_le : c₁' ≤ 2 * e₁ := by omega
  have hf₁'_le : f₁' ≤ 2 * e₁ := by omega
  have hc₁_eq_m : c₁ = m + c₁' := by omega
  have hf₁_eq_m : f₁ = m + f₁' := by omega
  have hq₁_pow_lt5 : ∀ t : ℕ, t ≤ 2 * e₁ → ((q₁ ^ t : ℕ) : ℝ) < K0 ^ 5 := fun t ht ↦
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos ht) hq₁_2e₁_5
  set X := q₁ ^ c₁' * (2 * r + 1) ^ 2
  set Y := 3 * q₁ ^ c₁' + 2 * q₁ ^ f₁' * 3 ^ f₂
  set Z := 2 * q₁ ^ f₁' * 3 ^ (2 * e₂ + 1 + f₂)
  have hXYZ : X + Y = Z := by
    have hq1m_pos : 0 < q₁ ^ m := pow_pos hq₁_p.pos m
    have hmul_eq : q₁ ^ m * (X + Y) = q₁ ^ m * Z := by
      have h1 : (2 * r + 1) ^ 2 + 3 = 4 * (q₀ * q₁ ^ f₁ * 3 ^ f₂) := by linarith
      have hpc : q₁ ^ m * q₁ ^ c₁' = q₁ ^ c₁ := by rw [← pow_add, ← hc₁_eq_m]
      have hpf' : q₁ ^ m * q₁ ^ f₁' = q₁ ^ f₁ := by rw [← pow_add, ← hf₁_eq_m]
      have h3 : q₁ ^ c₁' * (q₁ ^ m * ((2 * r + 1) ^ 2 + 3)) =
          2 * q₁ ^ f₁' * 3 ^ f₂ * (q₁ ^ m * (2 * (q₀ * q₁ ^ c₁))) := by
        rw [h1]
        calc q₁ ^ c₁' * (q₁ ^ m * (4 * (q₀ * q₁ ^ f₁ * 3 ^ f₂)))
            = 4 * q₀ * (q₁ ^ m * q₁ ^ c₁') * q₁ ^ f₁ * 3 ^ f₂ := by ring
          _ = 4 * q₀ * q₁ ^ c₁ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by rw [hpc, hpf']
          _ = 2 * q₁ ^ f₁' * 3 ^ f₂ * (q₁ ^ m * (2 * (q₀ * q₁ ^ c₁))) := by ring
      have h4 : 1 + 2 * (q₀ * q₁ ^ c₁) = 3 ^ (2 * e₂ + 1) := hgeom3
      calc q₁ ^ m * (X + Y)
          = q₁ ^ c₁' * (q₁ ^ m * ((2 * r + 1) ^ 2 + 3)) + 2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by
              dsimp only [X, Y]; ring
        _ = 2 * q₁ ^ f₁' * 3 ^ f₂ * (q₁ ^ m * (2 * (q₀ * q₁ ^ c₁))) +
              2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by rw [h3]
        _ = 2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ * (1 + 2 * (q₀ * q₁ ^ c₁)) := by ring
        _ = q₁ ^ m * Z := by rw [h4]; dsimp only [Z]; rw [pow_add 3 (2 * e₂ + 1) f₂]; ring
    exact Nat.eq_of_mul_eq_mul_left hq1m_pos hmul_eq
  have hY_pos : 0 < Y := by
    dsimp only [Y]
    exact Nat.add_pos_left (Nat.mul_pos (by decide) (pow_pos hq₁_p.pos _)) _
  have hX_pos : 0 < X := Nat.mul_pos (pow_pos hq₁_p.pos _) (by positivity)
  have hY_lt6 : (Y : ℝ) < K0 ^ 6 := by
    dsimp only [Y]; push_cast
    have hc' := hq₁_pow_lt5 c₁' hc₁'_le
    have hf' := hq₁_pow_lt5 f₁' hf₁'_le
    calc 3 * (q₁ : ℝ) ^ c₁' + 2 * (q₁ : ℝ) ^ f₁' * (3 : ℝ) ^ f₂
        ≤ 3 * (q₁ : ℝ) ^ c₁' + 6 * (q₁ : ℝ) ^ f₁' := by
          have : 2 * (q₁ : ℝ) ^ f₁' * (3 : ℝ) ^ f₂ ≤ 2 * (q₁ : ℝ) ^ f₁' * 3 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast h3f₂_le3) (by positivity)
          linarith
      _ < 3 * K0 ^ 5 + 6 * K0 ^ 5 := by
          have h1 : (q₁ : ℝ) ^ c₁' < K0 ^ 5 := by exact_mod_cast hc'
          have h2 : (q₁ : ℝ) ^ f₁' < K0 ^ 5 := by exact_mod_cast hf'
          linarith
      _ = 9 * K0 ^ 5 := by ring
      _ < K0 * K0 ^ 5 := mul_lt_mul_of_pos_right (by linarith) (pow_pos hK_pos 5)
      _ = K0 ^ 6 := by rw [← pow_succ']
  have hrad_XYZ : radical (X * Y * Z) ≤ 6 * q₁ * (2 * r + 1) * Y := by
    have hpos : 0 < 6 * q₁ * (2 * r + 1) * Y :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq₁_p.pos) (by omega)) hY_pos
    refine Nat.le_of_dvd hpos (radical_dvd_of_prime_dvd_e1o3 hpos fun p hp hd ↦ ?_)
    rcases hp.dvd_mul.mp hd with hXY | hZ
    · rcases hp.dvd_mul.mp hXY with hX | hY'
      · rcases hp.dvd_mul.mp hX with hq1p | hsq
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) 6) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hsq) _) _
      · exact dvd_mul_of_dvd_right hY' _
    · rcases hp.dvd_mul.mp hZ with h2q | h3p
      · rcases hp.dvd_mul.mp h2q with h2 | hq1p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) 6) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (hp.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _) _) _
  have habc := abc_480_gcd_t26c K hABC hX_pos hY_pos hXYZ hrad_XYZ
  have hgcd_le_Y : Nat.gcd X Y ≤ Y := Nat.le_of_dvd hY_pos (Nat.gcd_dvd_right X Y)
  set y := 2 * r + 1
  have hy_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have h6q1Y : ((6 * q₁ * Y : ℕ) : ℝ) < K0 ^ 8 := by
    push_cast
    calc (6 : ℝ) * (q₁ : ℝ) * (Y : ℝ) < K0 * K0 * K0 ^ 6 :=
          mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hY_lt6
            (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg Y)
      _ = K0 ^ 8 := by ring
  have hy_16 : (y : ℝ) < K0 ^ 16 := by
    have hxB : (y : ℝ) ^ (1 * 481 + 479) ≤ (Z : ℝ) ^ 480 := by
      have hle : y ^ 2 ≤ Z := by
        have h1' : y ^ 2 ≤ X := Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)
        dsimp only [Z]; omega
      rw [show (1 * 481 + 479 : ℕ) = 2 * 480 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) 480
    have hBC : (Z : ℝ) ^ 480 < K0 ^ 3360 * (((6 * q₁ * Y : ℕ) : ℝ) * (y : ℝ) ^ 1) ^ 481 := by
      have hg : (Nat.gcd X Y : ℝ) ^ 480 < (K0 ^ 6) ^ 480 :=
        pow_lt_pow_left₀ (lt_of_le_of_lt (by exact_mod_cast hgcd_le_Y) hY_lt6) (Nat.cast_nonneg _) (by decide)
      have hY_K : (Nat.gcd X Y : ℝ) ^ 480 * K0 ^ 480 < K0 ^ 3360 := by
        calc (Nat.gcd X Y : ℝ) ^ 480 * K0 ^ 480 < (K0 ^ 6) ^ 480 * K0 ^ 480 :=
              mul_lt_mul_of_pos_right hg (pow_pos hK_pos 480)
          _ = K0 ^ 3360 := by rw [pow_mul_eq_t26c (by decide : 6 * 480 = 2880), pow_add_eq_t26c (by decide : 2880 + 480 = 3360)]
      have hrew : ((6 * q₁ * y * Y : ℕ) : ℝ) = ((6 * q₁ * Y : ℕ) : ℝ) * (y : ℝ) ^ 1 := by push_cast; ring
      rw [hrew] at habc
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hY_K.le (by positivity))
    exact abc_480_elim_t26c hy_r hK10 (by positivity) (by decide) hxB hBC h6q1Y.le (by decide)
  exact lt_of_le_of_lt (by exact_mod_cast (by omega : r ≤ y)) hy_16

private theorem b4_er_ge2_abc_bound_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ e₂ c₁ f₁ f₂ er : ℕ}
    (hq₁_p : q₁.Prime) (hr_p : r.Prime) (hr_odd : Odd r) (hne1r : q₁ ≠ r) (hne3r : 3 ≠ r)
    (hc₁_le : c₁ ≤ 2 * e₁) (hf₁_le : f₁ ≤ 2 * e₁)
    (hq₁_1 : (q₁ : ℝ) < K (1 / (480 : ℝ)))
    (hq₁_2e₁_5 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 5)
    (hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ * q₁ ^ c₁)
    (hσr_eq : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂) :
    ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 <
      K (1 / (480 : ℝ)) ^ 2880 * (K (1 / (480 : ℝ)) ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK_pos : 0 < K0 := by linarith
  have hq₁_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.pos
  have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
  rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
  have hgeomr := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
  rw [hσr_eq] at hgeomr
  obtain ⟨hr2, hhr2⟩ : ∃ hr2 : ℕ, r - 1 = 2 * hr2 := by
    obtain ⟨k, hk⟩ := hr_odd; exact ⟨k, by omega⟩
  have hhr2_pos : 0 < hr2 := by have := hr_p.two_le; omega
  set m := min c₁ f₁
  set c₁' := c₁ - m
  set f₁' := f₁ - m
  have hc₁'_le : c₁' ≤ 2 * e₁ := by omega
  have hf₁'_le : f₁' ≤ 2 * e₁ := by omega
  have hc₁_eq_m : c₁ = m + c₁' := by omega
  have hf₁_eq_m : f₁ = m + f₁' := by omega
  have hq₁_pow_lt5 : ∀ t : ℕ, t ≤ 2 * e₁ → ((q₁ ^ t : ℕ) : ℝ) < K0 ^ 5 := fun t ht ↦
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos ht) hq₁_2e₁_5
  set A := hr2 * q₁ ^ f₁' * 3 ^ (2 * e₂ + 1 + f₂)
  set B := q₁ ^ c₁' * r ^ (2 * er + 1)
  set U₁ := q₁ ^ c₁'
  set U₂ := hr2 * q₁ ^ f₁' * 3 ^ f₂
  have hAB_eq : A + U₁ = B + U₂ := by
    have hpos_m : 0 < 2 * q₁ ^ m := Nat.mul_pos (by decide) (pow_pos hq₁_p.pos m)
    have h2m : 2 * q₁ ^ m * (A + U₁) = 2 * q₁ ^ m * (B + U₂) := by
      have hpc : q₁ ^ m * q₁ ^ c₁' = q₁ ^ c₁ := by rw [← pow_add, ← hc₁_eq_m]
      have hpf' : q₁ ^ m * q₁ ^ f₁' = q₁ ^ f₁ := by rw [← pow_add, ← hf₁_eq_m]
      calc 2 * q₁ ^ m * (A + U₁)
          = (q₁ ^ m * q₁ ^ f₁') * (2 * hr2 * 3 ^ f₂ * 3 ^ (2 * e₂ + 1)) +
              2 * (q₁ ^ m * q₁ ^ c₁') := by dsimp only [A, U₁]; rw [pow_add 3 (2 * e₂ + 1) f₂]; ring
        _ = (q₁ ^ m * q₁ ^ f₁') * (2 * hr2 * 3 ^ f₂ * (1 + 2 * (q₀ * q₁ ^ c₁))) +
              2 * (q₁ ^ m * q₁ ^ c₁') := by rw [hgeom3]
        _ = 2 * (q₁ ^ m * q₁ ^ c₁') * (1 + 2 * hr2 * (q₀ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂)) +
              2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by rw [hpc, hpf']; ring
        _ = 2 * (q₁ ^ m * q₁ ^ c₁') * r ^ (2 * er + 1) +
              2 * hr2 * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂ := by
            have h2' : 1 + 2 * hr2 * (q₀ * (q₁ ^ m * q₁ ^ f₁') * 3 ^ f₂) = r ^ (2 * er + 1) := by
              rw [hpf', ← hhr2]; exact hgeomr
            rw [h2']
        _ = 2 * q₁ ^ m * (B + U₂) := by dsimp only [B, U₂]; ring
    exact Nat.eq_of_mul_eq_mul_left hpos_m h2m
  have hU_ne : U₁ ≠ U₂ := by
    intro heq
    have hAB : A = B := by dsimp only [U₁, U₂] at heq; omega
    have hmul : U₂ * 3 ^ (2 * e₂ + 1) = U₁ * r ^ (2 * er + 1) := by
      dsimp only [A, B, U₁, U₂] at hAB ⊢; rw [pow_add] at hAB; linarith
    rw [heq] at hmul
    have hpow_eq : 3 ^ (2 * e₂ + 1) = r ^ (2 * er + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _)) hmul
    have h3r : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (hpow_eq ▸ dvd_pow_self 3 (by omega))
    exact hne3r ((hr_p.eq_one_or_self_of_dvd 3 h3r).resolve_left (by decide))
  have hgcd_le : Nat.gcd A B ≤ q₁ ^ c₁' := by
    have hcop_r : Nat.Coprime A (r ^ (2 * er + 1)) := by
      have hc1 : Nat.Coprime hr2 r := by
        have h1' : Nat.Coprime (r - 1) r :=
          (Nat.coprime_self_sub_left (by have := hr_p.two_le; omega)).mpr (Nat.coprime_one_left r)
        rw [hhr2] at h1'; exact (Nat.coprime_mul_iff_left.mp h1').2
      have hc2 : Nat.Coprime q₁ r := (Nat.coprime_primes hq₁_p hr_p).mpr hne1r
      have hc3 : Nat.Coprime 3 r := (Nat.coprime_primes Nat.prime_three hr_p).mpr hne3r
      exact ((hc1.mul_left (hc2.pow_left _)).mul_left (hc3.pow_left _)).pow_right _
    have hgd : Nat.gcd A B ∣ q₁ ^ c₁' :=
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left A B) hcop_r).dvd_of_dvd_mul_right (Nat.gcd_dvd_right A B)
    exact Nat.le_of_dvd (pow_pos hq₁_p.pos _) hgd
  have hmax_U : ((max U₁ U₂ : ℕ) : ℝ) < (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := by
    rw [Nat.cast_max]
    have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ f₂ := one_le_pow₀ (by norm_num)
    refine max_lt ?_ ?_
    · calc ((U₁ : ℕ) : ℝ) < K0 ^ 5 := hq₁_pow_lt5 c₁' hc₁'_le
        _ ≤ (r : ℝ) * K0 ^ 5 := le_mul_of_one_le_left (by positivity) hr_ge1
        _ ≤ (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := le_mul_of_one_le_right (by positivity) h3ge1
    · dsimp only [U₂]; push_cast
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul'' (by exact_mod_cast (by omega : hr2 < r)) (by exact_mod_cast hq₁_pow_lt5 f₁' hf₁'_le)
          (Nat.cast_nonneg _) (by positivity))
        (pow_pos (by norm_num) f₂)
  have hW_bound : ∀ W : ℕ, 0 < W → radical (A * B * W) ≤ 3 * r ^ 2 * q₁ * W := by
    intro W hW
    have hpos : 0 < 3 * hr2 * r * q₁ * W :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hhr2_pos) hr_p.pos) hq₁_p.pos) hW
    have hd : radical (A * B * W) ∣ 3 * hr2 * r * q₁ * W := by
      refine radical_dvd_of_prime_dvd_e1o3 hpos fun p hp h ↦ ?_
      rcases hp.dvd_mul.mp h with hAB | hW'
      · rcases hp.dvd_mul.mp hAB with hA | hB
        · rcases hp.dvd_mul.mp hA with hhq | h3p
          · rcases hp.dvd_mul.mp hhq with hh | hq1p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh 3) r) q₁) W
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h3p) _) _) _) _
        · rcases hp.dvd_mul.mp hB with hq1p | hrp
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq1p) _) W
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) q₁) W
      · exact dvd_mul_of_dvd_right hW' _
    calc radical (A * B * W) ≤ 3 * hr2 * r * q₁ * W := Nat.le_of_dvd hpos hd
      _ ≤ 3 * r * r * q₁ * W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 (by omega : hr2 ≤ r))))
      _ = 3 * r ^ 2 * q₁ * W := by ring
  have hstep : ∀ {X₁ X₂ W : ℕ}, 0 < X₁ → 0 < W → X₁ + W = X₂ → W ≤ max U₁ U₂ →
      Nat.gcd X₁ W ≤ q₁ ^ c₁' → r ^ (2 * er + 1) ≤ X₂ →
      radical (X₁ * W * X₂) = radical (A * B * W) →
      ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 < K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
    intro X₁ X₂ W hX₁ hW hsum hW_le hg_le hr_le hrad_eq'
    have hrad := hrad_eq' ▸ hW_bound W hW
    have habc := abc_480_gcd_t26c K hABC hX₁ hW hsum hrad
    have hg_lt : (Nat.gcd X₁ W : ℝ) < K0 ^ 5 :=
      lt_of_le_of_lt (by exact_mod_cast hg_le) (hq₁_pow_lt5 c₁' hc₁'_le)
    have hR_lt : ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) < K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by
      have hW_r : (W : ℝ) < (r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂ := lt_of_le_of_lt (by exact_mod_cast hW_le) hmax_U
      push_cast
      calc (3 : ℝ) * (r : ℝ) ^ 2 * (q₁ : ℝ) * (W : ℝ)
          = ((3 : ℝ) * (q₁ : ℝ) * (W : ℝ)) * (r : ℝ) ^ 2 := by ring
        _ < (K0 * K0 * ((r : ℝ) * K0 ^ 5 * (3 : ℝ) ^ f₂)) * (r : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul'' (mul_lt_mul'' (by linarith) hq₁_1 (by norm_num) hq₁_r.le) hW_r
                (mul_nonneg (by norm_num) hq₁_r.le) (Nat.cast_nonneg W))
              (pow_pos hr_r 2)
        _ = K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂ := by ring
    calc ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 ≤ (X₂ : ℝ) ^ 480 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr_le) 480
      _ < (Nat.gcd X₁ W : ℝ) ^ 480 * K0 ^ 480 * ((3 * r ^ 2 * q₁ * W : ℕ) : ℝ) ^ 481 := habc
      _ < (K0 ^ 5) ^ 480 * K0 ^ 480 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 :=
          mul_lt_mul''
            (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hg_lt (Nat.cast_nonneg _) (by decide)) (pow_pos hK_pos 480))
            (pow_lt_pow_left₀ hR_lt (by positivity) (by decide))
            (by positivity) (by positivity)
      _ = K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481 := by
          rw [pow_mul_eq_t26c (by decide : 5 * 480 = 2400), pow_add_eq_t26c (by decide : 2400 + 480 = 2880)]
  rcases lt_or_gt_of_ne hU_ne with hlt | hgt
  · set W := U₂ - U₁
    have hW_pos : 0 < W := by dsimp only [W]; omega
    have hBWA : B + W = A := Nat.add_right_cancel (by
      calc B + W + U₁ = B + (U₂ - U₁ + U₁) := by dsimp only [W]; ring
        _ = B + U₂ := by rw [Nat.sub_add_cancel hlt.le]
        _ = A + U₁ := hAB_eq.symm)
    have hB_le_A : r ^ (2 * er + 1) ≤ A :=
      le_trans (Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)) (hBWA ▸ Nat.le_add_right B W)
    have hg_eq : Nat.gcd B W = Nat.gcd A B := by
      rw [Nat.gcd_comm A B, ← hBWA, Nat.gcd_self_add_right]
    exact hstep (Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hr_p.pos _)) hW_pos hBWA
      (le_trans (by dsimp only [W]; omega) (le_max_right _ _)) (hg_eq ▸ hgcd_le) hB_le_A
      (congrArg radical (by ring))
  · set W := U₁ - U₂
    have hW_pos : 0 < W := by dsimp only [W]; omega
    have hAWB : A + W = B := Nat.add_right_cancel (by
      calc A + W + U₂ = A + (U₁ - U₂ + U₂) := by dsimp only [W]; ring
        _ = A + U₁ := by rw [Nat.sub_add_cancel hgt.le]
        _ = B + U₂ := hAB_eq)
    have hg_eq : Nat.gcd A W = Nat.gcd A B := by rw [← hAWB, Nat.gcd_self_add_right]
    exact hstep (Nat.mul_pos (Nat.mul_pos hhr2_pos (pow_pos hq₁_p.pos _)) (pow_pos (by decide) _))
      hW_pos hAWB (le_trans (by dsimp only [W]; omega) (le_max_left _ _)) (hg_eq ▸ hgcd_le)
      (Nat.le_mul_of_pos_left _ (pow_pos hq₁_p.pos _)) (congrArg radical (by ring))

private theorem b4_split_n480_t26c (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hq₀_p : q₀.Prime) (hq₀_odd : Odd q₀) (hq₁_p : q₁.Prime)
    (he₁ : 1 ≤ P.m.factorization q₁)
    (hd_m2 : P.index ∣ P.m ^ 2)
    (hm_n : P.m ∣ n) (hrad_eq : radical P.index = 3 * q₀ * q₁)
    (hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, 3})
    (hc₁_le : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₁ ≤ 2 * P.m.factorization q₁)
    (hσ1_eq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) =
      3 ^ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization 3)
    (hσ3_eq : σ 1 (3 ^ (2 * P.m.factorization 3)) =
      q₀ * q₁ ^ (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₁)
    (hVp1 : (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization 3
  set c₁ := (σ 1 (3 ^ (2 * e₂))).factorization q₁
  have hB4_q1 := sigma_prime_pow_eq_three_pow_n480_t26c K hABC hq₁_p he₁ hσ1_eq
  have hq₁_1 : (q₁ : ℝ) < K0 := hB4_q1.2.1
  have hq₁_2e₁_5 : ((q₁ ^ (2 * e₁) : ℕ) : ℝ) < K0 ^ 5 := hB4_q1.2.2
  obtain ⟨r, hr_pure, hr_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≠ 0)
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_p.pos
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have h3_d : 3 ∈ P.index.primeFactors := by rw [hpf]; simp
  have hne0r : q₀ ≠ r := fun h ↦ hr_nd (by rw [← h, hpf]; simp)
  have hne1r : q₁ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₁_d)
  have hne3r : 3 ≠ r := fun h ↦ hr_nd (by rw [← h]; exact h3_d)
  set er := P.m.factorization r
  have her : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hvr_ge1 : 1 ≤ (σ 1 (r ^ (2 * er))).factorization q₀ := by omega
  have hvr_le1 : (σ 1 (r ^ (2 * er))).factorization q₀ ≤ 1 := by
    have hle := Finset.single_le_sum
      (f := fun x ↦ (σ 1 (x ^ (2 * P.m.factorization x))).factorization q₀)
      (fun _ _ ↦ Nat.zero_le _) hr_pure
    exact hle.trans hVp1.le
  have hvr1 : (σ 1 (r ^ (2 * er))).factorization q₀ = 1 := by omega
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  set f₁ := (σ 1 (r ^ (2 * er))).factorization q₁
  set f₂ := (σ 1 (r ^ (2 * er))).factorization 3
  have hσr_eq : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
    have h := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne03 hne13 (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
    rw [hvr1, pow_one] at h; exact h
  have hf₁_le : f₁ ≤ 2 * e₁ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hr_p _).ne' (index_pos_e1o3 P).ne').mpr hσr_dvd q₁
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [f₁, e₁, er] at *; omega
  have hf₂_le : f₂ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hr_p _).ne' (index_pos_e1o3 P).ne').mpr hσr_dvd 3
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [f₂, e₂, er] at *; omega
  have hq₁_pow_lt5 : ∀ t : ℕ, t ≤ 2 * e₁ → ((q₁ ^ t : ℕ) : ℝ) < K0 ^ 5 := fun t ht ↦
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right hq₁_p.pos ht) hq₁_2e₁_5
  have hrad_of_r_er : ∀ E : ℕ, ((r ^ er : ℕ) : ℝ) < K0 ^ E → 2 * E + 3 ≤ 107 →
      (radical P.index : ℝ) < K0 ^ 107 := by
    intro E hre hsum
    have hq₀_lt : (q₀ : ℝ) < K0 ^ (2 * E + 1) := by
      have h0 : q₀ < 2 * (r ^ er) ^ 2 := by
        have hle : q₀ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
          have : 1 ≤ q₁ ^ f₁ * 3 ^ f₂ := Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos (by decide) _)
          nlinarith
        have hlt := lt_of_le_of_lt (hσr_eq ▸ hle) (sigma_prime_pow_lt_two_pow_e1o3 hr_p)
        rwa [← pow_mul, mul_comm er 2]
      calc (q₀ : ℝ) < 2 * ((r ^ er : ℕ) : ℝ) ^ 2 := by exact_mod_cast h0
        _ < K0 * (K0 ^ E) ^ 2 :=
            mul_lt_mul'' (by linarith) (pow_lt_pow_left₀ hre (by positivity) (by decide))
              (by norm_num) (by positivity)
        _ = K0 ^ (2 * E + 1) := by rw [← pow_mul, mul_comm E 2, ← pow_succ']
    exact rad_bound_t26c K0 hK10 hq₀_p hq₁_p hrad_eq (2 * E + 1) 1 hq₀_lt
      (by simpa only [pow_one] using hq₁_1) (by omega)
  rcases (by omega : er = 1 ∨ er = 2 ∨ 3 ≤ er) with her_1 | her_2 | her_3
  · rw [her_1, mul_one] at hσr_eq
    have hr_16 := b4_er_eq1_t26c K hABC hq₁_p hr_p hc₁_le hf₁_le hq₁_1 hq₁_2e₁_5 hσ3_eq hσr_eq
    exact hrad_of_r_er 16 (by rw [her_1, pow_one]; exact hr_16) (by decide)
  · have hf₂_0 : f₂ = 0 := by
      by_contra hne0
      have h3dvd : 3 ∣ σ 1 (r ^ 4) := by
        rw [show 4 = 2 * er by omega, hσr_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
      rw [sigma_one_prime_pow hr_p] at h3dvd
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h3dvd
      exact not_three_dvd_phi5_t26c r
        (by rw [show r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = 1 + r + r ^ 2 + r ^ 3 + r ^ 4 by ring]; exact h3dvd)
    have habc_r5 := b4_er_ge2_abc_bound_t26c K hABC hq₁_p hr_p hr_odd hne1r hne3r hc₁_le hf₁_le hq₁_1 hq₁_2e₁_5 hσ3_eq hσr_eq
    rw [her_2, hf₂_0, pow_zero, mul_one] at habc_r5
    have hr_7 : (r : ℝ) < K0 ^ 7 := by
      have hxB : (r : ℝ) ^ (3 * 481 + 957) ≤ ((r ^ 5 : ℕ) : ℝ) ^ 480 := by push_cast; rw [← pow_mul]
      exact abc_480_elim_t26c hr_r hK10 (by positivity) (by decide) hxB habc_r5 le_rfl (by decide)
    have hre_14 : ((r ^ er : ℕ) : ℝ) < K0 ^ 14 := by
      rw [her_2]; push_cast
      calc (r : ℝ) ^ 2 < (K0 ^ 7) ^ 2 := pow_lt_pow_left₀ hr_7 hr_r.le (by decide)
        _ = K0 ^ 14 := pow_mul_eq_t26c (by decide)
    exact hrad_of_r_er 14 hre_14 (by decide)
  · have hgeom3 := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₂)
    rw [hσ3_eq, show (3 - 1 : ℕ) = 2 by decide] at hgeom3
    have habc_rer := b4_er_ge2_abc_bound_t26c K hABC hq₁_p hr_p hr_odd hne1r hne3r hc₁_le hf₁_le hq₁_1 hq₁_2e₁_5 hσ3_eq hσr_eq
    have h3f2_sq : (3 ^ f₂) ^ 2 < 2 * r ^ (2 * er) * q₁ ^ c₁ := by
      have h1' : q₀ * 3 ^ f₂ < 2 * r ^ (2 * er) := by
        have hle : q₀ * 3 ^ f₂ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := by have : 1 ≤ q₁ ^ f₁ := pow_pos hq₁_p.pos f₁; nlinarith
        exact lt_of_le_of_lt (hσr_eq ▸ hle) (sigma_prime_pow_lt_two_pow_e1o3 hr_p)
      have h2' : 3 ^ f₂ < q₀ * q₁ ^ c₁ := by
        have h3p : 3 ^ f₂ ≤ 3 ^ (2 * e₂) := Nat.pow_le_pow_right (by decide) hf₂_le
        have h3lt : 3 * 3 ^ (2 * e₂) = 1 + 2 * (q₀ * q₁ ^ c₁) := by rw [mul_comm 3 _, ← pow_succ, hgeom3]
        have hq0_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
        have : 1 ≤ q₁ ^ c₁ := pow_pos hq₁_p.pos c₁; nlinarith
      have hmul : q₀ * (3 ^ f₂) ^ 2 < q₀ * (2 * r ^ (2 * er) * q₁ ^ c₁) := by
        calc q₀ * (3 ^ f₂) ^ 2 = (q₀ * 3 ^ f₂) * 3 ^ f₂ := by ring
          _ < (2 * r ^ (2 * er)) * (q₀ * q₁ ^ c₁) := Nat.mul_lt_mul'' h1' h2'
          _ = q₀ * (2 * r ^ (2 * er) * q₁ ^ c₁) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsq := pow_lt_pow_left₀ habc_rer (by positivity) (by decide : 2 ≠ 0)
    have h3f2_r : ((3 : ℝ) ^ f₂) ^ 2 < K0 ^ 6 * (r : ℝ) ^ (2 * er) := by
      have h1 : ((3 : ℝ) ^ f₂) ^ 2 < 2 * (r : ℝ) ^ (2 * er) * ((q₁ ^ c₁ : ℕ) : ℝ) := by exact_mod_cast h3f2_sq
      have h2 : 2 * ((q₁ ^ c₁ : ℕ) : ℝ) < K0 ^ 6 := by
        calc (2 : ℝ) * ((q₁ ^ c₁ : ℕ) : ℝ) < K0 * K0 ^ 5 := mul_lt_mul'' (by linarith) (hq₁_pow_lt5 c₁ hc₁_le) (by norm_num) (by positivity)
          _ = K0 ^ 6 := by rw [← pow_succ']
      calc ((3 : ℝ) ^ f₂) ^ 2 < (2 * ((q₁ ^ c₁ : ℕ) : ℝ)) * (r : ℝ) ^ (2 * er) := by linarith
        _ < K0 ^ 6 * (r : ℝ) ^ (2 * er) := mul_lt_mul_of_pos_right h2 (pow_pos hr_r _)
    have hR2 : (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2 < K0 ^ 20 * (r : ℝ) ^ (2 * er + 6) := by
      calc (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2 = K0 ^ 14 * (r : ℝ) ^ 6 * ((3 : ℝ) ^ f₂) ^ 2 := by ring
        _ < K0 ^ 14 * (r : ℝ) ^ 6 * (K0 ^ 6 * (r : ℝ) ^ (2 * er)) := mul_lt_mul_of_pos_left h3f2_r (mul_pos (pow_pos hK_pos 14) (pow_pos hr_r 6))
        _ = K0 ^ 20 * (r : ℝ) ^ (2 * er + 6) := by rw [pow_add (r : ℝ) (2 * er) 6]; ring
    have hmain : (r : ℝ) ^ (958 * er - 1926) < K0 ^ 15380 := by
      have hL : (((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480) ^ 2 = (r : ℝ) ^ (962 * er + 2886) * (r : ℝ) ^ (958 * er - 1926) := by
        push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]; exact congrArg ((r : ℝ) ^ ·) (by omega)
      have hR : (K0 ^ 2880 * (K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 481) ^ 2 < (r : ℝ) ^ (962 * er + 2886) * K0 ^ 15380 := by
        rw [mul_pow, pow_mul_eq_t26c (by decide : 2880 * 2 = 5760), ← pow_mul, mul_comm 481 2, pow_mul]
        calc K0 ^ 5760 * ((K0 ^ 7 * (r : ℝ) ^ 3 * (3 : ℝ) ^ f₂) ^ 2) ^ 481
            < K0 ^ 5760 * (K0 ^ 20 * (r : ℝ) ^ (2 * er + 6)) ^ 481 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR2 (by positivity) (by decide)) (pow_pos hK_pos 5760)
          _ = K0 ^ 5760 * (K0 ^ 9620 * (r : ℝ) ^ (962 * er + 2886)) := by
              rw [mul_pow, pow_mul_eq_t26c (by decide : 20 * 481 = 9620), ← pow_mul, show (2 * er + 6) * 481 = 962 * er + 2886 by ring]
          _ = (r : ℝ) ^ (962 * er + 2886) * K0 ^ 15380 := by
              rw [← mul_assoc, pow_add_eq_t26c (by decide : 5760 + 9620 = 15380), mul_comm]
      exact lt_of_mul_lt_mul_left (lt_trans (lt_of_eq_of_lt hL.symm hsq) hR) (pow_pos hr_r _).le
    have h316 : ((r ^ er : ℕ) : ℝ) ^ 316 < K0 ^ 15380 := by
      calc ((r ^ er : ℕ) : ℝ) ^ 316 = (r : ℝ) ^ (316 * er) := by push_cast; rw [← pow_mul, mul_comm]
        _ ≤ (r : ℝ) ^ (958 * er - 1926) := pow_le_pow_right₀ hr_ge1 (by omega)
        _ < K0 ^ 15380 := hmain
    exact hrad_of_r_er 49 (lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 316) h316 (by decide : 15380 ≤ 49 * 316)) (by decide)

/-- **[Part B — Théorème maître (`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}`, 4/5 scissions B1–B4)]** :
Sous `EffectiveABC` seul à `N = 480`, si `P.α = 1`, `P.index.primeFactors = {q₀, q₁, 3}`, `e₀ = 1`,
et qu'on n'est PAS dans la scission résiduelle unique `(c₀ = 0, d₀ = 1, Vp = 1)`, alors
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
theorem alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hnot_B5 : ¬ ((σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1)) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ by
    have hx_p := Nat.prime_of_mem_primeFactors hx
    exact Nat.mem_primeFactors.mpr ⟨hx_p, hx_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have h3_d : 3 ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_m : q₁ ∈ P.m.primeFactors := hd_sub_m hq₁_d
  have h3_m : 3 ∈ P.m.primeFactors := hd_sub_m h3_d
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_m
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization 3
  have he₁ : 1 ≤ e₁ := (hq₁_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have he₂ : 1 ≤ e₂ := (Nat.prime_three.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors h3_m)
  have hrad_eq : radical P.index = 3 * q₀ * q₁ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne03]), Finset.prod_pair hne13]; ring
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ3_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd h3_m hne03.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, 3} := fun x hx r hr ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, dvd_trans (Nat.dvd_of_mem_primeFactors hr) hx, (index_pos_e1o3 P).ne'⟩
  set c₀ := (σ 1 (3 ^ (2 * e₂))).factorization q₀
  set c₁ := (σ 1 (3 ^ (2 * e₂))).factorization q₁
  set d₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
  set d₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization 3
  set Vp := ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
    (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
  have hσ3_eq : σ 1 (3 ^ (2 * e₂)) = q₀ ^ c₀ * q₁ ^ c₁ := by
    have h := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne03 hne13 (sigma_pp_pos_e1o3 Nat.prime_three _) (hsub_of _ hσ3_dvd)
    rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 Nat.prime_three), pow_zero, mul_one] at h; exact h
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₀ ^ d₀ * 3 ^ d₂ := by
    have h := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne03 hne13 (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
    rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p), pow_zero, mul_one] at h; exact h
  have hc₁_le : c₁ ≤ 2 * e₁ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 Nat.prime_three _).ne' (index_pos_e1o3 P).ne').mpr hσ3_dvd q₁
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₁
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [c₁, e₁, e₂] at *; omega
  have hd₂_le : d₂ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd 3
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [d₂, e₁, e₂] at *; omega
  have hT1 := alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0
  have hVp_le1 : Vp ≤ 1 := hT1.2.2.2.1
  have hsum_tot : Vp + (c₀ + d₀) = 2 := by
    have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hq₀_ne_p : q₀ ≠ P.p := fun h ↦
      P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hq₀_m))
    have htot : (∑ r ∈ P.m.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      rw [← factorization_prod_apply_e1o3 P.m.primeFactors _
          (fun r hr ↦ (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hr) _).ne') q₀,
        ← sigma_m_sq_prod_e1o3 P, hσ_eq,
        Nat.factorization_mul P.hp_prime.ne_zero (index_pos_e1o3 P).ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hq₀_ne_p ((Nat.prime_dvd_prime_iff_eq hq₀_p P.hp_prime).mp hd)),
        zero_add, hT17.2.2.1]
    have hsplit : Vp + (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 2 := by
      dsimp only [Vp]; rw [Finset.sum_sdiff hd_sub_m, htot]
    have hidx : (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = d₀ + c₀ := by
      rw [hpf, Finset.sum_insert (by simp [hne01, hne03]), Finset.sum_pair hne13,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₀_p), zero_add]
    omega
  rcases (by omega :
      (c₀ = 2 ∧ d₀ = 0) ∨ (c₀ = 0 ∧ d₀ = 2) ∨ (c₀ = 1 ∧ d₀ = 1) ∨ (c₀ = 1 ∧ d₀ = 0 ∧ Vp = 1)) with
      ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩ | ⟨hc0, hd0⟩ | ⟨hc0, hd0, hVp1⟩
  · rw [hd0, pow_zero, one_mul] at hσ1_eq
    rw [hc0] at hσ3_eq
    exact b1_split_n480_t26c K hABC hq₀_p hq₁_p he₁ hrad_eq hσ1_eq hσ3_eq
  · rw [hc0, pow_zero, one_mul] at hσ3_eq
    rw [hd0] at hσ1_eq
    exact b2_split_n480_t26c K hABC hq₀_p hq₁_p hne03 he₁ he₂ hrad_eq hσ1_eq hσ3_eq
  · rw [hc0, pow_one] at hσ3_eq
    rw [hd0, pow_one] at hσ1_eq
    exact b3_split_n480_t26c K hABC hq₀_p hq₀_odd hq₁_p hq₁_odd hne13 he₁ hc₁_le hd₂_le hrad_eq hσ1_eq hσ3_eq
  · rw [hd0, pow_zero, one_mul] at hσ1_eq
    rw [hc0, pow_one] at hσ3_eq
    exact b4_split_n480_t26c K hABC hodd P hα1 hq₀_m hp_dvd hpf hne01 hne03 hne13
      hq₀_p hq₀_odd hq₁_p he₁ hd_m2 hm_n hrad_eq hsub_of hc₁_le hσ1_eq hσ3_eq hVp1

/-! ### Pont maître `AssemblyStatusV10` (ZERO coût `R`/`B`) & Anti-*spoof* -/

/-- **[V10 Bridge — paramétré par Part A (`g = 1 ∨ q₀ % 3 = 2`)]** :
Démontre la compatibilité exacte avec `AssemblyStatusV10.lean` (`ResLockCOmegaGe3G1V10` &
`ResLockCOmegaGe3GGt1V10`) à coût **NUL** sur `R` et `B` (`M₄₈₀ ^ 745 ≤ R` déjà présent). -/
theorem assembly_v10_e0_one_omega_three_bridge_of_partA
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hPartA : ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.m.factorization q₀ = 1 →
      (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2) →
      (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107)
    (R K_d M M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ))
    (hR : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ = 1 →
      q₀ % 3 = 1 ∧ 3 ∣ eulerGeneratorCofactor P q₀ ∧ 3 ∈ P.index.primeFactors ∧
      (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
      (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧ q₁ ≠ 3 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1) ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1) := by
  have hK10 := ten_lt_K_480_e1o3 K hABC
  have hM1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hK107_le_R : K (1 / (480 : ℝ)) ^ 107 ≤ (R : ℝ) := by
    calc K (1 / (480 : ℝ)) ^ 107 ≤ (max (K (1 / (480 : ℝ))) 1) ^ 107 :=
          pow_le_pow_left₀ (by linarith) (le_max_left _ _) 107
      _ ≤ (M₄₈₀ : ℝ) ^ 107 := pow_le_pow_left₀ (by positivity) hM₄₈₀ 107
      _ ≤ (M₄₈₀ : ℝ) ^ 745 := pow_le_pow_right₀ hM1 (by decide)
      _ = ((M₄₈₀ ^ 745 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hR
  refine ⟨fun hG1 ↦ ?_, fun hGt1 hω3 he0 ↦ ?_⟩
  · have hv5 : ResLockCOmegaGe3G1V5 R K_d M n P q₀ := hG1.1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hω_ge3 : 3 ≤ omega P.index := hv5.2.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg1 : eulerGeneratorCofactor P q₀ = 1 := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hcontra : omega P.index = 3 → P.m.factorization q₀ = 1 → False := fun hω3 he0 ↦ by
      have hrad := hPartA hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inl hg1)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    refine ⟨fun he0 ↦ by by_contra hlt; exact hcontra (by omega) he0, fun hω3 ↦ ?_⟩
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have he_ge1 : 1 ≤ P.m.factorization q₀ :=
      (hq₀_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
    by_contra hlt2; exact hcontra hω3 (by omega)
  · have hv5 : ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ := hGt1.1.1.1.1.1
    have hα1 : P.α = 1 := hv5.1
    have hRlt : R < radical P.index := hv5.2.2.1
    have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
    have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := hv5.2.2.2.2.2.2.2.2.2.2.1
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hne3 : q₀ ≠ 3 := fun h3 ↦ by
      have hg1 := (alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0).2.2.2.2 h3
      omega
    have hmod_ne2 : q₀ % 3 ≠ 2 := fun h2 ↦ by
      have hrad := hPartA hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 (Or.inr h2)
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    have hq₀_mod3 : q₀ % 3 = 1 := by
      have h3nd : ¬ 3 ∣ q₀ := fun h3 ↦ hne3 ((hq₀_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
      have : q₀ % 3 ≠ 0 := fun hz ↦ h3nd (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    have hpg : eulerGeneratorCofactor P q₀ * P.p = q₀ ^ 2 + q₀ + 1 := by
      have h := hstruct.2.1
      rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      linarith
    have h3_dvd_g : 3 ∣ eulerGeneratorCofactor P q₀ := by
      have h3_phi : 3 ∣ q₀ ^ 2 + q₀ + 1 := by
        apply Nat.dvd_of_mod_eq_zero
        have hm : (q₀ ^ 2 + q₀ + 1) % 3 = ((q₀ % 3) ^ 2 + (q₀ % 3) + 1) % 3 := by
          simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [hm, hq₀_mod3]; decide
      rw [← hpg] at h3_phi
      rcases Nat.prime_three.dvd_mul.mp h3_phi with hg3 | hp3
      · exact hg3
      · exfalso
        have hp_eq3 : P.p = 3 := (P.hp_prime.eq_one_or_self_of_dvd 3 hp3).resolve_left (by decide) |>.symm
        have := P.hp4; omega
    have h3_d : 3 ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans h3_dvd_g hstruct.2.2.2.2.2.1, (index_pos_e1o3 P).ne'⟩
    have hq₀_d : q₀ ∈ P.index.primeFactors := by
      have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
      exact Nat.mem_primeFactors.mpr
        ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_e1o3 P).ne').mpr (by omega), (index_pos_e1o3 P).ne'⟩
    have hcard_er : ((P.index.primeFactors.erase q₀).erase 3).card = 1 := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      rw [Finset.card_erase_of_mem h3_er, Finset.card_erase_of_mem hq₀_d]
      unfold omega at hω3; omega
    obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq₁_mem_er : q₁ ∈ (P.index.primeFactors.erase q₀).erase 3 := by rw [hq₁_eq]; simp
    have hne13 : q₁ ≠ 3 := (Finset.mem_erase.mp hq₁_mem_er).1
    have hq₁_er0 : q₁ ∈ P.index.primeFactors.erase q₀ := (Finset.mem_erase.mp hq₁_mem_er).2
    have hne10 : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁_er0).1
    have hq₁_d : q₁ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₁_er0).2
    have hpf : P.index.primeFactors = {q₀, q₁, 3} := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      have h1 : P.index.primeFactors.erase q₀ = insert 3 {q₁} := by
        rw [← hq₁_eq, Finset.insert_erase h3_er]
      rw [← Finset.insert_erase hq₀_d, h1]
      ext x; simp [or_comm]
    have hB5 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
        (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1 := by
      by_contra hnot_B5
      have hrad := alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc K hABC hodd hperf P
        hα1 hq₀_m hp_dvd he0 hpf hne10.symm hne3 hne13 hnot_B5
      have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
      linarith
    exact ⟨hq₀_mod3, h3_dvd_g, h3_d, hB5.1, ⟨q₁, hq₁_d, hne10, hne13, hB5.2.1⟩, hB5.2.2⟩

/-- **[V10 Bridge spécialisé (`T26b + T26c`)]** : ferme `100 %` de `(g = 1 ∨ q₀ % 3 = 2)`
et `4/5` scissions `B1–B4` de `q₀ % 3 = 1` à coût **NUL** sur `R` et `B`, isolant `B5`. -/
theorem assembly_v10_e0_one_omega_three_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R K_d M M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ)) (hR : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      omega P.index = 3 → P.m.factorization q₀ = 1 →
      q₀ % 3 = 1 ∧ 3 ∣ eulerGeneratorCofactor P q₀ ∧ 3 ∈ P.index.primeFactors ∧
      (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
      (∃ q₁ ∈ P.index.primeFactors, q₁ ≠ q₀ ∧ q₁ ≠ 3 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1) ∧
      (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1) :=
  assembly_v10_e0_one_omega_three_bridge_of_partA K hABC
    (fun hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 hcond ↦
      alpha_one_omega_three_e0_one_mod3_eq2_or_g1_complete_n480_abc K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 hcond)
    R K_d M M₄₈₀ hM₄₈₀ hR hodd hperf P

/-- **[Filtre anti-*spoof* & témoins `T26` v10 (`100 % ℕ`)]** :
Certifie `descartesSpoof` (`198585576189`, `¬ Prime 22021`, `¬ Perfect`), les témoins Part A
(`31^2 + 31 + 1 = 3 * 331`, `¬ Prime 993`), et la famille `B5` (`13^2 + 13 + 1 = 3 * 61`, `σ(3^4) = 11^2`). -/
theorem descartesSpoof_t26_v10_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (31 ^ 2 + 31 + 1 = 3 * 331 ∧ ¬ Nat.Prime 993) ∧
    (Nat.Prime 13 ∧ Nat.Prime 61 ∧ 61 % 3 = 1 ∧ 13 ^ 2 + 13 + 1 = 3 * 61 ∧ 2 * 13 + 1 = 3 ^ 3 ∧ 4 * 61 = 3 ^ 5 + 1) ∧
    (Nat.Prime 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2) := by
  have hsp := descartesSpoof_assembly_status_v10_filter.1.1.1.1.1
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩,
    ⟨by decide, by norm_num⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by rw [sigma_one_prime_pow Nat.prime_three]; decide⟩⟩

end Strategy.Proofs

end
