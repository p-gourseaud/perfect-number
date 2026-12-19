module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Bounds

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete
import Strategy.Proofs.LockCEoOneOmegaThreeMod3Eq2
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10

/-!
# Verrou C (`P.α = 1`, `e₀ = 1`, `ω(d) = 3`) — Clôture complète `100 %` de `B5` & tous `g ≥ 1` (`T27`)

Sous `EffectiveABCConjectureStmt K` seul (`N = 480`, `0 Poly = 0`, zéro coût sur `R` et `B`) :
1. **`alpha_one_omega_three_e0_one_b5_complete_n480_abc`** : ferme `100 %` de la 5e scission `B5`
   (`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}`, `c₀ = 0, d₀ = 1, f₀ = 1`) avec `rad(d) < K(1/480)^317` ;
2. **`alpha_one_omega_three_e0_one_complete_all_g_n480_abc`** : clôture unifiée `100 %` de
   `P.α = 1 ∧ ω(P.index) = 3 ∧ P.m.factorization q₀ = 1` pour tout `g ≥ 1` (`rad(d) < K(1/480)^317`) ;
3. **`assembly_v10_e0_one_omega_three_complete_bridge`** : supprime `100 %` de `ω(d) = 3 ∧ e₀ = 1`
   des deux verrous `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10` à coût nul (`M₄₈₀^745 ≤ R`) ;
4. **`alpha_one_omega_three_e0_one_complete_finite_of_abc`** : finitude 4-variantes *abc*
   (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) ;
5. **`descartesSpoof_and_b5_complete_filter`** : filtre anti-*spoof* & témoins exacts `100 % ℕ`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Auxiliaires locaux (`_b5c`) -/

private theorem exists_effective_abc_of_abc_b5c (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem bound_n_of_rad_bound_b5c
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      radical P.index ≤ R → n < B_fin := by
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  refine ⟨max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1, fun n hodd hperf P hrad ↦ ?_⟩
  have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
    (le_max_right _ _)
    (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _)
    (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    n hodd hperf P hrad
  exact lt_of_le_of_lt hle (Nat.lt_succ_self _)

private theorem er1_alg0_b5c (a g k r : ℝ) : a * (g * k * r) = a * k * r * g := by ring

private theorem er1_alg1_b5c (a1 a2 a3 b c : ℝ) : a1 * a2 * (a3 * b * c) = (a1 * a2 * a3) * b * c := by ring

private theorem er1_alg2_b5c (k q y1 y2 : ℝ) : k * q * (y1 * y2) = k * y1 * (q * y2) := by ring

private theorem er1_alg3_b5c (k q y1 y2 : ℝ) : (k * q * (y1 * y2)) = k * q * y1 * y2 := by ring

private theorem er1_alg4_b5c (k1 q1 k2 q2 y : ℝ) :
    k1 * q1 * (k2 * q2) * y = (k1 * k2) * ((q1 * q2) * y) := by ring

/-! ### Branche `e_r = 1` : `(radical P.index : ℝ) < K(1/480)^271` -/

private theorem b5_er_eq_one_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (hq₁_ge5 : 5 ≤ q₁) (hne13 : q₁ ≠ 3)
    (hr_p : r.Prime) (_hr_ge5 : 5 ≤ r)
    (_he₁ : 1 ≤ e₁) (_hf₁_le : f₁ ≤ 2 * e₁)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ 2) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (htrich : q₁ ^ (2 * e₁ + 1) <
        6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) -
          (q₁ - 1) * 3 ^ d₂ + 1) ∨
      q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
      (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 2 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 1) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 271 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have hf₂_le1 : f₂ ≤ 1 := by
    by_contra h2
    have h9 : 9 ∣ r ^ 2 + r + 1 := by
      have hphi : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow hr_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [← hphi, hσr]
      have : 9 ∣ 3 ^ f₂ := ⟨3 ^ (f₂ - 2), by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, show 2 + (f₂ - 2) = f₂ by omega]⟩
      exact dvd_mul_of_dvd_right this _
    exact not_nine_dvd_phi3_b5 r h9
  have h3f₂_le3 : 3 ^ f₂ ≤ 3 := by
    calc 3 ^ f₂ ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hf₂_le1
      _ = 3 := pow_one 3
  rcases htrich with hEarly | hBranch
  · have hQ_lt : (Q : ℝ) < K0 ^ 90 := by
      have h1 : Q < 36 * x ^ 4 := by
        have hx1 : 1 ≤ x := by omega
        have hM1 : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ x ^ 2 * (3 * x ^ 2 + 1) := by
          have : x ≤ x ^ 2 * (3 * x ^ 2 + 1) := by nlinarith
          omega
        have hM : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ 6 * x ^ 4 := by nlinarith
        omega
      have h36 : (36 : ℝ) < K0 ^ 2 := by nlinarith
      calc (Q : ℝ) < 36 * (x : ℝ) ^ 4 := by dsimp only [Q]; exact_mod_cast h1
        _ < K0 ^ 2 * (K0 ^ 22) ^ 4 := by gcongr
        _ = K0 ^ 90 := by ring
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 90 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 90 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 102 := by ring
      _ ≤ K0 ^ 271 := pow_le_pow_right₀ hK1 (by decide)
  set A_t := x * (2 * r + 1) ^ 2
  set B_t := 3 * x + 4 * 3 ^ f₂ * q₁ ^ f₁
  set C_t := 4 * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁)
  have hABC_eq : A_t + B_t = C_t := by
    have hphi : r ^ 2 + r + 1 = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
      have h1 : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow hr_p]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [← h1, hσr]
    have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
    dsimp only [A_t, B_t, C_t]; rw [hqpow]
    have h1 : x * ((2 * r + 1) ^ 2 + 3) = 4 * (x * q₀) * q₁ ^ f₁ * 3 ^ f₂ := by
      calc x * ((2 * r + 1) ^ 2 + 3) = 4 * x * (r ^ 2 + r + 1) := by ring
        _ = 4 * x * (q₀ * q₁ ^ f₁ * 3 ^ f₂) := by rw [hphi]
        _ = 4 * (x * q₀) * q₁ ^ f₁ * 3 ^ f₂ := by ring
    have h2 : 4 * (x * q₀) * q₁ ^ f₁ * 3 ^ f₂ + 4 * 3 ^ f₂ * q₁ ^ f₁ =
        4 * 3 ^ f₂ * ((x * q₀ + 1) * q₁ ^ f₁) := by ring
    rw [hxq0] at h2
    linarith
  have hG_le : Nat.gcd A_t B_t ≤ 15 * x := by
    set G := Nat.gcd A_t B_t
    have hGB : G ∣ B_t := Nat.gcd_dvd_right A_t B_t
    have hGC : G ∣ C_t := by rw [← hABC_eq]; exact dvd_add (Nat.gcd_dvd_left A_t B_t) hGB
    by_cases hf10 : f₁ = 0
    · have hB_le : B_t ≤ 15 * x := by dsimp only [B_t]; rw [hf10, pow_zero, mul_one]; omega
      exact le_trans (Nat.le_of_dvd (by positivity) hGB) hB_le
    · have hcop_q1 : Nat.Coprime G q₁ := by
        rw [Nat.coprime_comm, hq₁_p.coprime_iff_not_dvd]
        intro hq1G
        have hq1B : q₁ ∣ B_t := dvd_trans hq1G hGB
        have hq1_term : q₁ ∣ 4 * 3 ^ f₂ * q₁ ^ f₁ :=
          dvd_mul_of_dvd_right (dvd_pow_self q₁ hf10) _
        have hq1_3x : q₁ ∣ 3 * x := (Nat.dvd_add_left hq1_term).mp hq1B
        rcases hq₁_p.dvd_mul.mp hq1_3x with h3 | hx_d
        · exact hne13 ((Nat.prime_three.eq_one_or_self_of_dvd q₁ h3).resolve_left hq₁_p.ne_one)
        · rcases hq₁_p.dvd_mul.mp hx_d with hm1 | h3d
          · exact absurd (Nat.le_of_dvd (by omega) hm1) (by omega)
          · exact hne13
              ((Nat.prime_three.eq_one_or_self_of_dvd q₁ (hq₁_p.dvd_of_dvd_pow h3d)).resolve_left
                hq₁_p.ne_one)
      have hG_dvd_12 : G ∣ 4 * 3 ^ f₂ := by
        have hcop_pow : Nat.Coprime G (q₁ ^ (2 * e₁ + 1 + f₁)) := Nat.Coprime.pow_right _ hcop_q1
        exact hcop_pow.dvd_of_dvd_mul_right hGC
      have hG_le12 : G ≤ 4 * 3 ^ f₂ := Nat.le_of_dvd (by positivity) hG_dvd_12
      omega
  have hB_le : B_t ≤ 15 * x * q₁ ^ f₁ := by
    have h1 : 1 ≤ q₁ ^ f₁ := Nat.one_le_pow _ _ hq₁_p.pos
    have h2 : 4 * 3 ^ f₂ ≤ 3 * x := by omega
    dsimp only [B_t]; nlinarith
  have hrad : radical (A_t * B_t * C_t) ≤ 90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ := by
    have hq1_pos : 0 < q₁ := hq₁_p.pos
    have h1 : radical (A_t * B_t * C_t) ≤ 6 * x * q₁ * (2 * r + 1) * B_t := by
      apply radical_le_of_prime_dvd_b5 (by positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h12 | h3
      · rcases hw.dvd_mul.mp h12 with hA | hB
        · rcases hw.dvd_mul.mp hA with hxw | hrw
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxw 6) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _
        · exact dvd_mul_of_dvd_right hB _
      · rcases hw.dvd_mul.mp h3 with h3a | h3b
        · rcases hw.dvd_mul.mp h3a with h4 | h3f
          · have hw2 : w ∣ 2 := hw.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from h4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_trans hw2 (by decide : 2 ∣ 6)) _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_trans (hw.dvd_of_dvd_pow h3f) (by decide : 3 ∣ 6)) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow h3b) _) _) _
    calc radical (A_t * B_t * C_t) ≤ 6 * x * q₁ * (2 * r + 1) * B_t := h1
      _ ≤ 6 * x * q₁ * (2 * r + 1) * (15 * x * q₁ ^ f₁) := Nat.mul_le_mul_left _ hB_le
      _ = 90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ := by ring
  have habc := abc_480_gcd_b5 K hABC (by positivity) (by positivity) hABC_eq hrad
  have hQ_f1_le : (Q : ℝ) * (q₁ : ℝ) ^ f₁ * (Nat.gcd A_t B_t : ℝ) ≤ (4 : ℝ) * (x : ℝ) * (C_t : ℝ) := by
    have hnat : Q * q₁ ^ f₁ * Nat.gcd A_t B_t ≤ 4 * x * C_t := by
      have h1 : Q * q₁ ^ f₁ * Nat.gcd A_t B_t ≤ Q * q₁ ^ f₁ * (15 * x) :=
        Nat.mul_le_mul_left _ hG_le
      have h2 : 1 ≤ 3 ^ f₂ := Nat.one_le_pow _ _ (by decide)
      have hC_ge : 4 * Q * q₁ ^ f₁ ≤ C_t := by
        dsimp only [C_t]; rw [pow_add]
        calc 4 * Q * q₁ ^ f₁ = 4 * 1 * (Q * q₁ ^ f₁) := by ring
          _ ≤ 4 * 3 ^ f₂ * (Q * q₁ ^ f₁) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)
      nlinarith
    exact_mod_cast hnat
  have h2r1_sq : ((2 * r + 1 : ℕ) : ℝ) ^ 2 < 12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by
    have hnat : (2 * r + 1) ^ 2 < 12 * Q * q₁ ^ f₁ := by
      have h1 : x * (2 * r + 1) ^ 2 < 4 * 3 ^ f₂ * (Q * q₁ ^ f₁) := by
        have : A_t < C_t := by omega
        dsimp only [A_t, C_t] at this; rwa [pow_add] at this
      have h2 : 4 * (2 * r + 1) ^ 2 ≤ x * (2 * r + 1) ^ 2 := Nat.mul_le_mul_right _ hx_ge4
      have h3 : 4 * 3 ^ f₂ ≤ 12 := by omega
      have h4 : 4 * (2 * r + 1) ^ 2 < 12 * (Q * q₁ ^ f₁) :=
        lt_of_le_of_lt h2 (lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h3))
      have hassoc : 12 * (Q * q₁ ^ f₁) = 12 * Q * q₁ ^ f₁ := by ring
      rw [hassoc] at h4
      omega
    exact_mod_cast hnat
  have hq1_pos : 0 < q₁ := hq₁_p.pos
  have hrad_sq : (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 2 <
      K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by
    have h97200 : (97200 : ℝ) < K0 ^ 5 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hK10.le 5]
    push_cast
    calc (90 * (x : ℝ) ^ 2 * (q₁ : ℝ) * (2 * (r : ℝ) + 1) * (q₁ : ℝ) ^ f₁) ^ 2
        = 8100 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * ((2 * (r : ℝ) + 1) ^ 2) * ((q₁ : ℝ) ^ f₁) ^ 2 := by ring
      _ < 8100 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * (12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁) *
          ((q₁ : ℝ) ^ f₁) ^ 2 := by
          have : (2 * (r : ℝ) + 1) ^ 2 < 12 * (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by simpa using h2r1_sq
          gcongr
      _ = 97200 * (x : ℝ) ^ 4 * (q₁ : ℝ) ^ 2 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by ring
      _ < K0 ^ 5 * (K0 ^ 22) ^ 4 * (K0 ^ 11) ^ 2 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by gcongr
      _ = K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3 := by ring
  have h4x_lt : (4 : ℝ) * (x : ℝ) < K0 ^ 23 := by
    calc (4 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
      _ = K0 ^ 23 := by ring
  have hABC_sq : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960 <
      K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := by
    have hG_pos : (0 : ℝ) < (Nat.gcd A_t B_t : ℝ) :=
      Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (by positivity))
    have hstep1 : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 <
        ((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 *
          (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by
      have hmul : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (Nat.gcd A_t B_t : ℝ) ^ 480 <
          (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 *
            (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) *
            (Nat.gcd A_t B_t : ℝ) ^ 480 := by
        calc ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (Nat.gcd A_t B_t : ℝ) ^ 480
            = ((Q : ℝ) * (q₁ : ℝ) ^ f₁ * (Nat.gcd A_t B_t : ℝ)) ^ 480 := (mul_pow _ _ _).symm
          _ ≤ ((4 : ℝ) * (x : ℝ) * (C_t : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hQ_f1_le 480
          _ = ((4 : ℝ) * (x : ℝ)) ^ 480 * (C_t : ℝ) ^ 480 := mul_pow _ _ _
          _ < ((4 : ℝ) * (x : ℝ)) ^ 480 *
              ((Nat.gcd A_t B_t : ℝ) ^ 480 * K0 ^ 480 *
                (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) :=
              mul_lt_mul_of_pos_left habc (by positivity)
          _ = (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 *
                (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481) *
              (Nat.gcd A_t B_t : ℝ) ^ 480 := er1_alg0_b5c _ _ _ _
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    set R0 := (((90 * x ^ 2 * q₁ * (2 * r + 1) * q₁ ^ f₁ : ℕ) : ℝ))
    calc ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960
        = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480) ^ 2 :=
            (pow_mul_eq_b5 (by decide : 480 * 2 = 960)).symm
      _ < (((4 : ℝ) * (x : ℝ)) ^ 480 * K0 ^ 480 * R0 ^ 481) ^ 2 :=
          pow_lt_pow_left₀ hstep1 (by positivity) (by decide)
      _ = (((4 : ℝ) * (x : ℝ)) ^ 480) ^ 2 * (K0 ^ 480) ^ 2 * (R0 ^ 481) ^ 2 := by
          rw [mul_pow, mul_pow]
      _ = ((4 : ℝ) * (x : ℝ)) ^ 960 * K0 ^ 960 * (R0 ^ 2) ^ 481 := by
          rw [pow_mul_eq_b5 (by decide : 480 * 2 = 960),
            pow_mul_eq_b5 (by decide : 480 * 2 = 960), ← pow_mul R0 481 2, mul_comm 481 2, pow_mul]
      _ < (K0 ^ 23) ^ 960 * K0 ^ 960 * (K0 ^ 115 * (Q : ℝ) * ((q₁ : ℝ) ^ f₁) ^ 3) ^ 481 := by gcongr
      _ = (K0 ^ 22080 * K0 ^ 960 * K0 ^ 55315) * (Q : ℝ) ^ 481 *
          ((q₁ : ℝ) ^ f₁) ^ 1443 := by
          rw [pow_mul_eq_b5 (by decide : 23 * 960 = 22080), mul_pow, mul_pow,
            pow_mul_eq_b5 (by decide : 115 * 481 = 55315),
            pow_mul_eq_b5 (by decide : 3 * 481 = 1443)]
          exact er1_alg1_b5c _ _ _ _ _
      _ = K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := by
          rw [pow_add_eq_b5 (by decide : 22080 + 960 = 23040),
            pow_add_eq_b5 (by decide : 23040 + 55315 = 78355)]
  rcases hBranch with hY_small | hY3_bound
  · have hYf_lt : (q₁ : ℝ) ^ f₁ < K0 ^ 23 := by
      have h6 : (6 : ℝ) < K0 := by linarith
      calc (q₁ : ℝ) ^ f₁ < (6 : ℝ) * (x : ℝ) := by exact_mod_cast hY_small
        _ < K0 * K0 ^ 22 := by gcongr
        _ = K0 ^ 23 := by ring
    have hQ_red : (Q : ℝ) ^ 479 < K0 ^ 89464 := by
      have h1 : (Q : ℝ) ^ 479 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) <
          K0 ^ 89464 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by
        calc (Q : ℝ) ^ 479 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960)
            = ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960 := by
                rw [mul_pow, ← mul_assoc, pow_add_eq_b5 (by decide : 479 + 481 = 960)]
          _ < K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443 := hABC_sq
          _ = K0 ^ 78355 * ((q₁ : ℝ) ^ f₁) ^ 483 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by
                rw [← pow_add_eq_b5 (by decide : 483 + 960 = 1443) (x := (q₁ : ℝ) ^ f₁)]
                exact er1_alg2_b5c _ _ _ _
          _ < K0 ^ 78355 * (K0 ^ 23) ^ 483 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by gcongr
          _ = K0 ^ 89464 * ((Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 960) := by
                rw [pow_mul_eq_b5 (by decide : 23 * 483 = 11109),
                  pow_add_eq_b5 (by decide : 78355 + 11109 = 89464)]
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hQ_lt : (Q : ℝ) < K0 ^ 187 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 187 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 187 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 199 := by ring
      _ ≤ K0 ^ 271 := pow_le_pow_right₀ hK1 (by decide)
  · have hY3_lt : ((q₁ : ℝ) ^ f₁) ^ 3 < K0 ^ 24 * (Q : ℝ) := by
      have hnat : (q₁ ^ f₁) ^ 3 < 72 * x * Q := by
        have h1 : (q₁ ^ f₁) ^ 2 * q₁ ^ f₁ < (72 * x * q₁ ^ (2 * e₁ + 1 - f₁)) * q₁ ^ f₁ :=
          Nat.mul_lt_mul_of_pos_right (by simpa [pow_one] using hY3_bound)
            (pow_pos hq₁_p.pos f₁)
        have h2 : q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁ = Q := by
          dsimp only [Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
        calc (q₁ ^ f₁) ^ 3 = (q₁ ^ f₁) ^ 2 * q₁ ^ f₁ := by ring
          _ < (72 * x * q₁ ^ (2 * e₁ + 1 - f₁)) * q₁ ^ f₁ := h1
          _ = 72 * x * (q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁) := by ring
          _ = 72 * x * Q := by rw [h2]
      have h72 : (72 : ℝ) < K0 ^ 2 := by nlinarith
      calc ((q₁ : ℝ) ^ f₁) ^ 3 < (72 : ℝ) * (x : ℝ) * (Q : ℝ) := by exact_mod_cast hnat
        _ < K0 ^ 2 * K0 ^ 22 * (Q : ℝ) := by gcongr
        _ = K0 ^ 24 * (Q : ℝ) := by ring
    have hQ_red : (Q : ℝ) ^ 954 < K0 ^ 246657 := by
      have h1 : (Q : ℝ) ^ 954 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) <
          K0 ^ 246657 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) := by
        calc (Q : ℝ) ^ 954 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880)
            = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 960) ^ 3 := by
                rw [mul_pow, mul_pow, pow_mul_eq_b5 (by decide : 960 * 3 = 2880),
                  pow_mul_eq_b5 (by decide : 960 * 3 = 2880),
                  ← mul_assoc, pow_add_eq_b5 (by decide : 954 + 1926 = 2880)]
          _ < (K0 ^ 78355 * (Q : ℝ) ^ 481 * ((q₁ : ℝ) ^ f₁) ^ 1443) ^ 3 :=
              pow_lt_pow_left₀ hABC_sq (by positivity) (by decide)
          _ = K0 ^ 235065 * (Q : ℝ) ^ 1443 * (((q₁ : ℝ) ^ f₁) ^ 3) ^ 483 *
              ((q₁ : ℝ) ^ f₁) ^ 2880 := by
              rw [mul_pow, mul_pow,
                pow_mul_eq_b5 (by decide : 78355 * 3 = 235065),
                pow_mul_eq_b5 (by decide : 481 * 3 = 1443),
                pow_mul_eq_b5 (by decide : 1443 * 3 = 4329),
                ← pow_add_eq_b5 (by decide : 1449 + 2880 = 4329) (x := (q₁ : ℝ) ^ f₁),
                ← pow_mul_eq_b5 (by decide : 3 * 483 = 1449) (x := (q₁ : ℝ) ^ f₁),
                er1_alg3_b5c]
          _ < K0 ^ 235065 * (Q : ℝ) ^ 1443 * (K0 ^ 24 * (Q : ℝ)) ^ 483 *
              ((q₁ : ℝ) ^ f₁) ^ 2880 := by gcongr
          _ = K0 ^ 246657 * ((Q : ℝ) ^ 1926 * ((q₁ : ℝ) ^ f₁) ^ 2880) := by
              rw [mul_pow, pow_mul_eq_b5 (by decide : 24 * 483 = 11592), er1_alg4_b5c,
                pow_add_eq_b5 (by decide : 235065 + 11592 = 246657),
                pow_add_eq_b5 (by decide : 1443 + 483 = 1926)]
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hQ_lt : (Q : ℝ) < K0 ^ 259 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    have h3K : (3 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 259 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 259 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 271 := by rw [← pow_succ', pow_add_eq_b5 (by decide : 260 + 11 = 271)]

/-! ### Branche `e_r = 2` : `(radical P.index : ℝ) < K(1/480)^317` -/

private theorem er2_alg1_b5c (a b c : ℝ) : a * (b * c) = a * b * c := by ring

private theorem er2_alg2_b5c (k1 k2 k3 r1 r2 y : ℝ) :
    k1 * k2 * (k3 * (r1 * r2) * y) = ((k1 * k2 * k3) * r1 * y) * r2 := by ring

private theorem er2_alg3_b5c (k q y1 y2 y3 : ℝ) :
    k * (q * y1) * (y2 * y3) = (k * (y1 * y2)) * (q * y3) := by ring

private theorem b5_er_eq_two_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (_hq₁_ge5 : 5 ≤ q₁) (hr_p : r.Prime) (hr_ge5 : 5 ≤ r) (hr_ne_q1 : r ≠ q₁)
    (_he₁ : 1 ≤ e₁) (_hf₁_le : f₁ ≤ 2 * e₁)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ 4) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (htrich : q₁ ^ (2 * e₁ + 1) <
        6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) -
          (q₁ - 1) * 3 ^ d₂ + 1) ∨
      q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
      (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 4 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 317 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have h3K : (3 : ℝ) < K0 := by linarith
  have hf₂0 : f₂ = 0 := by
    by_contra hne0
    have hphi5 : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [sigma_one_prime_pow hr_p]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have h3_dvd : 3 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
      rw [← hphi5, hσr]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
    have hr_ndvd3 : ¬ 3 ∣ r := fun h3 ↦ by
      have hr3 := (hr_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)
      omega
    exact not_three_dvd_phi5_b5 r hr_ndvd3 h3_dvd
  rw [hf₂0, pow_zero, mul_one] at hσr
  rcases htrich with hEarly | hBranch
  · have hQ_lt : (Q : ℝ) < K0 ^ 90 := by
      have h1 : Q < 36 * x ^ 4 := by
        have hM1 : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ x ^ 2 * (3 * x ^ 2 + 1) := by
          have : x ≤ x ^ 2 * (3 * x ^ 2 + 1) := by nlinarith
          omega
        have hM : x ^ 2 * (3 * x ^ 2 + 1) - x + 1 ≤ 6 * x ^ 4 := by nlinarith
        omega
      have h36 : (36 : ℝ) < K0 ^ 2 := by nlinarith
      calc (Q : ℝ) < 36 * (x : ℝ) ^ 4 := by dsimp only [Q]; exact_mod_cast h1
        _ < K0 ^ 2 * (K0 ^ 22) ^ 4 := by gcongr
        _ = K0 ^ 90 := by ring
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 90 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 90 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 102 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  have hgeom_r : 1 + (r - 1) * q₀ * q₁ ^ f₁ = r ^ 5 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr_p 4
    rw [hσr, show (4 + 1 : ℕ) = 5 by decide] at h
    linarith [mul_assoc (r - 1) q₀ (q₁ ^ f₁)]
  have hne_W : (r - 1) * q₁ ^ f₁ ≠ x := by
    intro heq
    have h1 : r ^ 5 = Q := by
      have h2 : (r - 1) * q₁ ^ f₁ * q₀ = x * q₀ := congrArg (· * q₀) heq
      have h3 : (r - 1) * q₀ * q₁ ^ f₁ = (r - 1) * q₁ ^ f₁ * q₀ := by ring
      linarith
    have hr_dvd_Q : r ∣ q₁ ^ (2 * e₁ + 1) := by
      dsimp only [Q] at h1; rw [← h1]; exact dvd_pow_self r (by decide)
    exact hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r (hr_p.dvd_of_dvd_pow hr_dvd_Q)).resolve_left hr_p.ne_one)
  by_cases hsmallW : (r - 1) * q₁ ^ f₁ < x
  · have hr_le : r ≤ x := by
      have : r - 1 < x := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hq₁_p.pos f₁)) hsmallW
      omega
    have hq0_lt : q₀ < 2 * x ^ 4 := by
      have h1 : q₀ ≤ q₀ * q₁ ^ f₁ := Nat.le_mul_of_pos_right _ (pow_pos hq₁_p.pos f₁)
      have h2 := sigma_prime_pow_lt_two_pow_b5 hr_p (e := 4)
      rw [hσr] at h2
      have h3 : r ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left hr_le 4
      omega
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * (K0 * (K0 ^ 22) ^ 4) * K0 ^ 11 := by
          have hq0r : (q₀ : ℝ) < K0 * (K0 ^ 22) ^ 4 := by
            have h2K : (2 : ℝ) < K0 := by linarith
            calc (q₀ : ℝ) < 2 * (x : ℝ) ^ 4 := by exact_mod_cast hq0_lt
              _ < K0 * (K0 ^ 22) ^ 4 := by gcongr
          gcongr
      _ = K0 ^ 101 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  have hW_pos : 0 < (r - 1) * q₁ ^ f₁ - x := by omega
  set A_g := (r - 1) * q₁ ^ (2 * e₁ + 1 + f₁)
  set B_g := x * r ^ 5
  set W_g := (r - 1) * q₁ ^ f₁ - x
  have hABC_eq : B_g + W_g = A_g := by
    have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
    dsimp only [A_g, B_g, W_g]; rw [hqpow]
    zify [show x ≤ (r - 1) * q₁ ^ f₁ by omega] at hxq0 hgeom_r ⊢
    nlinarith
  have hG_le : Nat.gcd B_g W_g ≤ x := by
    set G := Nat.gcd B_g W_g
    have hGB : G ∣ x * r ^ 5 := Nat.gcd_dvd_left B_g W_g
    have hGA' : G ∣ A_g := by
      rw [← hABC_eq]; exact dvd_add hGB (Nat.gcd_dvd_right B_g W_g)
    have hGA : G ∣ (r - 1) * q₁ ^ (2 * e₁ + 1 + f₁) := hGA'
    have hcop_rA : Nat.Coprime r ((r - 1) * q₁ ^ (2 * e₁ + 1 + f₁)) := by
      apply Nat.Coprime.mul_right
      · exact (hr_p.coprime_iff_not_dvd.mpr fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega))
      · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
          hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
    have hcop_rG : Nat.Coprime (r ^ 5) G :=
      Nat.Coprime.pow_left 5 (Nat.Coprime.coprime_dvd_right hGA hcop_rA)
    exact Nat.le_of_dvd (by omega) (hcop_rG.symm.dvd_of_dvd_mul_right hGB)
  have hrad : radical (B_g * W_g * A_g) ≤ x * q₁ * r ^ 3 * q₁ ^ f₁ := by
    have hq1_pos : 0 < q₁ := hq₁_p.pos
    have hrm1_pos : 0 < r - 1 := by omega
    have h1 : radical (B_g * W_g * A_g) ≤ x * q₁ * r * (r - 1) * W_g := by
      apply radical_le_of_prime_dvd_b5 (by positivity)
      intro w hw hd
      rcases hw.dvd_mul.mp hd with h12 | h3
      · rcases hw.dvd_mul.mp h12 with hB | hW
        · rcases hw.dvd_mul.mp hB with hxw | hrw
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxw q₁) r) _) _
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _) _
        · exact dvd_mul_of_dvd_right hW _
      · rcases hw.dvd_mul.mp h3 with hr1 | hq
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1 _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hq) x) r) _) _
    have hW_le : W_g ≤ r * q₁ ^ f₁ := by
      dsimp only [W_g]
      calc (r - 1) * q₁ ^ f₁ - x ≤ (r - 1) * q₁ ^ f₁ := Nat.sub_le _ _
        _ ≤ r * q₁ ^ f₁ := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
    calc radical (B_g * W_g * A_g) ≤ x * q₁ * r * (r - 1) * W_g := h1
      _ ≤ x * q₁ * r * r * W_g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le r 1))
      _ ≤ x * q₁ * r * r * (r * q₁ ^ f₁) := Nat.mul_le_mul_left _ hW_le
      _ = x * q₁ * r ^ 3 * q₁ ^ f₁ := by ring
  have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hABC_eq hrad
  have hrQ_le : (r : ℝ) * (Q : ℝ) * (q₁ : ℝ) ^ f₁ ≤ 2 * (A_g : ℝ) := by
    have hnat : r * Q * q₁ ^ f₁ ≤ 2 * A_g := by
      dsimp only [A_g]; rw [pow_add]
      have : r ≤ 2 * (r - 1) := by omega
      calc r * Q * q₁ ^ f₁ = r * (Q * q₁ ^ f₁) := by ring
        _ ≤ 2 * (r - 1) * (Q * q₁ ^ f₁) := Nat.mul_le_mul_right _ this
        _ = 2 * ((r - 1) * (Q * q₁ ^ f₁)) := by ring
    exact_mod_cast hnat
  have h2x_lt : (2 : ℝ) * (x : ℝ) < K0 ^ 23 := by
    calc (2 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
      _ = K0 ^ 23 := by ring
  have hxq1_lt : (x : ℝ) * (q₁ : ℝ) < K0 ^ 33 := by
    calc (x : ℝ) * (q₁ : ℝ) < K0 ^ 22 * K0 ^ 11 := by gcongr
      _ = K0 ^ 33 := by ring
  have hr4_lt : (r : ℝ) ^ 4 < (Q : ℝ) * (q₁ : ℝ) ^ f₁ := by
    have hnat : r ^ 4 < Q * q₁ ^ f₁ := by
      have h1 := prime_pow_lt_sigma_b5 hr_p (show 1 ≤ 4 by decide)
      rw [hσr] at h1
      exact lt_trans h1 (Nat.mul_lt_mul_of_pos_right hq0_lt_Q (pow_pos hq₁_p.pos f₁))
    exact_mod_cast hnat
  have hq1_pos : 0 < q₁ := hq₁_p.pos
  have hr_pos : 0 < r := hr_p.pos
  have hcore : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 <
      K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481 := by
    set R0 := ((x * q₁ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)
    have hstep : ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (r : ℝ) ^ 480 <
        (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) * (r : ℝ) ^ 480 := by
      calc ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 * (r : ℝ) ^ 480
          = ((r : ℝ) * (Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480 := by
              rw [mul_comm (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480), ← mul_pow, ← mul_assoc (r : ℝ)]
        _ ≤ (2 * (A_g : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hrQ_le 480
        _ = 2 ^ 480 * (A_g : ℝ) ^ 480 := mul_pow _ _ _
        _ < 2 ^ 480 * ((Nat.gcd B_g W_g : ℝ) ^ 480 * K0 ^ 480 * R0 ^ 481) :=
            mul_lt_mul_of_pos_left habc (by positivity)
        _ ≤ 2 ^ 480 * ((x : ℝ) ^ 480 * K0 ^ 480 * R0 ^ 481) := by
            have hGr : (Nat.gcd B_g W_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
            gcongr
        _ = (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * R0 ^ 481 := by
            rw [← mul_assoc (2 ^ 480), ← mul_assoc (2 ^ 480), ← mul_pow 2 (x : ℝ) 480]
        _ < (K0 ^ 23) ^ 480 * K0 ^ 480 * R0 ^ 481 := by
            have hlt1 : (2 * (x : ℝ)) ^ 480 < (K0 ^ 23) ^ 480 :=
              pow_lt_pow_left₀ h2x_lt (by positivity) (by decide)
            have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
            gcongr
        _ ≤ (K0 ^ 23) ^ 480 * K0 ^ 480 *
            (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 := by
            have hR0_le : R0 ≤ K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁ := by
              dsimp only [R0]; push_cast; gcongr
            have hlt2 : R0 ^ 481 ≤ (K0 ^ 33 * (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁) ^ 481 :=
              pow_le_pow_left₀ (by dsimp only [R0]; positivity) hR0_le 481
            gcongr
        _ = (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) * (r : ℝ) ^ 480 := by
            rw [pow_mul_eq_b5 (by decide : 23 * 480 = 11040), mul_pow, mul_pow,
              pow_mul_eq_b5 (by decide : 33 * 481 = 15873),
              pow_mul_eq_b5 (by decide : 3 * 481 = 1443),
              ← pow_add_eq_b5 (by decide : 963 + 480 = 1443) (x := (r : ℝ)),
              er2_alg2_b5c, pow_add_eq_b5 (by decide : 11040 + 480 = 11520),
              pow_add_eq_b5 (by decide : 11520 + 15873 = 27393)]
    exact lt_of_mul_lt_mul_right hstep (by positivity)
  have hQ_vs_Y : (Q : ℝ) ^ 957 < K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967 := by
    have h1 : (Q : ℝ) ^ 957 * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) <
        (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) := by
      calc (Q : ℝ) ^ 957 * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920)
          = (((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 480) ^ 4 := by
              rw [mul_pow, mul_pow, pow_mul_eq_b5 (by decide : 480 * 4 = 1920),
                pow_mul_eq_b5 (by decide : 480 * 4 = 1920), ← mul_assoc,
                pow_add_eq_b5 (by decide : 957 + 963 = 1920)]
        _ < (K0 ^ 27393 * (r : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 481) ^ 4 :=
            pow_lt_pow_left₀ hcore (by positivity) (by decide)
        _ = K0 ^ 109572 * ((r : ℝ) ^ 4) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1924 := by
            rw [mul_pow, mul_pow, pow_mul_eq_b5 (by decide : 27393 * 4 = 109572),
              ← pow_mul (r : ℝ) 963 4, mul_comm 963 4, pow_mul,
              pow_mul_eq_b5 (by decide : 481 * 4 = 1924)]
        _ < K0 ^ 109572 * ((Q : ℝ) * (q₁ : ℝ) ^ f₁) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1924 := by gcongr
        _ = (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) * ((Q : ℝ) ^ 963 * ((q₁ : ℝ) ^ f₁) ^ 1920) := by
            rw [mul_pow,
              ← pow_add_eq_b5 (by decide : 4 + 1920 = 1924) (x := (q₁ : ℝ) ^ f₁),
              er2_alg3_b5c, pow_add_eq_b5 (by decide : 963 + 4 = 967)]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  rcases hBranch with hY_small | hY5_bound
  · have hYf_lt : (q₁ : ℝ) ^ f₁ < K0 ^ 23 := by
      have h6 : (6 : ℝ) < K0 := by linarith
      calc (q₁ : ℝ) ^ f₁ < (6 : ℝ) * (x : ℝ) := by exact_mod_cast hY_small
        _ < K0 * K0 ^ 22 := by gcongr
        _ = K0 ^ 23 := by ring
    have hQ_red : (Q : ℝ) ^ 957 < K0 ^ 131813 := by
      calc (Q : ℝ) ^ 957 < K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967 := hQ_vs_Y
        _ < K0 ^ 109572 * (K0 ^ 23) ^ 967 := by gcongr
        _ = K0 ^ 131813 := by
            rw [pow_mul_eq_b5 (by decide : 23 * 967 = 22241),
              pow_add_eq_b5 (by decide : 109572 + 22241 = 131813)]
    have hQ_lt : (Q : ℝ) < K0 ^ 138 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 138 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 138 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 150 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  · have hY5_lt : ((q₁ : ℝ) ^ f₁) ^ 5 < K0 ^ 26 * (Q : ℝ) ^ 3 := by
      have hnat : (q₁ ^ f₁) ^ 5 < 2592 * x * Q ^ 3 := by
        have h1 : (q₁ ^ f₁) ^ 2 * (q₁ ^ f₁) ^ 3 <
            (2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) * (q₁ ^ f₁) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right (by simpa using hY5_bound)
            (pow_pos (pow_pos hq₁_p.pos f₁) 3)
        have h2 : q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁ = Q := by
          dsimp only [Q]; rw [← pow_add, show 2 * e₁ + 1 - f₁ + f₁ = 2 * e₁ + 1 by omega]
        calc (q₁ ^ f₁) ^ 5 = (q₁ ^ f₁) ^ 2 * (q₁ ^ f₁) ^ 3 := by ring
          _ < (2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3) * (q₁ ^ f₁) ^ 3 := h1
          _ = 2592 * x * (q₁ ^ (2 * e₁ + 1 - f₁) * q₁ ^ f₁) ^ 3 := by rw [mul_pow]; ring
          _ = 2592 * x * Q ^ 3 := by rw [h2]
      have h2592 : (2592 : ℝ) < K0 ^ 4 := by
        have : (10 : ℝ) ^ 4 < K0 ^ 4 := pow_lt_pow_left₀ hK10 (by norm_num) (by decide)
        linarith
      calc ((q₁ : ℝ) ^ f₁) ^ 5 < (2592 : ℝ) * (x : ℝ) * (Q : ℝ) ^ 3 := by exact_mod_cast hnat
        _ < K0 ^ 4 * K0 ^ 22 * (Q : ℝ) ^ 3 := by gcongr
        _ = K0 ^ 26 * (Q : ℝ) ^ 3 := by ring
    have hQ_red : (Q : ℝ) ^ 1884 < K0 ^ 573002 := by
      have h1 : (Q : ℝ) ^ 1884 * (Q : ℝ) ^ 2901 < K0 ^ 573002 * (Q : ℝ) ^ 2901 := by
        calc (Q : ℝ) ^ 1884 * (Q : ℝ) ^ 2901
            = ((Q : ℝ) ^ 957) ^ 5 := by
                rw [pow_add_eq_b5 (by decide : 1884 + 2901 = 4785),
                  pow_mul_eq_b5 (by decide : 957 * 5 = 4785)]
          _ < (K0 ^ 109572 * ((q₁ : ℝ) ^ f₁) ^ 967) ^ 5 :=
              pow_lt_pow_left₀ hQ_vs_Y (by positivity) (by decide)
          _ = K0 ^ 547860 * (((q₁ : ℝ) ^ f₁) ^ 5) ^ 967 := by
              rw [mul_pow, pow_mul_eq_b5 (by decide : 109572 * 5 = 547860),
                ← pow_mul ((q₁ : ℝ) ^ f₁) 967 5, mul_comm 967 5, pow_mul]
          _ < K0 ^ 547860 * (K0 ^ 26 * (Q : ℝ) ^ 3) ^ 967 := by gcongr
          _ = K0 ^ 573002 * (Q : ℝ) ^ 2901 := by
              rw [mul_pow, pow_mul_eq_b5 (by decide : 26 * 967 = 25142),
                pow_mul_eq_b5 (by decide : 3 * 967 = 2901), ← mul_assoc,
                pow_add_eq_b5 (by decide : 547860 + 25142 = 573002)]
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hQ_lt : (Q : ℝ) < K0 ^ 305 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * K0 ^ 305 * K0 ^ 11 := by
          have : (q₀ : ℝ) < K0 ^ 305 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
          gcongr
      _ = K0 ^ 317 := by rw [← pow_succ', pow_add_eq_b5 (by decide : 306 + 11 = 317)]

/-! ### Branche `e_r ≥ 3` : `(radical P.index : ℝ) < K(1/480)^256` -/

private theorem er3_alg2_b5c
    (k1 k2 k3 f1 f2 r1 r2 y1 y2 : ℝ) :
    k1 * k2 * (k3 * (f1 * f2) * (r1 * r2) * (y1 * y2)) =
      (k1 * k2 * k3 * f1 * y1 * r1) * (r2 * f2 * y2) := by ring

private theorem er3_alg3_b5c (k1 k2 k3 k4 q1 r1 s : ℝ) :
    (k1 * k2 * k3 * k4 * q1 * r1) * s = ((k1 * k2 * k3 * k4) * r1 * q1) * s := by ring

private theorem b5_er_ge_three_n480_b5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ r e₁ er d₂ f₁ f₂ : ℕ}
    (hq₁_p : q₁.Prime) (_hq₁_ge5 : 5 ≤ q₁) (hr_p : r.Prime) (hr_ge5 : 5 ≤ r) (hr_ne_q1 : r ≠ q₁)
    (hr_ne3 : r ≠ 3) (_he₁ : 1 ≤ e₁) (her3 : 3 ≤ er)
    (hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂)
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂)
    (hσr_lt_q02 : σ 1 (r ^ (2 * er)) < q₀ ^ 2)
    (hq₁_lt : (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11)
    (h3f₂_lt : ((3 ^ f₂ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11) :
    ((3 * q₀ * q₁ : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 256 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  set x := (q₁ - 1) * 3 ^ d₂
  set Q := q₁ ^ (2 * e₁ + 1)
  have hx_ge4 : 4 ≤ x := by
    have : 1 ≤ 3 ^ d₂ := Nat.one_le_pow _ _ (by decide)
    have : 4 ≤ q₁ - 1 := by omega
    calc 4 = 4 * 1 := (mul_one 4).symm
      _ ≤ (q₁ - 1) * 3 ^ d₂ := Nat.mul_le_mul ‹_› ‹_›
  have hx_lt : (x : ℝ) < K0 ^ 22 := by
    have hnat : x < q₁ * 3 ^ d₂ := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    calc (x : ℝ) < (q₁ : ℝ) * ((3 ^ d₂ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ < K0 ^ 11 * K0 ^ 11 := by gcongr
      _ = K0 ^ 22 := by ring
  have hxq0 : x * q₀ + 1 = Q := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    rw [hσq1] at h; dsimp only [x, Q]; linarith
  have hq0_lt_Q : q₀ < Q := by nlinarith
  have hgeom_r : 1 + (r - 1) * q₀ * q₁ ^ f₁ * 3 ^ f₂ = r ^ (2 * er + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr_p (2 * er)
    rw [hσr] at h
    linarith [mul_assoc (r - 1) q₀ (q₁ ^ f₁), mul_assoc ((r - 1) * q₀) (q₁ ^ f₁) (3 ^ f₂)]
  have hqf1_lt_Q : q₁ ^ f₁ < Q := by
    have h1 : q₀ * q₁ ^ f₁ < q₀ ^ 2 := by
      calc q₀ * q₁ ^ f₁ ≤ q₀ * q₁ ^ f₁ * 3 ^ f₂ := Nat.le_mul_of_pos_right _ (by positivity)
        _ = σ 1 (r ^ (2 * er)) := hσr.symm
        _ < q₀ ^ 2 := hσr_lt_q02
    have hq0_pos : 0 < q₀ := by
      have := sigma_pp_pos_b5 hq₁_p (2 * e₁); rw [hσq1] at this; exact Nat.pos_of_mul_pos_right this
    have h2 : q₁ ^ f₁ < q₀ := Nat.lt_of_mul_lt_mul_left (by simpa [sq] using h1)
    omega
  have hr3_lt_Q : r ^ 3 < Q := by
    have h1 : (r ^ 3) ^ 2 < q₀ ^ 2 := by
      have h2 : r ^ 6 ≤ r ^ (2 * er) := Nat.pow_le_pow_right hr_p.pos (by omega)
      have h3 := prime_pow_lt_sigma_b5 hr_p (show 1 ≤ 2 * er by omega)
      have hsq : (r ^ 3) ^ 2 = r ^ 6 := by ring
      rw [hsq]
      exact lt_trans (lt_of_le_of_lt h2 h3) hσr_lt_q02
    have hr3_lt_q0 : r ^ 3 < q₀ := by nlinarith
    omega
  set A_g := (r - 1) * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁)
  set B_g := x * r ^ (2 * er + 1)
  have hne_W : (r - 1) * 3 ^ f₂ * q₁ ^ f₁ ≠ x := by
    intro heq
    have h1 : r ^ (2 * er + 1) = Q := by
      have h2 : (r - 1) * 3 ^ f₂ * q₁ ^ f₁ * q₀ = x * q₀ := congrArg (· * q₀) heq
      calc r ^ (2 * er + 1)
          = 1 + (r - 1) * q₀ * q₁ ^ f₁ * 3 ^ f₂ := hgeom_r.symm
        _ = 1 + (r - 1) * 3 ^ f₂ * q₁ ^ f₁ * q₀ := by ring
        _ = 1 + x * q₀ := by rw [h2]
        _ = Q := by rw [add_comm, hxq0]
    have hr_dvd_Q : r ∣ q₁ ^ (2 * e₁ + 1) := by
      dsimp only [Q] at h1; rw [← h1]; exact dvd_pow_self r (by omega)
    exact hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r (hr_p.dvd_of_dvd_pow hr_dvd_Q)).resolve_left hr_p.ne_one)
  have hG_le : Nat.gcd A_g B_g ≤ x := by
    set G := Nat.gcd A_g B_g
    have hGA : G ∣ (r - 1) * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁) := Nat.gcd_dvd_left A_g B_g
    have hGB : G ∣ x * r ^ (2 * er + 1) := Nat.gcd_dvd_right A_g B_g
    have hcop_rA : Nat.Coprime r ((r - 1) * 3 ^ f₂ * q₁ ^ (2 * e₁ + 1 + f₁)) := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.mul_right
        · exact hr_p.coprime_iff_not_dvd.mpr fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
            hr_ne3 ((Nat.prime_three.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
      · exact Nat.Coprime.pow_right _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
          hr_ne_q1 ((hq₁_p.eq_one_or_self_of_dvd r hd).resolve_left hr_p.ne_one))
    have hcop_rG : Nat.Coprime (r ^ (2 * er + 1)) G :=
      Nat.Coprime.pow_left _ (Nat.Coprime.coprime_dvd_right hGA hcop_rA)
    exact Nat.le_of_dvd (by omega) (hcop_rG.symm.dvd_of_dvd_mul_right hGB)
  have hq1_pos : 0 < q₁ := hq₁_p.pos
  have hr_pos : 0 < r := hr_p.pos
  have hrm1_pos : 0 < r - 1 := by omega
  have hABC_both : (A_g : ℝ) ^ 480 < (x : ℝ) ^ 480 * K0 ^ 480 *
      (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by
    have hdiff : (A_g : ℤ) - (B_g : ℤ) = (((r - 1) * 3 ^ f₂ * q₁ ^ f₁ : ℕ) : ℤ) - (x : ℤ) := by
      have hqpow : q₁ ^ (2 * e₁ + 1 + f₁) = Q * q₁ ^ f₁ := pow_add q₁ _ _
      dsimp only [A_g, B_g]; rw [hqpow]
      push_cast
      have hxq0z : (x : ℤ) * (q₀ : ℤ) + 1 = (Q : ℤ) := by exact_mod_cast hxq0
      have hgrz : (1 : ℤ) + ((r - 1 : ℕ) : ℤ) * (q₀ : ℤ) * (q₁ : ℤ) ^ f₁ * (3 : ℤ) ^ f₂ =
          (r : ℤ) ^ (2 * er + 1) := by exact_mod_cast hgeom_r
      calc ((r - 1 : ℕ) : ℤ) * (3 : ℤ) ^ f₂ * ((Q : ℤ) * (q₁ : ℤ) ^ f₁) -
            (x : ℤ) * (r : ℤ) ^ (2 * er + 1)
          = ((r - 1 : ℕ) : ℤ) * (3 : ℤ) ^ f₂ * (((x : ℤ) * (q₀ : ℤ) + 1) * (q₁ : ℤ) ^ f₁) -
              (x : ℤ) * (1 + ((r - 1 : ℕ) : ℤ) * (q₀ : ℤ) * (q₁ : ℤ) ^ f₁ * (3 : ℤ) ^ f₂) := by
              rw [hxq0z, hgrz]
        _ = ((r - 1 : ℕ) : ℤ) * (3 : ℤ) ^ f₂ * (q₁ : ℤ) ^ f₁ - (x : ℤ) := by ring
    have hrad_uni : ∀ W : ℕ, 0 < W → W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ →
        radical (A_g * B_g * W) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
      intro W hW_pos hW_le
      have h1 : radical (A_g * B_g * W) ≤ 3 * x * q₁ * r * (r - 1) * W := by
        apply radical_le_of_prime_dvd_b5 (by positivity)
        intro w hw hd
        rcases hw.dvd_mul.mp hd with h12 | hW
        · rcases hw.dvd_mul.mp h12 with hA | hB
          · rcases hw.dvd_mul.mp hA with hA1 | hq
            · rcases hw.dvd_mul.mp hA1 with hr1 | h3f
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1 _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hw.dvd_of_dvd_pow h3f) _) _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hq) _) _) _) _
          · rcases hw.dvd_mul.mp hB with hxw | hrw
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxw 3) _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (hw.dvd_of_dvd_pow hrw) _) _) _
        · exact dvd_mul_of_dvd_right hW _
      calc radical (A_g * B_g * W) ≤ 3 * x * q₁ * r * (r - 1) * W := h1
        _ ≤ 3 * x * q₁ * r * r * W :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le r 1))
        _ ≤ 3 * x * q₁ * r * r * (x * r * 3 ^ f₂ * q₁ ^ f₁) := Nat.mul_le_mul_left _ hW_le
        _ = 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by ring
    rcases lt_or_gt_of_ne hne_W with hlt | hgt
    · set W := x - (r - 1) * 3 ^ f₂ * q₁ ^ f₁
      have hW_pos : 0 < W := by omega
      have hEq : A_g + W = B_g := by
        have hdz : (W : ℤ) = (x : ℤ) - (((r - 1) * 3 ^ f₂ * q₁ ^ f₁ : ℕ) : ℤ) := by
          dsimp only [W]; zify [show (r - 1) * 3 ^ f₂ * q₁ ^ f₁ ≤ x by omega]
        have hEqz : (A_g : ℤ) + (W : ℤ) = (B_g : ℤ) := by linarith
        exact_mod_cast hEqz
      have hW_le : W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ := by
        calc W ≤ x := Nat.sub_le _ _
          _ ≤ x * (r * 3 ^ f₂ * q₁ ^ f₁) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = x * r * 3 ^ f₂ * q₁ ^ f₁ := by ring
      have hrad : radical (A_g * W * B_g) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
        rw [show A_g * W * B_g = A_g * B_g * W by ring]; exact hrad_uni W hW_pos hW_le
      have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hEq hrad
      have hG_eq : Nat.gcd A_g W = Nat.gcd A_g B_g :=
        Nat.dvd_antisymm
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            (hEq ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
          (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
            ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (hEq.symm ▸ Nat.gcd_dvd_right _ _)))
      rw [hG_eq] at habc
      have hA_le_B : (A_g : ℝ) ≤ (B_g : ℝ) := by exact_mod_cast (show A_g ≤ B_g by omega)
      have hGr : (Nat.gcd A_g B_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
      calc (A_g : ℝ) ^ 480 ≤ (B_g : ℝ) ^ 480 := pow_le_pow_left₀ (by positivity) hA_le_B 480
        _ < (Nat.gcd A_g B_g : ℝ) ^ 480 * K0 ^ 480 *
            (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := habc
        _ ≤ (x : ℝ) ^ 480 * K0 ^ 480 *
            (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by gcongr
    · set W := (r - 1) * 3 ^ f₂ * q₁ ^ f₁ - x
      have hW_pos : 0 < W := by omega
      have hEq : B_g + W = A_g := by
        have hdz : (W : ℤ) = (((r - 1) * 3 ^ f₂ * q₁ ^ f₁ : ℕ) : ℤ) - (x : ℤ) := by
          dsimp only [W]; zify [show x ≤ (r - 1) * 3 ^ f₂ * q₁ ^ f₁ by omega]
        have hEqz : (B_g : ℤ) + (W : ℤ) = (A_g : ℤ) := by linarith
        exact_mod_cast hEqz
      have hW_le : W ≤ x * r * 3 ^ f₂ * q₁ ^ f₁ := by
        calc W ≤ (r - 1) * 3 ^ f₂ * q₁ ^ f₁ := Nat.sub_le _ _
          _ ≤ r * 3 ^ f₂ * q₁ ^ f₁ :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le r 1))
          _ ≤ x * (r * 3 ^ f₂ * q₁ ^ f₁) := Nat.le_mul_of_pos_left _ (by omega)
          _ = x * r * 3 ^ f₂ * q₁ ^ f₁ := by ring
      have hrad : radical (B_g * W * A_g) ≤ 3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ := by
        rw [show B_g * W * A_g = A_g * B_g * W by ring]; exact hrad_uni W hW_pos hW_le
      have habc := abc_480_gcd_b5 K hABC (by positivity) hW_pos hEq hrad
      have hG_eq : Nat.gcd B_g W = Nat.gcd A_g B_g :=
        Nat.dvd_antisymm
          (Nat.dvd_gcd (hEq ▸ dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (Nat.gcd_dvd_left _ _))
          (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
            ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (hEq.symm ▸ Nat.gcd_dvd_left _ _)))
      rw [hG_eq] at habc
      have hGr : (Nat.gcd A_g B_g : ℝ) ≤ (x : ℝ) := by exact_mod_cast hG_le
      calc (A_g : ℝ) ^ 480
          < (Nat.gcd A_g B_g : ℝ) ^ 480 * K0 ^ 480 *
              (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := habc
        _ ≤ (x : ℝ) ^ 480 * K0 ^ 480 *
            (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ)) ^ 481 := by gcongr
  have hA_ge : (r : ℝ) * ((3 ^ f₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ f₁ * (Q : ℝ) ≤ 2 * (A_g : ℝ) := by
    have hnat : r * 3 ^ f₂ * q₁ ^ f₁ * Q ≤ 2 * A_g := by
      dsimp only [A_g]; rw [pow_add]
      have : r ≤ 2 * (r - 1) := by omega
      calc r * 3 ^ f₂ * q₁ ^ f₁ * Q = r * (3 ^ f₂ * (Q * q₁ ^ f₁)) := by ring
        _ ≤ 2 * (r - 1) * (3 ^ f₂ * (Q * q₁ ^ f₁)) := Nat.mul_le_mul_right _ this
        _ = 2 * ((r - 1) * 3 ^ f₂ * (Q * q₁ ^ f₁)) := by ring
    exact_mod_cast hnat
  have h3K : (3 : ℝ) < K0 := by linarith
  have h2x_lt : (2 : ℝ) * (x : ℝ) < K0 ^ 23 := by
    calc (2 : ℝ) * (x : ℝ) < K0 * K0 ^ 22 := by gcongr; linarith
      _ = K0 ^ 23 := by ring
  have h3x2q1_lt : (3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ) < K0 ^ 56 := by
    calc (3 : ℝ) * (x : ℝ) ^ 2 * (q₁ : ℝ) < K0 * (K0 ^ 22) ^ 2 * K0 ^ 11 := by gcongr
      _ = K0 ^ 56 := by ring
  have hQ_step : (Q : ℝ) ^ 480 < K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ) := by
    set S := (r : ℝ) * ((3 ^ f₂ : ℕ) : ℝ) * (q₁ : ℝ) ^ f₁
    have hS_pos : 0 < S := by positivity
    set R0 := (((3 * x ^ 2 * q₁ * 3 ^ f₂ * r ^ 3 * q₁ ^ f₁ : ℕ) : ℝ))
    have hR0_eq : R0 = (3 * (x : ℝ) ^ 2 * (q₁ : ℝ)) * ((3 ^ f₂ : ℕ) : ℝ) *
        (r : ℝ) ^ 3 * (q₁ : ℝ) ^ f₁ := by dsimp only [R0]; push_cast; ring
    have hR0_pow : R0 ^ 481 = (3 * (x : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 *
        (((3 ^ f₂ : ℕ) : ℝ) * ((3 ^ f₂ : ℕ) : ℝ) ^ 480) *
        ((r : ℝ) ^ 963 * (r : ℝ) ^ 480) *
        ((q₁ : ℝ) ^ f₁ * ((q₁ : ℝ) ^ f₁) ^ 480) := by
      rw [hR0_eq, mul_pow, mul_pow, mul_pow,
        ← pow_succ' ((3 ^ f₂ : ℕ) : ℝ) 480,
        pow_mul_eq_b5 (by decide : 3 * 481 = 1443),
        ← pow_add_eq_b5 (by decide : 963 + 480 = 1443) (x := (r : ℝ)),
        ← pow_succ' ((q₁ : ℝ) ^ f₁) 480]
    have hS_pow : S ^ 480 = (r : ℝ) ^ 480 * ((3 ^ f₂ : ℕ) : ℝ) ^ 480 * ((q₁ : ℝ) ^ f₁) ^ 480 := by
      dsimp only [S]; rw [mul_pow, mul_pow]
    have h1 : (Q : ℝ) ^ 480 * S ^ 480 < (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) * S ^ 480 := by
      calc (Q : ℝ) ^ 480 * S ^ 480
          = (S * (Q : ℝ)) ^ 480 := by rw [← mul_pow, mul_comm (Q : ℝ) S]
        _ ≤ (2 * (A_g : ℝ)) ^ 480 := pow_le_pow_left₀ (by positivity) hA_ge 480
        _ = 2 ^ 480 * (A_g : ℝ) ^ 480 := mul_pow _ _ _
        _ < 2 ^ 480 * ((x : ℝ) ^ 480 * K0 ^ 480 * R0 ^ 481) :=
            mul_lt_mul_of_pos_left hABC_both (by positivity)
        _ = (2 * (x : ℝ)) ^ 480 * K0 ^ 480 * R0 ^ 481 := by
            rw [← mul_assoc (2 ^ 480), ← mul_assoc (2 ^ 480), ← mul_pow 2 (x : ℝ) 480]
        _ = ((2 * (x : ℝ)) ^ 480 * K0 ^ 480 * (3 * (x : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 *
              ((3 ^ f₂ : ℕ) : ℝ) * ((q₁ : ℝ) ^ f₁) * (r : ℝ) ^ 963) * S ^ 480 := by
            rw [hR0_pow, hS_pow]; exact er3_alg2_b5c _ _ _ _ _ _ _ _ _
        _ < ((K0 ^ 23) ^ 480 * K0 ^ 480 * (K0 ^ 56) ^ 481 *
              K0 ^ 11 * (Q : ℝ) * (r : ℝ) ^ 963) * S ^ 480 := by
            have hqf1r : (q₁ : ℝ) ^ f₁ < (Q : ℝ) := by exact_mod_cast hqf1_lt_Q
            have h1' : (2 * (x : ℝ)) ^ 480 < (K0 ^ 23) ^ 480 :=
              pow_lt_pow_left₀ h2x_lt (by positivity) (by decide)
            have h2' : (3 * (x : ℝ) ^ 2 * (q₁ : ℝ)) ^ 481 < (K0 ^ 56) ^ 481 :=
              pow_lt_pow_left₀ h3x2q1_lt (by positivity) (by decide)
            gcongr
        _ = (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) * S ^ 480 := by
            rw [pow_mul_eq_b5 (by decide : 23 * 480 = 11040),
              pow_mul_eq_b5 (by decide : 56 * 481 = 26936),
              er3_alg3_b5c,
              pow_add_eq_b5 (by decide : 11040 + 480 = 11520),
              pow_add_eq_b5 (by decide : 11520 + 26936 = 38456),
              pow_add_eq_b5 (by decide : 38456 + 11 = 38467)]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hQ_red : (Q : ℝ) ^ 474 < K0 ^ 115401 := by
    have hr3r : (r : ℝ) ^ 3 < (Q : ℝ) := by exact_mod_cast hr3_lt_Q
    have h1 : (Q : ℝ) ^ 474 * (Q : ℝ) ^ 966 < K0 ^ 115401 * (Q : ℝ) ^ 966 := by
      calc (Q : ℝ) ^ 474 * (Q : ℝ) ^ 966
          = (Q : ℝ) ^ 1440 := pow_add_eq_b5 (by decide : 474 + 966 = 1440)
        _ = ((Q : ℝ) ^ 480) ^ 3 := (pow_mul_eq_b5 (by decide : 480 * 3 = 1440)).symm
        _ < (K0 ^ 38467 * (r : ℝ) ^ 963 * (Q : ℝ)) ^ 3 :=
            pow_lt_pow_left₀ hQ_step (by positivity) (by decide)
        _ = K0 ^ 115401 * ((r : ℝ) ^ 3) ^ 963 * (Q : ℝ) ^ 3 := by
            rw [mul_pow, mul_pow, pow_mul_eq_b5 (by decide : 38467 * 3 = 115401),
              ← pow_mul (r : ℝ) 963 3, mul_comm 963 3, pow_mul]
        _ < K0 ^ 115401 * (Q : ℝ) ^ 963 * (Q : ℝ) ^ 3 := by gcongr
        _ = K0 ^ 115401 * (Q : ℝ) ^ 966 := by
            rw [mul_assoc, pow_add_eq_b5 (by decide : 963 + 3 = 966)]
    exact lt_of_mul_lt_mul_right h1 (by positivity)
  have hQ_lt : (Q : ℝ) < K0 ^ 244 := lt_pow_of_pow_lt_pow_b5 hK1 hQ_red (by decide)
  calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
    _ < K0 * K0 ^ 244 * K0 ^ 11 := by
        have : (q₀ : ℝ) < K0 ^ 244 := lt_trans (by exact_mod_cast hq0_lt_Q) hQ_lt
        gcongr
    _ = K0 ^ 256 := by rw [← pow_succ', pow_add_eq_b5 (by decide : 245 + 11 = 256)]

/-! ### Théorèmes Maîtres `T27` : Clôture `100 %` `B5` & `ω(P.index) = 3 ∧ e₀ = 1` (tous `g ≥ 1`) -/

/-- **Théorème Maître `B5`** : Fermeture `100 %` de la 5e scission résiduelle `B5`
(`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}`, `c₀ = 0`, `d₀ = 1`, `f₀ = 1`) sous `EffectiveABC` seul à
`N = 480` (`0 Poly = 0`) : `(radical P.index : ℝ) < K (1 / 480) ^ 317`. -/
theorem alpha_one_omega_three_e0_one_b5_complete_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hpf : P.index.primeFactors = {q₀, q₁, 3})
    (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
    (hq₀_mod3 : q₀ % 3 = 1)
    (hc0 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0)
    (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hf0 : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hrad_eq : radical P.index = 3 * q₀ * q₁ := by
    unfold radical
    rw [hpf, Finset.prod_insert (by simp [hne01, hne03]), Finset.prod_pair hne13]; ring
  rw [hrad_eq]
  have hr_exists : ∃ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1 := by
    have hne : ∃ r ∈ P.m.primeFactors \ P.index.primeFactors,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 0 :=
        Finset.sum_eq_zero hall
      omega
    obtain ⟨r, hr_mem, _⟩ := hne
    have hsum_le : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤
        ∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀ :=
      Finset.single_le_sum
        (f := fun w ↦ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀)
        (fun _ _ ↦ Nat.zero_le _) hr_mem
    rw [hf0] at hsum_le
    exact ⟨r, hr_mem, by omega⟩
  obtain ⟨r, hr_pure, hvr⟩ := hr_exists
  have hq1_e2 := b5_q1_and_three_pow_bounds_n480_abc K hABC hodd hperf P hα1 hq₀_m hp_dvd
    hpf hne01 hne03 hne13 hc0 hr_pure hf0 hvr
  have hq₁_lt : (q₁ : ℝ) < K0 ^ 11 := hq1_e2.1
  have h3e₂_lt : ((3 ^ (2 * P.m.factorization 3) : ℕ) : ℝ) < K0 ^ 11 := hq1_e2.2
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2),
      (m_pos_b5 P).ne'⟩
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_m) hm_n)
  have hq₁_ge5 : 5 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  set e₁ := P.m.factorization q₁
  have he₁_ge1 : 1 ≤ e₁ :=
    (hq₁_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₁_m)
  have hσq1_dvd : σ 1 (q₁ ^ (2 * e₁)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσq1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := sigma_pp_pos_b5 hq₁_p (2 * e₁)
  set d₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization 3
  have hσq1 : σ 1 (q₁ ^ (2 * e₁)) = q₀ * 3 ^ d₂ := by
    have hsub : (σ 1 (q₁ ^ (2 * e₁))).primeFactors ⊆ {q₀, q₁, 3} := by
      intro w hw; rw [← hpf]
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσq1_dvd,
          (index_pos_b5 P).ne'⟩
    have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσq1_pos hsub
    have hv1 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₁ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_b5 hq₁_p)
    rw [hd0, pow_one, hv1, pow_zero, mul_one] at h3; exact h3
  have hd₂_le : d₂ ≤ 2 * P.m.factorization 3 := by
    have h1 : d₂ ≤ P.index.factorization 3 :=
      (Nat.factorization_le_iff_dvd hσq1_pos.ne' (index_pos_b5 P).ne').mpr hσq1_dvd 3
    have h2 : P.index.factorization 3 ≤ (P.m ^ 2).factorization 3 :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have h3d₂_lt : ((3 ^ d₂ : ℕ) : ℝ) < K0 ^ 11 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hd₂_le) h3e₂_lt
  by_cases he₁1 : e₁ = 1
  · have hq0_lt : q₀ < 2 * q₁ ^ 2 := by
      have h1 : q₀ ≤ q₀ * 3 ^ d₂ := Nat.le_mul_of_pos_right _ (by positivity)
      have h2 := sigma_prime_pow_lt_two_pow_b5 hq₁_p (e := 2 * e₁)
      rw [hσq1, he₁1, mul_one] at h2
      exact lt_of_le_of_lt h1 h2
    have h3K : (3 : ℝ) < K0 := by linarith
    have h2K : (2 : ℝ) < K0 := by linarith
    calc ((3 * q₀ * q₁ : ℕ) : ℝ) = 3 * (q₀ : ℝ) * (q₁ : ℝ) := by push_cast; rfl
      _ < K0 * (K0 * (K0 ^ 11) ^ 2) * K0 ^ 11 := by
          have hq0r : (q₀ : ℝ) < K0 * (K0 ^ 11) ^ 2 := by
            calc (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt
              _ < K0 * (K0 ^ 11) ^ 2 := by gcongr
          gcongr
      _ = K0 ^ 35 := by ring
      _ ≤ K0 ^ 317 := pow_le_pow_right₀ hK1 (by decide)
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_not_d : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hr_odd : Odd r := odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
  have hr_ne_q0 : r ≠ q₀ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ne_q1 : r ≠ q₁ := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ne3 : r ≠ 3 := fun h ↦ hr_not_d (by rw [h, hpf]; simp)
  have hr_ge5 : 5 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
  set er := P.m.factorization r
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hσr_dvd : σ 1 (r ^ (2 * er)) ∣ P.index :=
    sigma_prime_pow_dvd_index_of_ne_q0_b5 P hα1 hq₀_m hp_dvd hr_m hr_ne_q0
  have hσr_pos : 0 < σ 1 (r ^ (2 * er)) := sigma_pp_pos_b5 hr_p (2 * er)
  set f₁ := (σ 1 (r ^ (2 * er))).factorization q₁
  set f₂ := (σ 1 (r ^ (2 * er))).factorization 3
  have hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
    have hsub : (σ 1 (r ^ (2 * er))).primeFactors ⊆ {q₀, q₁, 3} := by
      intro w hw; rw [← hpf]
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hw, dvd_trans (Nat.dvd_of_mem_primeFactors hw) hσr_dvd,
          (index_pos_b5 P).ne'⟩
    have h3 := sigma_eq_three_primes_b5 hne01 hne03 hne13 hσr_pos hsub
    rw [hvr, pow_one] at h3; exact h3
  have hf₂_le : f₂ ≤ 2 * P.m.factorization 3 := by
    have h1 : f₂ ≤ P.index.factorization 3 :=
      (Nat.factorization_le_iff_dvd hσr_pos.ne' (index_pos_b5 P).ne').mpr hσr_dvd 3
    have h2 : P.index.factorization 3 ≤ (P.m ^ 2).factorization 3 :=
      (Nat.factorization_le_iff_dvd (index_pos_b5 P).ne' (pow_ne_zero 2 (m_pos_b5 P).ne')).mpr hd_m2 3
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2; omega
  have h3f₂_lt : ((3 ^ f₂ : ℕ) : ℝ) < K0 ^ 11 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hf₂_le) h3e₂_lt
  have htrich_full := b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy hodd hperf P hα1 hq₀_m hp_dvd
    he0 hpf hne01 hne13 hq₀_mod3 hr_pure hσq1 hσr
  have hf₁_le := htrich_full.2.2.2.2.1
  have htrich_raw := htrich_full.2.2.2.2.2
  have hM2_le : ((q₁ - 1) * 3 ^ d₂) ^ 2 * (eulerGeneratorCofactor P q₀ + 1) - (q₁ - 1) * 3 ^ d₂ + 1 ≤
      ((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) - (q₁ - 1) * 3 ^ d₂ + 1 := by
    have : eulerGeneratorCofactor P q₀ + 1 ≤ 3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1 := by
      have := htrich_full.2.2.1; omega
    have := Nat.mul_le_mul_left (((q₁ - 1) * 3 ^ d₂) ^ 2) this
    omega
  by_cases her1 : er = 1
  · have hσr1 : σ 1 (r ^ 2) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
      rw [show (2 : ℕ) = 2 * er by omega]; exact hσr
    have htr1 : q₁ ^ (2 * e₁ + 1) <
          6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) -
            (q₁ - 1) * 3 ^ d₂ + 1) ∨
        q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
        (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 2 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 1 := by
      rcases htrich_raw with h1 | h2 | h3
      · exact Or.inl (lt_of_lt_of_le h1 (Nat.mul_le_mul_left 6 hM2_le))
      · exact Or.inr (Or.inl h2)
      · change (q₁ ^ f₁) ^ 2 <
            2 * 6 ^ (2 * er) * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ (2 * er - 1) at h3
        rw [her1, mul_one, show 2 * 1 - 1 = 1 by decide] at h3
        exact Or.inr (Or.inr h3)
    exact lt_of_lt_of_le
      (b5_er_eq_one_n480_b5 K hABC hq₁_p hq₁_ge5 hne13 hr_p hr_ge5 he₁_ge1 hf₁_le
        hσq1 hσr1 hq₁_lt h3d₂_lt htr1)
      (pow_le_pow_right₀ hK1 (by decide))
  · by_cases her2 : er = 2
    · have hσr2 : σ 1 (r ^ 4) = q₀ * q₁ ^ f₁ * 3 ^ f₂ := by
        rw [show (4 : ℕ) = 2 * er by omega]; exact hσr
      have htr2 : q₁ ^ (2 * e₁ + 1) <
            6 * (((q₁ - 1) * 3 ^ d₂) ^ 2 * (3 * ((q₁ - 1) * 3 ^ d₂) ^ 2 + 1) -
              (q₁ - 1) * 3 ^ d₂ + 1) ∨
          q₁ ^ f₁ < 6 * ((q₁ - 1) * 3 ^ d₂) ∨
          (q₁ ^ f₁) ^ 2 < 2 * 6 ^ 4 * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ 3 := by
        rcases htrich_raw with h1 | h2 | h3
        · exact Or.inl (lt_of_lt_of_le h1 (Nat.mul_le_mul_left 6 hM2_le))
        · exact Or.inr (Or.inl h2)
        · change (q₁ ^ f₁) ^ 2 <
              2 * 6 ^ (2 * er) * ((q₁ - 1) * 3 ^ d₂) * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ (2 * er - 1) at h3
          rw [her2, show 2 * 2 = 4 by decide, show 4 - 1 = 3 by decide] at h3
          exact Or.inr (Or.inr h3)
      exact b5_er_eq_two_n480_b5 K hABC hq₁_p hq₁_ge5 hr_p hr_ge5 hr_ne_q1 he₁_ge1 hf₁_le
        hσq1 hσr2 hq₁_lt h3d₂_lt htr2
    · have her3 : 3 ≤ er := by omega
      have hσr_lt_q02 : σ 1 (r ^ (2 * er)) < q₀ ^ 2 := by
        have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
        have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
        have hpg : eulerGeneratorCofactor P q₀ * P.p = q₀ ^ 2 + q₀ + 1 := by
          have h := hstruct.2.1
          rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
          linarith
        have hg_ge3 : 3 ≤ eulerGeneratorCofactor P q₀ := htrich_full.2.1
        have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
          have h := P.hsigma_p
          rw [hα1, sigma_one_prime_pow P.hp_prime] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
          linarith
        have h2v2_lt : 2 * P.v ^ 2 < q₀ ^ 2 := by
          have h2v_le : 2 * P.v ^ 2 ≤ P.p + 1 := by
            calc 2 * P.v ^ 2 = 2 * 1 * P.v ^ 2 := by ring
              _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 P.hs_pos)
              _ = P.p + 1 := hp1_eq.symm
          have h1 : 3 * (2 * P.v ^ 2) ≤ eulerGeneratorCofactor P q₀ * (P.p + 1) :=
            Nat.mul_le_mul hg_ge3 h2v_le
          have h2 : eulerGeneratorCofactor P q₀ * (P.p + 1) =
              q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ := by
            calc eulerGeneratorCofactor P q₀ * (P.p + 1)
                = eulerGeneratorCofactor P q₀ * P.p + eulerGeneratorCofactor P q₀ := by ring
              _ = q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ := by rw [hpg]
          have hg_le : eulerGeneratorCofactor P q₀ ≤ q₀ ^ 2 + q₀ + 1 := by
            calc eulerGeneratorCofactor P q₀ = eulerGeneratorCofactor P q₀ * 1 := (mul_one _).symm
              _ ≤ eulerGeneratorCofactor P q₀ * P.p := Nat.mul_le_mul_left _ P.hp_prime.pos
              _ = q₀ ^ 2 + q₀ + 1 := hpg
          have h3 : 6 * P.v ^ 2 ≤ 2 * (q₀ ^ 2 + q₀ + 1) := by
            calc 6 * P.v ^ 2 = 3 * (2 * P.v ^ 2) := by ring
              _ ≤ eulerGeneratorCofactor P q₀ * (P.p + 1) := h1
              _ = q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ := h2
              _ ≤ q₀ ^ 2 + q₀ + 1 + (q₀ ^ 2 + q₀ + 1) := Nat.add_le_add_left hg_le _
              _ = 2 * (q₀ ^ 2 + q₀ + 1) := by ring
          have hq₀_ge7 : 7 ≤ q₀ := by
            have hodd0 : Odd q₀ :=
              odd_of_dvd_odd_b5 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
            have := hq₀_p.two_le; have := Nat.odd_iff.mp hodd0; omega
          have h3q : 2 * (q₀ ^ 2 + q₀ + 1) < 3 * q₀ ^ 2 := by nlinarith
          have h6v : 3 * (2 * P.v ^ 2) < 3 * q₀ ^ 2 := by
            calc 3 * (2 * P.v ^ 2) = 6 * P.v ^ 2 := by ring
              _ ≤ 2 * (q₀ ^ 2 + q₀ + 1) := h3
              _ < 3 * q₀ ^ 2 := h3q
          exact Nat.lt_of_mul_lt_mul_left h6v
        have hr_dvd_v : r ^ er ∣ P.v := by
          have hrm : r ^ er ∣ P.m := Nat.ordProj_dvd P.m r
          have hm_eq : P.m = P.s * P.u * P.v := rfl
          have hcop_r_d : Nat.Coprime (r ^ er) P.index :=
            Nat.Coprime.pow_left _ (hr_p.coprime_iff_not_dvd.mpr fun hd ↦
              hr_not_d (Nat.mem_primeFactors.mpr ⟨hr_p, hd, (index_pos_b5 P).ne'⟩))
          have hcop_r_su : Nat.Coprime (r ^ er) (P.s * P.u) :=
            Nat.Coprime.coprime_dvd_right ⟨P.u, by dsimp only [OddPerfectParams.index]; ring⟩ hcop_r_d
          rw [hm_eq] at hrm
          exact hcop_r_su.dvd_of_dvd_mul_left hrm
        have hr2_le_v2 : r ^ (2 * er) ≤ P.v ^ 2 := by
          have h1 : r ^ (2 * er) ∣ P.v ^ 2 := by
            rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hr_dvd_v 2
          exact Nat.le_of_dvd (pow_pos P.hv_pos 2) h1
        have hlt2 := sigma_prime_pow_lt_two_pow_b5 hr_p (e := 2 * er)
        calc σ 1 (r ^ (2 * er)) < 2 * r ^ (2 * er) := hlt2
          _ ≤ 2 * P.v ^ 2 := Nat.mul_le_mul_left 2 hr2_le_v2
          _ < q₀ ^ 2 := h2v2_lt
      exact lt_of_lt_of_le (b5_er_ge_three_n480_b5 K hABC hq₁_p hq₁_ge5 hr_p hr_ge5 hr_ne_q1 hr_ne3
        he₁_ge1 her3 hσq1 hσr hσr_lt_q02 hq₁_lt h3d₂_lt h3f₂_lt) (pow_le_pow_right₀ hK1 (by decide))

/-- **Clôture unifiée `100 %` Volet A (`P.α = 1, ω(P.index) = 3, e₀ = 1`, tous `g ≥ 1`)** :
sous `EffectiveABC` seul à `N = 480` (`0 Poly = 0`), `(radical P.index : ℝ) < K (1 / 480) ^ 317`. -/
theorem alpha_one_omega_three_e0_one_complete_all_g_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317 := by
  have hK10 : (10 : ℝ) < K (1 / (480 : ℝ)) := ten_lt_K_480_b5 K hABC
  have hK1 : (1 : ℝ) ≤ K (1 / (480 : ℝ)) := by linarith
  by_cases hPartA : eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2
  · exact lt_of_lt_of_le
      (alpha_one_omega_three_e0_one_mod3_eq2_or_g1_complete_n480_abc
        K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 hPartA)
      (pow_le_pow_right₀ hK1 (by decide))
  · have hg_ne1 : eulerGeneratorCofactor P q₀ ≠ 1 := fun h ↦ hPartA (Or.inl h)
    have hmod_ne2 : q₀ % 3 ≠ 2 := fun h ↦ hPartA (Or.inr h)
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hne3 : q₀ ≠ 3 := fun h3 ↦
      hg_ne1 ((alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0).2.2.2.2 h3)
    have hq₀_mod3 : q₀ % 3 = 1 := by
      have h3nd : ¬ 3 ∣ q₀ := fun h3 ↦
        hne3 ((hq₀_p.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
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
      Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three, dvd_trans h3_dvd_g hstruct.2.2.2.2.2.1, (index_pos_b5 P).ne'⟩
    have hq₀_d : q₀ ∈ P.index.primeFactors := by
      have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
      exact Nat.mem_primeFactors.mpr
        ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_b5 P).ne').mpr (by omega),
          (index_pos_b5 P).ne'⟩
    have hcard_er : ((P.index.primeFactors.erase q₀).erase 3).card = 1 := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      rw [Finset.card_erase_of_mem h3_er, Finset.card_erase_of_mem hq₀_d]
      unfold omega at hω3; omega
    obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq₁_mem_er : q₁ ∈ (P.index.primeFactors.erase q₀).erase 3 := by rw [hq₁_eq]; simp
    have hne13 : q₁ ≠ 3 := (Finset.mem_erase.mp hq₁_mem_er).1
    have hq₁_er0 : q₁ ∈ P.index.primeFactors.erase q₀ := (Finset.mem_erase.mp hq₁_mem_er).2
    have hne10 : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁_er0).1
    have hpf : P.index.primeFactors = {q₀, q₁, 3} := by
      have h3_er : 3 ∈ P.index.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hne3.symm, h3_d⟩
      have h1 : P.index.primeFactors.erase q₀ = insert 3 {q₁} := by
        rw [← hq₁_eq, Finset.insert_erase h3_er]
      rw [← Finset.insert_erase hq₀_d, h1]
      ext x; simp [or_comm]
    by_cases hB5 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0 ∧
        (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
        (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
          (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = 1
    · exact alpha_one_omega_three_e0_one_b5_complete_n480_abc K hABC hodd hperf P
        hα1 hq₀_m hp_dvd he0 hpf hne10.symm hne3 hne13 hq₀_mod3 hB5.1 hB5.2.1 hB5.2.2
    · exact lt_of_lt_of_le
        (alpha_one_omega_three_e0_one_mod3_eq1_four_splits_n480_abc K hABC hodd hperf P
          hα1 hq₀_m hp_dvd he0 hpf hne10.symm hne3 hne13 hB5)
        (pow_le_pow_right₀ hK1 (by decide))

/-- **Pont `AssemblyStatusV10` complet (`T26 + T27`, ZERO coût `R`/`B`)** :
supprime `100 %` de `ω(P.index) = 3 ∧ P.m.factorization q₀ = 1` des DEUX verrous Volet A
`ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10` dès que `M₄₈₀ ^ 745 ≤ R`. -/
theorem assembly_v10_e0_one_omega_three_complete_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (R K_d M M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ))
    (hR : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
      (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) := by
  have hK10 : (10 : ℝ) < K (1 / (480 : ℝ)) := ten_lt_K_480_b5 K hABC
  have hM1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hK317_le_R : K (1 / (480 : ℝ)) ^ 317 ≤ (R : ℝ) := by
    calc K (1 / (480 : ℝ)) ^ 317 ≤ (max (K (1 / (480 : ℝ))) 1) ^ 317 :=
          pow_le_pow_left₀ (by linarith) (le_max_left _ _) 317
      _ ≤ (M₄₈₀ : ℝ) ^ 317 := pow_le_pow_left₀ (by positivity) hM₄₈₀ 317
      _ ≤ (M₄₈₀ : ℝ) ^ 745 := pow_le_pow_right₀ hM1 (by decide)
      _ = ((M₄₈₀ ^ 745 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hR
  refine ⟨(assembly_v10_e0_one_omega_three_bridge K hABC R K_d M M₄₈₀ hM₄₈₀ hR hodd hperf P).1,
    fun hGt1 ↦ ?_⟩
  have hv5 : ResLockCOmegaGe3GGt1V5 R K_d M n P q₀ := hGt1.1.1.1.1.1
  have hα1 : P.α = 1 := hv5.1
  have hRlt : R < radical P.index := hv5.2.2.1
  have hω_ge3 : 3 ≤ omega P.index := hv5.2.2.2.1
  have hq₀_m : q₀ ∈ P.m.primeFactors := hv5.2.2.2.2.2.2.2.2.1
  have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hv5.2.2.2.2.2.2.2.2.2.1
  have hcontra : omega P.index = 3 → P.m.factorization q₀ = 1 → False := fun hω3 he0 ↦ by
    have hrad := alpha_one_omega_three_e0_one_complete_all_g_n480_abc
      K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0
    have hRltR : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
    linarith
  refine ⟨fun he0 ↦ by by_contra hlt; exact hcontra (by omega) he0, fun hω3 ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have he_ge1 : 1 ≤ P.m.factorization q₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (m_pos_b5 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
  by_contra hlt2; exact hcontra hω3 (by omega)

/-- **Finitude 4-variantes *abc*** (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`, `0 Poly = 0`)
de `P.α = 1 ∧ omega P.index = 3 ∧ P.m.factorization q₀ = 1` pour TOUT `g ≥ 1`. -/
theorem alpha_one_omega_three_e0_one_complete_finite_of_abc :
    let S_cap : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_cap, ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
        (∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1) →
        (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317) ∧
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (ABCConjectureStmt → S_cap.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) := by
  intro S_cap
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt (K (1 / (480 : ℝ)) ^ 317)
    obtain ⟨B, hB⟩ := bound_n_of_rad_bound_b5c K hABC R
    have hlt : ∀ n ∈ S_cap, n < B := by
      rintro n ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0⟩
      have hrad := alpha_one_omega_three_e0_one_complete_all_g_n480_abc
        K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0
      have hrad_le : radical P.index ≤ R := Nat.le_of_lt (by exact_mod_cast (lt_trans hrad hR))
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0⟩ ↦
      alpha_one_omega_three_e0_one_complete_all_g_n480_abc
        K hABC hn.1 hn.2.1 P hα1 hω3 hq₀_m hp_dvd he0,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_b5c hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

/-- **Filtre anti-*spoof* & témoins `T27` (`100 % ℕ`)** :
Certifie `descartesSpoof`, l'obstruction pure `ℕ` du Lemme Nucléaire sur `σ(t^2)` / `σ(t^4)`,
et l'élimination des anciennes familles `B5.a` (`q₁ = 11`) et `B5.b` (`q₁ = 13, q₀ = 61`). -/
theorem descartesSpoof_and_b5_complete_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (σ 1 (7 ^ 2) ≠ 3 ^ 4 ∧ σ 1 (13 ^ 2) ≠ 3 ^ 5 ∧ σ 1 (5 ^ 4) ≠ 3 ^ 6) ∧
    (Nat.Prime 11 ∧ 2 * 11 ^ 2 + 1 = 3 ^ 5 ∧ ¬ (Nat.Prime 13 ∧ 13 ^ 2 + 13 + 1 = 3 * 61 ∧ 2 * 13 + 1 = 3 ^ 3 ∧ 61 % 3 ≠ 1)) := by
  have hsp := descartesSpoof_t26_v10_filter.1
  refine ⟨hsp,
    ⟨sigma_prime_pow_ne_three_pow (t := 7) (e := 1) (a := 4) (by norm_num) (by decide),
     sigma_prime_pow_ne_three_pow (t := 13) (e := 1) (a := 5) (by norm_num) (by decide),
     sigma_prime_pow_ne_three_pow (t := 5) (e := 2) (a := 6) (by norm_num) (by decide)⟩,
    ⟨by norm_num, by decide, fun ⟨_, _, _, h61⟩ ↦ by omega⟩⟩

end Strategy.Proofs

end
