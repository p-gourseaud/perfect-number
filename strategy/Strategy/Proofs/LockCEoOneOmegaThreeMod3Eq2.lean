module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10
public import Strategy.Proofs.LockCEoOneOmegaThreeVoletAComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneDeep
import Strategy.Proofs.LockCEoOneGOneVoletADeep
import Strategy.Proofs.LockCEoTwoComplete
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 1 — Déduction pure `ℕ` (`q₀ % 3 = 2, c = 1, e₁ = 2 → b₁ = 0 ∧ q₀ = Φ₅(q₁) ∧ q₂ = 31`) -/

/-- Pour `P.α = 1, ω(d) = 3, e₀ = 1` avec `q₀ % 3 = 2`, si la branche `Case III-B`
(`c = 1`, `q₁ = σ(q₂^(2e₂))`) a `e₁ = 2`, alors nécessairement `b₁ = 0`, `q₀ = Φ₅(q₁)` et `q₂ = 31`. -/
theorem mod3_eq2_e1_eq2_forces_b1_zero_and_q2_eq31_pure_nat
    {q₀ q₁ q₂ e₂ b₁ g : ℕ}
    (_hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (_hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (he₂ : 1 ≤ e₂)
    (hq₀_m3 : q₀ % 3 = 2)
    (hq₁_eq : q₁ = σ 1 (q₂ ^ (2 * e₂)))
    (hσ₁_eq : σ 1 (q₁ ^ 4) = q₀ * q₂ ^ b₁)
    (hg1 : 1 < g) (hg_dvd : g ∣ q₀ ^ 2 + q₀ + 1) (hg_sub : g.primeFactors ⊆ {q₁, q₂}) :
    b₁ = 0 ∧ q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 ∧ q₂ = 31 := by
  have hphi5 : σ 1 (q₁ ^ 4) = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
    rw [sigma_one_prime_pow hq₁]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hq₁_mod_q₂ : q₁ % q₂ = 1 := by
    rw [hq₁_eq, sigma_one_prime_pow hq₂, Finset.sum_range_succ']
    simp only [pow_zero]
    have hd : q₂ ∣ ∑ x ∈ Finset.range (2 * e₂), q₂ ^ (x + 1) :=
      Finset.dvd_sum fun x _ ↦ by rw [pow_succ]; exact dvd_mul_left q₂ _
    obtain ⟨k, hk⟩ := hd
    rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₂.one_lt]
  have hphi5_mod_q₂ : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % q₂ = 5 % q₂ := by
    have hm : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % q₂ =
        ((q₁ % q₂) ^ 4 + (q₁ % q₂) ^ 3 + (q₁ % q₂) ^ 2 + (q₁ % q₂) + 1) % q₂ := by
      simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    rw [hm, hq₁_mod_q₂]; norm_num
  have hb₁_zero : b₁ = 0 := by
    by_contra hb_ne
    have hq₂_dvd_phi5 : q₂ ∣ q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
      rw [← hphi5, hσ₁_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ hb_ne) _
    have h5_mod : 5 % q₂ = 0 := by
      rw [← hphi5_mod_q₂]; exact Nat.mod_eq_zero_of_dvd hq₂_dvd_phi5
    have hq₂_eq5 : q₂ = 5 :=
      (Nat.prime_five.eq_one_or_self_of_dvd q₂ (Nat.dvd_of_mod_eq_zero h5_mod)).resolve_left hq₂.ne_one
    have hb₁_eq1 : b₁ = 1 := by
      by_contra hb_gt
      have h25 : 25 ∣ q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
        rw [← hphi5, hσ₁_eq, hq₂_eq5]
        exact dvd_mul_of_dvd_right (dvd_trans (by decide : 25 ∣ 5 ^ 2) (Nat.pow_dvd_pow 5 (by omega))) _
      exact not_twentyfive_dvd_phi5 q₁ h25
    have hq₁_m3 : q₁ % 3 = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂ (2 * e₂)
      rw [← hq₁_eq, hq₂_eq5] at hgeom
      have h5pow : 5 ^ (2 * e₂ + 1) % 3 = 2 := by
        have : 5 ^ (2 * e₂ + 1) = 5 * (25 ^ e₂) := by rw [pow_succ', pow_mul]; norm_num
        rw [this, Nat.mul_mod, Nat.pow_mod]; norm_num
      omega
    have hphi5_m3 : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % 3 = 2 := by
      have hm : (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % 3 =
          ((q₁ % 3) ^ 4 + (q₁ % 3) ^ 3 + (q₁ % 3) ^ 2 + (q₁ % 3) + 1) % 3 := by
        simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
      rw [hm, hq₁_m3]; decide
    rw [hphi5, hq₂_eq5, hb₁_eq1, pow_one] at hσ₁_eq
    omega
  have hq₀_eq : q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
    rw [hb₁_zero, pow_zero, mul_one, hphi5] at hσ₁_eq; exact hσ₁_eq.symm
  obtain ⟨r, hr_p, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
  have hr_mem : r ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd, by omega⟩
  have hr_sub := hg_sub hr_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_sub
  have hq₁_ge13 : 13 ≤ q₁ := by
    have hq₂_ge3 : 3 ≤ q₂ := by have := hq₂.two_le; have := Nat.odd_iff.mp hq₂_odd; omega
    have h1 : q₂ ^ 2 + q₂ + 1 ≤ σ 1 (q₂ ^ (2 * e₂)) := by
      rw [sigma_one_prime_pow hq₂]
      have hsub3 : Finset.range 3 ⊆ Finset.range (2 * e₂ + 1) := Finset.range_mono (by omega)
      calc q₂ ^ 2 + q₂ + 1 = ∑ i ∈ Finset.range 3, q₂ ^ i := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        _ ≤ ∑ i ∈ Finset.range (2 * e₂ + 1), q₂ ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
    rw [hq₁_eq]; nlinarith
  have hq₁_ndvd : ¬ (q₁ ∣ q₀ ^ 2 + q₀ + 1) := by
    intro hd
    have hq₀_m_q₁ : q₀ % q₁ = 1 := by
      rw [hq₀_eq]
      have : q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 = q₁ * (q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) + 1 := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hq₁.one_lt]
    have h3_m : (q₀ ^ 2 + q₀ + 1) % q₁ = 3 % q₁ := by
      have hm : (q₀ ^ 2 + q₀ + 1) % q₁ = ((q₀ % q₁) ^ 2 + (q₀ % q₁) + 1) % q₁ := by
        simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      rw [hm, hq₀_m_q₁]; norm_num
    have h0 : 3 % q₁ = 0 := by rw [← h3_m]; exact Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt (by omega : 3 < q₁)] at h0; omega
  have hr_eq_q₂ : r = q₂ := by
    rcases hr_sub with rfl | rfl
    · exact False.elim (hq₁_ndvd (dvd_trans hr_dvd hg_dvd))
    · rfl
  have hq₂_dvd_phi3 : q₂ ∣ q₀ ^ 2 + q₀ + 1 := hr_eq_q₂ ▸ dvd_trans hr_dvd hg_dvd
  have h31_m : (q₀ ^ 2 + q₀ + 1) % q₂ = 31 % q₂ := by
    have hq₀_me : q₀ ≡ 5 [MOD q₂] := by change q₀ % q₂ = 5 % q₂; rw [hq₀_eq]; exact hphi5_mod_q₂
    exact ((hq₀_me.pow 2).add hq₀_me).add_right 1
  have hq₂_dvd_31 : q₂ ∣ 31 :=
    Nat.dvd_of_mod_eq_zero (by rw [← h31_m]; exact Nat.mod_eq_zero_of_dvd hq₂_dvd_phi3)
  have h31p : Nat.Prime 31 := by norm_num
  have hq₂_eq31 : q₂ = 31 := (h31p.eq_one_or_self_of_dvd q₂ hq₂_dvd_31).resolve_left hq₂.ne_one
  exact ⟨hb₁_zero, hq₀_eq, hq₂_eq31⟩

/-! ### Bloc 2 — Fermeture `Case III-B` (`c = 1, e₁ ≥ 3`) à `N = 480` -/

private theorem case_IIIB_sigma_r_abc_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ r er ar br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime) (her : 2 ≤ er)
    (hσr : σ 1 (r ^ (2 * er)) = q₀ * q₁ ^ ar * q₂ ^ br) :
    (r : ℝ) ^ (960 * er - 482) <
      K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 *
        (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by
  set K0 := K (1 / (480 : ℝ))
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hr (2 * er)
  rw [hσr] at hgeom
  set f2 : ℕ := if br = 0 then 1 else q₂
  have hf2_pos : 0 < f2 := by
    dsimp only [f2]
    split_ifs
    · exact Nat.one_pos
    · exact hq₂.pos
  have hrad_le : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ≤
      r ^ 2 * q₀ * q₁ * f2 := by
    have hpos : 0 < (r - 1) * r * q₀ * q₁ * f2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hr.two_le; omega) hr.pos) hq₀.pos) hq₁.pos) hf2_pos
    have hd1 : radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1)) ∣
        (r - 1) * r * q₀ * q₁ * f2 := by
      refine radical_dvd_of_prime_dvd_e1o3 hpos fun p hp hd ↦ ?_
      rw [one_mul] at hd
      rcases hp.dvd_mul.mp hd with h1 | hrp
      · rcases hp.dvd_mul.mp h1 with hsub | hfac
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsub _) _) _) _
        · rcases hp.dvd_mul.mp hfac with h01 | h2p
          · rcases hp.dvd_mul.mp h01 with h0d | h1p
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h0d _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h1p) _) _
          · have hbr_ne : br ≠ 0 := fun hz ↦ by rw [hz, pow_zero] at h2p; exact hp.not_dvd_one h2p
            have hf2_eq : f2 = q₂ := by
              dsimp only [f2]
              split_ifs with hbr0
              · exact False.elim (hbr_ne hbr0)
              · rfl
            rw [hf2_eq]; exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h2p) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hrp) _) _) _) _
    calc radical (1 * ((r - 1) * (q₀ * q₁ ^ ar * q₂ ^ br)) * r ^ (2 * er + 1))
        ≤ (r - 1) * r * q₀ * q₁ * f2 := Nat.le_of_dvd hpos hd1
      _ ≤ r * r * q₀ * q₁ * f2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))))
      _ = r ^ 2 * q₀ * q₁ * f2 := by ring
  have habc := abc_nat_pow_e1o3 K hABC 480 (by decide)
    (Nat.mul_pos (by have := hr.two_le; omega) (Nat.mul_pos (Nat.mul_pos hq₀.pos (pow_pos hq₁.pos ar)) (pow_pos hq₂.pos br)))
    hgeom (Nat.coprime_one_left _) hrad_le (by decide)
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hK0_eq : K (1 / ((480 : ℕ) : ℝ)) = K0 := by norm_num [K0]
  have hsp : (r : ℝ) ^ (480 * (2 * er + 1)) = (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482) := by
    rw [show 480 * (2 * er + 1) = 962 + (960 * er - 482) by omega, pow_add]
  have hf2_cast : ((f2 : ℕ) : ℝ) ^ 481 = if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481 := by
    dsimp only [f2]
    split_ifs
    · simp only [Nat.cast_one, one_pow]
    · rfl
  have hR_cast : ((r ^ 2 * q₀ * q₁ * f2 : ℕ) : ℝ) ^ 481 =
      (r : ℝ) ^ 962 * ((q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * ((f2 : ℕ) : ℝ) ^ 481) := by
    push_cast
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show 2 * 481 = 962 by decide,
      mul_assoc ((r : ℝ) ^ 962), mul_assoc ((r : ℝ) ^ 962)]
  have h1 : (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482) <
      (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481)) := by
    calc (r : ℝ) ^ 962 * (r : ℝ) ^ (960 * er - 482)
        = ((r ^ (2 * er + 1) : ℕ) : ℝ) ^ 480 := by rw [← hsp]; push_cast; rw [← pow_mul, mul_comm]
      _ < K (1 / ((480 : ℕ) : ℝ)) ^ 480 * ((r ^ 2 * q₀ * q₁ * f2 : ℕ) : ℝ) ^ (480 + 1) := habc
      _ = K0 ^ 480 * ((r ^ 2 * q₀ * q₁ * f2 : ℕ) : ℝ) ^ 481 := by rw [hK0_eq]
      _ = (r : ℝ) ^ 962 * (K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * ((f2 : ℕ) : ℝ) ^ 481) := by
          rw [hR_cast, mul_left_comm (K0 ^ 480), ← mul_assoc ((r : ℝ) ^ 962),
            ← mul_assoc ((r : ℝ) ^ 962 * K0 ^ 480), ← mul_assoc ((r : ℝ) ^ 962),
            mul_assoc (K0 ^ 480), mul_assoc ((r : ℝ) ^ 962)]
      _ = _ := by rw [hf2_cast]
  exact lt_of_mul_lt_mul_left h1 (by positivity)

private theorem case_IIIB_EB_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ r e₂ b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime) (hne1r : q₁ ≠ r)
    (hb1_le : b₁ ≤ 2 * e₂) (hq2_2e2_lt_q1 : q₂ ^ (2 * e₂) < q₁)
    (hq1_5_lt_q0 : (q₁ : ℝ) ^ 5 < (q₀ : ℝ))
    (hq2_sq_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ))
    (hr_sub : r - 1 < (q₁ - 1) * q₂ ^ (b₁ - min b₁ br))
    (hEB : (q₀ : ℝ) ^ 480 < K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ (480 + 2) * (q₁ : ℝ) ^ (2 * 480 + 3) *
      (q₂ : ℝ) ^ ((b₁ - min b₁ br) + (480 + 1))) :
    (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 82 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hq2_b1p : q₂ ^ (b₁ - min b₁ br) < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hq₂.pos (by omega : b₁ - min b₁ br ≤ 2 * e₂)) hq2_2e2_lt_q1
  have hr_lt_q12 : (r : ℝ) < (q₁ : ℝ) ^ 2 := by
    have h1 : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) + 1 ≤ q₁ ^ 2 := by
      have hle : q₂ ^ (b₁ - min b₁ br) ≤ q₁ - 1 := by omega
      have hmul : (q₁ - 1) * q₂ ^ (b₁ - min b₁ br) ≤ (q₁ - 1) * (q₁ - 1) := Nat.mul_le_mul_left _ hle
      have hq1_1 : 1 ≤ q₁ := hq₁.pos
      have hsq : (q₁ - 1) * (q₁ - 1) + 1 ≤ q₁ ^ 2 := by zify [hq1_1]; nlinarith
      omega
    have h2 : r ≤ q₁ ^ 2 := by omega
    have hne : r ≠ q₁ ^ 2 := fun heq ↦ by
      have hd : r ∣ q₁ ^ 2 := ⟨1, by rw [heq, mul_one]⟩
      have := (Nat.prime_dvd_prime_iff_eq hr hq₁).mp (hr.dvd_of_dvd_pow hd)
      exact hne1r this.symm
    exact_mod_cast (show r < q₁ ^ 2 by omega)
  have hEB' : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := by
    simpa [K0] using hEB
  have hmainEB : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (q₁ : ℝ) ^ 1928 * (q₂ : ℝ) ^ 481 := by
    have hq2_sp : (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) = (q₂ : ℝ) ^ (b₁ - min b₁ br) * (q₂ : ℝ) ^ 481 := pow_add _ _ _
    have hq2_lt : (q₂ : ℝ) ^ (b₁ - min b₁ br) < (q₁ : ℝ) := by exact_mod_cast hq2_b1p
    calc (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br + 481) := hEB'
      _ = K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * (q₂ : ℝ) ^ (b₁ - min b₁ br) * (q₂ : ℝ) ^ 481 := by
          rw [hq2_sp]; ac_rfl
      _ < K0 ^ 480 * ((q₁ : ℝ) ^ 2) ^ 482 * (q₁ : ℝ) ^ 963 * (q₁ : ℝ) * (q₂ : ℝ) ^ 481 := by gcongr
      _ = K0 ^ 480 * (q₁ : ℝ) ^ 1928 * (q₂ : ℝ) ^ 481 := by
          rw [← pow_mul]
          have hq1e : (q₁ : ℝ) ^ (2 * 482) * (q₁ : ℝ) ^ 963 * (q₁ : ℝ) = (q₁ : ℝ) ^ 1928 := by
            rw [← pow_add, ← pow_succ]
          rw [← hq1e]; ac_rfl
  have hsub := real_pow_subst_three_e1o3 hq0_r hq1_r hq2_r hK_pos
    (by decide : 0 < 5) (by decide : 0 < 2) hmainEB hq1_5_lt_q0 hq2_sq_lt_q1 (by decide)
  have h11 : (q₀ : ℝ) < K0 ^ 11 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 463) hsub (by decide)
  exact lt_of_lt_of_le h11 (pow_le_pow_right₀ hK1 (by decide))

private theorem case_IIIB_EA_elim_r_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ r er b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime) (her : 2 ≤ er)
    (hEsh : (q₀ : ℝ) ^ (480 + 1) <
      2 * K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ (2 * 480 + 3 + 2 * er) *
        (q₁ : ℝ) ^ (480 + 2) * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (480 + 1)))
    (hR_gen : (r : ℝ) ^ (960 * er - 482) <
      K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 *
        (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481))
    {A_q2 B_q2 : ℝ} (hAp : 0 < A_q2) (hBp : 0 < B_q2)
    (hAle : (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ A_q2)
    (hBle : (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ B_q2) :
    (q₀ : ℝ) ^ (481 * ((960 * er - 482) - (963 + 2 * er))) <
      K (1 / (480 : ℝ)) ^ (481 * (960 * er - 482) + 480 * (963 + 2 * er)) *
      (q₁ : ℝ) ^ (482 * (960 * er - 482) + 481 * (963 + 2 * er)) *
      (A_q2 ^ (960 * er - 482) * B_q2 ^ (963 + 2 * er)) := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK_pos : 0 < K0 := by linarith
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have h2K : (2 : ℝ) * K0 ^ 480 < K0 ^ 481 := by
    rw [show (481 : ℕ) = 1 + 480 by decide, pow_add, pow_one]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hpos_if : (0 : ℝ) < if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481 := by split_ifs <;> positivity
  have hEsh' : (q₀ : ℝ) ^ 481 <
      K0 ^ 481 * (q₁ : ℝ) ^ 482 * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) * (r : ℝ) ^ (963 + 2 * er) := by
    have h1 : (q₀ : ℝ) ^ 481 <
        2 * K0 ^ 480 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by
      simpa only [show (480 + 1 : ℕ) = 481 by decide, show (480 + 2 : ℕ) = 482 by decide,
        show 2 * 480 + 3 + 2 * er = 963 + 2 * er by omega] using hEsh
    have hrearr1 : ∀ a b c d : ℝ, a * b * c * d = a * c * d * b := fun _ _ _ _ ↦ by ring
    calc (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 *
          (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := h1
      _ < K0 ^ 481 * (r : ℝ) ^ (963 + 2 * er) * (q₁ : ℝ) ^ 482 *
          (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2K (by positivity)) (by positivity)) hpos_if
      _ = K0 ^ 481 * (q₁ : ℝ) ^ 482 * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) * (r : ℝ) ^ (963 + 2 * er) :=
          hrearr1 (K0 ^ 481) ((r : ℝ) ^ (963 + 2 * er)) ((q₁ : ℝ) ^ 482) _
  have hE1 : (q₀ : ℝ) ^ 481 < (K0 ^ 481 * (q₁ : ℝ) ^ 482 * A_q2) * (r : ℝ) ^ (963 + 2 * er) :=
    lt_of_lt_of_le hEsh' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAle (by positivity)) (by positivity))
  have hR1 : (r : ℝ) ^ (960 * er - 482) < (K0 ^ 480 * (q₁ : ℝ) ^ 481 * B_q2) * (q₀ : ℝ) ^ 481 := by
    have hrearr2 : ∀ a b c d : ℝ, a * b * c * d = (a * c * d) * b := fun _ _ _ _ ↦ by ring
    have h : (r : ℝ) ^ (960 * er - 482) <
        K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * B_q2 :=
      lt_of_lt_of_le hR_gen (mul_le_mul_of_nonneg_left hBle (by positivity))
    calc (r : ℝ) ^ (960 * er - 482)
        < K0 ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 * B_q2 := h
      _ = (K0 ^ 480 * (q₁ : ℝ) ^ 481 * B_q2) * (q₀ : ℝ) ^ 481 := hrearr2 _ _ _ _
  have hcomb := real_pow_elim_two_e1o3 hq0_r hr_r (by positivity) (by positivity)
    (by omega : 0 < 960 * er - 482) (by omega : 0 < 963 + 2 * er) hE1 hR1 (by omega)
  have hL : (q₀ : ℝ) ^ (481 * (960 * er - 482) - 481 * (963 + 2 * er)) =
      (q₀ : ℝ) ^ (481 * ((960 * er - 482) - (963 + 2 * er))) := by
    congr 1; rw [← Nat.mul_sub_left_distrib]
  have hR : (K0 ^ 481 * (q₁ : ℝ) ^ 482 * A_q2) ^ (960 * er - 482) *
        (K0 ^ 480 * (q₁ : ℝ) ^ 481 * B_q2) ^ (963 + 2 * er) =
      K0 ^ (481 * (960 * er - 482) + 480 * (963 + 2 * er)) *
      (q₁ : ℝ) ^ (482 * (960 * er - 482) + 481 * (963 + 2 * er)) *
      (A_q2 ^ (960 * er - 482) * B_q2 ^ (963 + 2 * er)) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      pow_add K0, pow_add (q₁ : ℝ)]
    have hrearr : ∀ a1 a2 b1 b2 c1 c2 : ℝ,
        (a1 * b1 * c1) * (a2 * b2 * c2) = (a1 * a2) * (b1 * b2) * (c1 * c2) := fun _ _ _ _ _ _ ↦ by ring
    exact hrearr _ _ _ _ _ _
  rwa [hL, hR] at hcomb

private theorem case_IIIB_EA_er_ge3_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ r er b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime) (her3 : 3 ≤ er)
    (hq1_5_lt_q0 : (q₁ : ℝ) ^ 5 < (q₀ : ℝ))
    (hq2_sq_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ))
    (hEsh : (q₀ : ℝ) ^ (480 + 1) <
      2 * K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ (2 * 480 + 3 + 2 * er) *
        (q₁ : ℝ) ^ (480 + 2) * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (480 + 1)))
    (hR_gen : (r : ℝ) ^ (960 * er - 482) <
      K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 *
        (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481)) :
    (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 82 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hif_le_q2 : ∀ P_dec : Prop, [Decidable P_dec] → (if P_dec then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ (q₂ : ℝ) ^ 481 := by
    intro P_dec _
    split_ifs
    · exact one_le_pow₀ hq2_ge1
    · exact le_rfl
  have hmain := case_IIIB_EA_elim_r_n480 K hABC hq₀ hq₁ hq₂ hr (by omega) hEsh hR_gen
    (by positivity) (by positivity) (hif_le_q2 _) (hif_le_q2 _)
  have hq2_comb : ((q₂ : ℝ) ^ 481) ^ (960 * er - 482) * ((q₂ : ℝ) ^ 481) ^ (963 + 2 * er) =
      (q₂ : ℝ) ^ (481 * ((960 * er - 482) + (963 + 2 * er))) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.mul_add]
  rw [hq2_comb] at hmain
  have hsub := real_pow_subst_three_e1o3 hq0_r hq1_r hq2_r hK_pos
    (by decide : 0 < 5) (by decide : 0 < 2) hmain hq1_5_lt_q0 hq2_sq_lt_q1 (by omega)
  have h9 : (q₀ : ℝ) < K0 ^ 9 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by omega) hsub (by omega)
  exact lt_of_lt_of_le h9 (pow_le_pow_right₀ hK1 (by decide))

private theorem case_IIIB_EA_er2_branch4a_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ e₁ b₁ : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (he1_3 : 3 ≤ e₁)
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀ * q₂ ^ b₁)
    (hmain_full : (q₀ : ℝ) ^ 226551 < K (1 / (480 : ℝ)) ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (q₂ : ℝ) ^ 1156805)
    (hq2_le7 : q₂ ≤ 7) (hq2b1_le9 : q₂ ^ b₁ ≤ 9) :
    (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 82 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hq2_K : (q₂ : ℝ) < K0 := by
    have : (q₂ : ℝ) ≤ 7 := by exact_mod_cast hq2_le7
    linarith
  have hq1_6 : (q₁ : ℝ) ^ 6 < K0 * (q₀ : ℝ) := by
    have h1 : q₁ ^ 6 < q₀ * q₂ ^ b₁ :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos (by omega : 6 ≤ 2 * e₁))
        (hσ₁ ▸ prime_pow_lt_sigma_e1o3 hq₁ (by omega))
    have h2 : q₀ * q₂ ^ b₁ ≤ 9 * q₀ := by nlinarith
    have h3 : (q₁ : ℝ) ^ 6 < 9 * (q₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le h1 h2)
    exact lt_trans h3 (mul_lt_mul_of_pos_right (by linarith) (by positivity))
  have hp6 := pow_lt_pow_left₀ hmain_full (by positivity) (by decide : 6 ≠ 0)
  have hq1_pow : ((q₁ : ℝ) ^ 1158243) ^ 6 < K0 ^ 1158243 * (q₀ : ℝ) ^ 1158243 := by
    have hrew : ((q₁ : ℝ) ^ 1158243) ^ 6 = ((q₁ : ℝ) ^ 6) ^ 1158243 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hrew, ← mul_pow]
    exact pow_lt_pow_left₀ hq1_6 (by positivity) (by decide)
  have hq2_pow : ((q₂ : ℝ) ^ 1156805) ^ 6 < K0 ^ 6940830 := by
    rw [← pow_mul]; exact pow_lt_pow_left₀ hq2_K (by positivity) (by decide)
  have h1 : (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 < (q₀ : ℝ) ^ 1158243 * K0 ^ 15034101 := by
    have hKsum : K0 ^ 6935028 * K0 ^ 1158243 * K0 ^ 6940830 = K0 ^ 15034101 := by
      rw [← pow_add, ← pow_add]
    have hrearr : ∀ a b c d e : ℝ, b * ((c * a) * d) = a * (b * c * d) := fun _ _ _ _ _ ↦ by ring
    calc (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 = ((q₀ : ℝ) ^ 226551) ^ 6 := by rw [← pow_add, ← pow_mul]
      _ < (K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (q₂ : ℝ) ^ 1156805) ^ 6 := hp6
      _ = K0 ^ 6935028 * (((q₁ : ℝ) ^ 1158243) ^ 6 * ((q₂ : ℝ) ^ 1156805) ^ 6) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
      _ < K0 ^ 6935028 * ((K0 ^ 1158243 * (q₀ : ℝ) ^ 1158243) * K0 ^ 6940830) :=
          mul_lt_mul_of_pos_left (mul_lt_mul'' hq1_pow hq2_pow (by positivity) (by positivity)) (by positivity)
      _ = (q₀ : ℝ) ^ 1158243 * K0 ^ 15034101 := by rw [← hKsum]; exact hrearr _ _ _ _ K0
  have h75 : (q₀ : ℝ) < K0 ^ 75 :=
    lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 201063) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
  exact lt_of_lt_of_le h75 (pow_le_pow_right₀ hK1 (by decide))

private theorem case_IIIB_EA_er2_n480
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ q₁ q₂ r e₁ e₂ ar b₁ br : ℕ}
    (hq₀ : q₀.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr : r.Prime)
    (he1_3 : 3 ≤ e₁) (he2_1 : 1 ≤ e₂) (hbr_le : br ≤ 2 * e₂)
    (hq2_2e2_lt_q1 : q₂ ^ (2 * e₂) < q₁)
    (hq1_2e1_sub1_lt_q0 : q₁ ^ (2 * e₁ - 1) < q₀)
    (hq1_5_lt_q0 : (q₁ : ℝ) ^ 5 < (q₀ : ℝ))
    (hq2_sq_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ))
    (hσ₁ : σ 1 (q₁ ^ (2 * e₁)) = q₀ * q₂ ^ b₁)
    (hσ₂ : σ 1 (q₂ ^ (2 * e₂)) = q₁)
    (hσr : σ 1 (r ^ 4) = q₀ * q₁ ^ ar * q₂ ^ br)
    (hEsh : (q₀ : ℝ) ^ (480 + 1) <
      2 * K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ (2 * 480 + 3 + 2 * 2) *
        (q₁ : ℝ) ^ (480 + 2) * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (480 + 1)))
    (hR_gen : (r : ℝ) ^ (960 * 2 - 482) <
      K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 *
        (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481)) :
    (q₀ : ℝ) < K (1 / (480 : ℝ)) ^ 82 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂.pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hq2_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.pos
  have hif_le_q2 : ∀ P_dec : Prop, [Decidable P_dec] → (if P_dec then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ (q₂ : ℝ) ^ 481 := by
    intro P_dec _
    split_ifs
    · exact one_le_pow₀ hq2_ge1
    · exact le_rfl
  have hmain_er2 : ∀ (A_q2 B_q2 : ℝ), 0 < A_q2 → 0 < B_q2 →
      (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ A_q2 →
      (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) ≤ B_q2 →
      (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (A_q2 ^ 1438 * B_q2 ^ 967) := by
    intro A B hA hB hAle hBle
    simpa only [] using case_IIIB_EA_elim_r_n480 K hABC hq₀ hq₁ hq₂ hr (by decide : 2 ≤ 2)
      hEsh hR_gen hA hB hAle hBle
  have hmain_full : (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 * (q₂ : ℝ) ^ 1156805 := by
    have h := hmain_er2 ((q₂ : ℝ) ^ 481) ((q₂ : ℝ) ^ 481) (by positivity) (by positivity)
      (hif_le_q2 _) (hif_le_q2 _)
    have hq2c : ((q₂ : ℝ) ^ 481) ^ 1438 * ((q₂ : ℝ) ^ 481) ^ 967 = (q₂ : ℝ) ^ 1156805 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    rwa [hq2c] at h
  by_cases he1_5 : 5 ≤ e₁
  · have hq1_9 : (q₁ : ℝ) ^ 9 < (q₀ : ℝ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos (by omega : 9 ≤ 2 * e₁ - 1)) hq1_2e1_sub1_lt_q0)
    have hsub := real_pow_subst_three_e1o3 hq0_r hq1_r hq2_r hK_pos
      (by decide : 0 < 9) (by decide : 0 < 2) hmain_full hq1_9 hq2_sq_lt_q1 (by decide)
    have h35 : (q₀ : ℝ) < K0 ^ 35 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 604627) hsub (by decide)
    exact lt_of_lt_of_le h35 (pow_le_pow_right₀ hK1 (by decide))
  · by_cases har0 : ar = 0
    · have hr4_lt : (r : ℝ) ^ 4 < (q₀ : ℝ) * (q₁ : ℝ) := by
        have h1 : r ^ 4 < q₀ * q₂ ^ br := by
          have := prime_pow_lt_sigma_e1o3 hr (by decide : 1 ≤ 4)
          rw [hσr, har0, pow_zero, mul_one] at this; exact this
        have h2 : q₂ ^ br < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_right hq₂.pos hbr_le) hq2_2e2_lt_q1
        exact_mod_cast (lt_trans h1 (Nat.mul_lt_mul_of_pos_left h2 hq₀.pos))
      have hE4 : (q₀ : ℝ) ^ 481 < (K0 ^ 480 * (2 : ℝ) * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481) * (r : ℝ) ^ 967 := by
        have hrearr : ∀ a b c d e : ℝ, a * b * c * d * e = (a * b * d * e) * c := fun _ _ _ _ _ ↦ by ring
        have h1 : (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := by
          have hif := hif_le_q2 (b₁ = br)
          calc (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 *
                (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by simpa [K0] using hEsh
            _ ≤ 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 :=
                mul_le_mul_of_nonneg_left hif (by positivity)
        calc (q₀ : ℝ) ^ 481 < 2 * K0 ^ 480 * (r : ℝ) ^ 967 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481 := h1
          _ = (K0 ^ 480 * (2 : ℝ) * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481) * (r : ℝ) ^ 967 := by
              rw [mul_comm (2 : ℝ) (K0 ^ 480)]; exact hrearr _ _ _ _ _
      have hR4 : (r : ℝ) ^ 4 < (q₁ : ℝ) * (q₀ : ℝ) ^ 1 := by rw [pow_one, mul_comm]; exact hr4_lt
      have hcomb := real_pow_elim_two_e1o3 hq0_r hr_r (by positivity) (by positivity)
        (by decide : 0 < 4) (by decide : 0 < 967) hE4 hR4 (by decide)
      have h16K2 : (2 : ℝ) ^ 4 < K0 ^ 2 := by nlinarith
      have hmain3 : (q₀ : ℝ) ^ 957 < K0 ^ 1922 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by
        have hq1e : (q₁ : ℝ) ^ 1928 * (q₁ : ℝ) ^ 967 = (q₁ : ℝ) ^ 2895 := by rw [← pow_add]
        calc (q₀ : ℝ) ^ 957 < (K0 ^ 480 * 2 * (q₁ : ℝ) ^ 482 * (q₂ : ℝ) ^ 481) ^ 4 * (q₁ : ℝ) ^ 967 := hcomb
          _ = K0 ^ 1920 * (2 : ℝ) ^ 4 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              rw [← hq1e]; ring
          _ < K0 ^ 1920 * K0 ^ 2 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h16K2 (by positivity)) (by positivity)) (by positivity)
          _ = K0 ^ 1922 * (q₁ : ℝ) ^ 2895 * (q₂ : ℝ) ^ 1924 := by rw [← pow_add]
      have hsub := real_pow_subst_three_e1o3 hq0_r hq1_r hq2_r hK_pos
        (by decide : 0 < 5) (by decide : 0 < 2) hmain3 hq1_5_lt_q0 hq2_sq_lt_q1 (by decide)
      have h11 : (q₀ : ℝ) < K0 ^ 11 := lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 1856) hsub (by decide)
      exact lt_of_lt_of_le h11 (pow_le_pow_right₀ hK1 (by decide))
    · have he1_34 : e₁ = 3 ∨ e₁ = 4 := by omega
      by_cases hb1_pos : 1 ≤ b₁
      · have : Fact q₂.Prime := ⟨hq₂⟩
        have hq1_1z : (q₁ : ZMod q₂) = 1 := by
          have hq1_s : q₁ = 1 + q₂ * (∑ j ∈ Finset.range (2 * e₂), q₂ ^ j) := by
            rw [← hσ₂, sigma_one_prime_pow hq₂, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
          have hcast : ((q₁ : ℕ) : ZMod q₂) = ((1 + q₂ * ∑ j ∈ Finset.range (2 * e₂), q₂ ^ j : ℕ) : ZMod q₂) := by
            rw [← hq1_s]
          rw [hcast]; push_cast; simp
        have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) := by
          rw [hσ₁]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ (by omega)) _
        rcases he1_34 with he1_3' | he1_4'
        · have hphi7 : σ 1 (q₁ ^ 6) = q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
            rw [sigma_one_prime_pow hq₁]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have h7z : ((7 : ℕ) : ZMod q₂) = 0 := by
            have h0 : ((q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 : ℕ) : ZMod q₂) = 0 :=
              (ZMod.natCast_eq_zero_iff _ q₂).mpr (by rw [← hphi7]; simpa only [he1_3'] using hq2_dvd_σ1)
            push_cast at h0; rw [hq1_1z] at h0; norm_num at h0; exact_mod_cast h0
          have hq2_7 : q₂ = 7 :=
            (Nat.prime_seven.eq_one_or_self_of_dvd q₂ ((ZMod.natCast_eq_zero_iff 7 q₂).mp h7z)).resolve_left hq₂.ne_one
          have hb1_le1 : b₁ ≤ 1 := by
            by_contra h2
            have h49 : 49 ∣ q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
              rw [← hphi7, show (6 : ℕ) = 2 * e₁ by omega, hσ₁, hq2_7]
              exact dvd_mul_of_dvd_right (by rw [show 49 = 7 ^ 2 by decide]; exact pow_dvd_pow 7 (by omega)) _
            exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.1 q₁ h49
          exact case_IIIB_EA_er2_branch4a_n480 K hABC hq₀ hq₁ hq₂ he1_3 hσ₁ hmain_full
            (by omega) (by rw [hq2_7, show b₁ = 1 by omega]; decide)
        · have hphi9 : σ 1 (q₁ ^ 8) = q₁ ^ 8 + q₁ ^ 7 + q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 := by
            rw [sigma_one_prime_pow hq₁]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have h9z : ((9 : ℕ) : ZMod q₂) = 0 := by
            have h0 : ((q₁ ^ 8 + q₁ ^ 7 + q₁ ^ 6 + q₁ ^ 5 + q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 : ℕ) : ZMod q₂) = 0 :=
              (ZMod.natCast_eq_zero_iff _ q₂).mpr (by rw [← hphi9]; simpa only [he1_4'] using hq2_dvd_σ1)
            push_cast at h0; rw [hq1_1z] at h0; norm_num at h0; exact_mod_cast h0
          have hq2_3 : q₂ = 3 :=
            (Nat.prime_three.eq_one_or_self_of_dvd q₂
              (hq₂.dvd_of_dvd_pow (show q₂ ∣ 3 ^ 2 from (ZMod.natCast_eq_zero_iff 9 q₂).mp h9z))).resolve_left hq₂.ne_one
          have hq1_mod9 : q₁ % 9 = 4 := by
            rw [← hσ₂, hq2_3]; exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.2.1 e₂ he2_1
          have hmod27 : σ 1 (q₁ ^ 8) % 27 = 9 := by
            rw [hphi9]; exact cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.1 q₁ hq1_mod9
          have hb1_le2 : b₁ ≤ 2 := by
            by_contra h3
            have h27 : 27 ∣ σ 1 (q₁ ^ 8) := by
              rw [show (8 : ℕ) = 2 * e₁ by omega, hσ₁, hq2_3]
              exact dvd_mul_of_dvd_right (by rw [show 27 = 3 ^ 3 by decide]; exact pow_dvd_pow 3 (by omega)) _
            have := Nat.mod_eq_zero_of_dvd h27; omega
          have hpow9 : q₂ ^ b₁ ≤ 9 := by
            rw [hq2_3]; calc 3 ^ b₁ ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) hb1_le2
              _ = 9 := by decide
          exact case_IIIB_EA_er2_branch4a_n480 K hABC hq₀ hq₁ hq₂ he1_3 hσ₁ hmain_full (by omega) hpow9
      · have hb1_0 : b₁ = 0 := by omega
        have hq1_6_lt_q0 : (q₁ : ℝ) ^ 6 < (q₀ : ℝ) := by
          have h1 : q₁ ^ 6 < q₀ := by
            have h := lt_of_le_of_lt (Nat.pow_le_pow_right hq₁.pos (by omega : 6 ≤ 2 * e₁))
              (hσ₁ ▸ prime_pow_lt_sigma_e1o3 hq₁ (by omega : 1 ≤ 2 * e₁))
            rw [hb1_0, pow_zero, mul_one] at h; exact h
          exact_mod_cast h1
        by_cases hbr0 : br = 0
        · have hmain4b : (q₀ : ℝ) ^ 226551 < K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243 := by
            have h := hmain_er2 1 1 (by norm_num) (by norm_num)
              (by rw [hb1_0, hbr0]; simp) (by rw [hbr0]; simp)
            simpa only [one_pow, mul_one] using h
          have hp6 := pow_lt_pow_left₀ hmain4b (by positivity) (by decide : 6 ≠ 0)
          have hq1_pow : ((q₁ : ℝ) ^ 1158243) ^ 6 < (q₀ : ℝ) ^ 1158243 := by
            rw [← pow_mul, mul_comm, pow_mul]; exact pow_lt_pow_left₀ hq1_6_lt_q0 (by positivity) (by decide)
          have h1 : (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 < (q₀ : ℝ) ^ 1158243 * K0 ^ 6935028 := by
            calc (q₀ : ℝ) ^ 1158243 * (q₀ : ℝ) ^ 201063 = ((q₀ : ℝ) ^ 226551) ^ 6 := by rw [← pow_add, ← pow_mul]
              _ < (K0 ^ 1155838 * (q₁ : ℝ) ^ 1158243) ^ 6 := hp6
              _ = K0 ^ 6935028 * ((q₁ : ℝ) ^ 1158243) ^ 6 := by rw [mul_pow, ← pow_mul]
              _ < K0 ^ 6935028 * (q₀ : ℝ) ^ 1158243 := mul_lt_mul_of_pos_left hq1_pow (by positivity)
              _ = (q₀ : ℝ) ^ 1158243 * K0 ^ 6935028 := mul_comm _ _
          have h35 : (q₀ : ℝ) < K0 ^ 35 :=
            lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 201063) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
          exact lt_of_lt_of_le h35 (pow_le_pow_right₀ hK1 (by decide))
        · have hphi5_r : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
            rw [sigma_one_prime_pow hr]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have hq1_dvd_r : q₁ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
            rw [← hphi5_r, hσr]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q₁ har0) _) _
          have hq2_dvd_r : q₂ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
            rw [← hphi5_r, hσr]; exact dvd_mul_of_dvd_right (dvd_pow_self q₂ hbr0) _
          have hq1_gt5 : 5 < q₁ := by
            have h1 : 2 ^ 2 < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_left hq₂.two_le 2)
              (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂.pos (by omega : 2 ≤ 2 * e₂)) hq2_2e2_lt_q1)
            have h2 : q₁ ≠ 5 := by
              intro h5; rw [h5] at hσ₂
              have hq2_3 : 3 ≤ q₂ := by
                by_contra hlt; have h22 : q₂ = 2 := by have := hq₂.two_le; omega
                rw [h22] at hσ₂
                have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_two (2 * e₂)
                have h8le : 2 ^ 3 ≤ 2 ^ (2 * e₂ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                rw [hσ₂] at hgeom; omega
              have h9 : 9 < 5 := calc 9 = 3 ^ 2 := by decide
                _ ≤ q₂ ^ (2 * e₂) := le_trans (Nat.pow_le_pow_left hq2_3 2) (Nat.pow_le_pow_right (by omega) (by omega))
                _ < σ 1 (q₂ ^ (2 * e₂)) := prime_pow_lt_sigma_e1o3 hq₂ (by omega)
                _ = 5 := hσ₂
              omega
            omega
          have _hq1_mod5 : q₁ % 5 = 1 :=
            (cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 q₁ r hq₁ hq1_dvd_r).resolve_left (by omega)
          rcases cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 q₂ r hq₂ hq2_dvd_r with hq2_5 | hq2_mod5
          · exact case_IIIB_EA_er2_branch4a_n480 K hABC hq₀ hq₁ hq₂ he1_3 hσ₁ hmain_full
              (by omega) (by rw [hb1_0, pow_zero]; decide)
          · have he2_5 : 5 ≤ e₂ := by
              have hsum5 : q₁ % 5 = (2 * e₂ + 1) % 5 := by
                have hq2z : (q₂ : ZMod 5) = 1 := by
                  have hme : q₂ ≡ 1 [MOD 5] := by change q₂ % 5 = 1 % 5; simpa using hq2_mod5
                  simpa using (ZMod.natCast_eq_natCast_iff q₂ 1 5).mpr hme
                have hcast : ((∑ i ∈ Finset.range (2 * e₂ + 1), q₂ ^ i : ℕ) : ZMod 5) = ((2 * e₂ + 1 : ℕ) : ZMod 5) := by
                  calc ((∑ i ∈ Finset.range (2 * e₂ + 1), q₂ ^ i : ℕ) : ZMod 5)
                      = ∑ i ∈ Finset.range (2 * e₂ + 1), (q₂ : ZMod 5) ^ i := by push_cast; rfl
                    _ = ∑ _i ∈ Finset.range (2 * e₂ + 1), (1 : ZMod 5) := by
                        refine Finset.sum_congr rfl fun i _ ↦ by rw [hq2z, one_pow]
                    _ = ((2 * e₂ + 1 : ℕ) : ZMod 5) := by simp [Finset.sum_const]
                have hval := congrArg ZMod.val hcast
                rw [ZMod.val_natCast, ZMod.val_natCast, ← sigma_one_prime_pow hq₂, hσ₂] at hval
                exact hval
              omega
            have hq2_10_lt_q1 : (q₂ : ℝ) ^ 10 < (q₁ : ℝ) := by
              exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂.pos (by omega : 10 ≤ 2 * e₂)) hq2_2e2_lt_q1)
            have hsub := real_pow_subst_three_e1o3 hq0_r hq1_r hq2_r hK_pos
              (by decide : 0 < 6) (by decide : 0 < 10) hmain_full hq1_6_lt_q0 hq2_10_lt_q1 (by decide)
            exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 853825) hsub (by decide)

/-- Fermeture `Case III-B` (`c = 1`, `q₁ = σ(q₂^(2e₂))`, `3 ≤ e₁`, `2 ≤ er`) à `N = 480` :
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
theorem alpha_one_omega_three_split_pure_v_c_one_e1_ge_three_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ q₂ r : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, q₂})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    (he1_3 : 3 ≤ P.m.factorization q₁) (her_2 : 2 ≤ P.m.factorization r)
    (hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hv2 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 0)
    (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1)
    (hc1 : (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ = 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hne0r : q₀ ≠ r := fun h ↦ hr_nd (by rw [← h, hpf]; simp)
  have hne1r : q₁ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₁_d)
  have hne2r : q₂ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₂_d)
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₂_m : q₂ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set er := P.m.factorization r
  have he2_1 : 1 ≤ e₂ := (hq₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₂_m)
  have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₁_m hne01.symm
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hq₂_m hne02.symm
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, q₂} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₁_p _) (hsub_of _ hσ1_dvd)
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hq₂_p _) (hsub_of _ hσ2_dvd)
  have hσr_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
  rw [hv1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₁_p), pow_zero, mul_one] at hσ1_eq
  rw [hv2, pow_zero, one_mul, hc1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₂_p),
    pow_zero, mul_one] at hσ2_eq
  rw [hvr, pow_one] at hσr_eq
  set b₁ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set ar := (σ 1 (r ^ (2 * er))).factorization q₁
  set br := (σ 1 (r ^ (2 * er))).factorization q₂
  have hb1_le : b₁ ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hq₁_p _).ne' (index_pos_e1o3 P).ne').mpr hσ1_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [b₁, e₁, e₂] at *; omega
  have hbr_le : br ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hr_p _).ne' (index_pos_e1o3 P).ne').mpr hσr_dvd q₂
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 q₂
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [br, er, e₂] at *; omega
  have hq2_2e2_lt_q1 : q₂ ^ (2 * e₂) < q₁ := hσ2_eq ▸ prime_pow_lt_sigma_e1o3 hq₂_p (by omega)
  have hq2_sq_lt_q1 : (q₂ : ℝ) ^ 2 < (q₁ : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos (by omega : 2 ≤ 2 * e₂)) hq2_2e2_lt_q1)
  have hq1_2e1_sub1_lt_q0 : q₁ ^ (2 * e₁ - 1) < q₀ := by
    have hmul : q₁ * q₁ ^ (2 * e₁ - 1) < q₁ * q₀ := by
      have h1 : q₁ ^ (2 * e₁) < q₀ * q₂ ^ b₁ := hσ1_eq ▸ prime_pow_lt_sigma_e1o3 hq₁_p (by omega)
      have h2 : q₂ ^ b₁ < q₁ := lt_of_le_of_lt (Nat.pow_le_pow_right hq₂_p.pos hb1_le) hq2_2e2_lt_q1
      have h3 : q₀ * q₂ ^ b₁ < q₀ * q₁ := Nat.mul_lt_mul_of_pos_left h2 hq₀_p.pos
      rw [← pow_succ', show (2 * e₁ - 1) + 1 = 2 * e₁ by omega]; linarith
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq1_5_lt_q0 : (q₁ : ℝ) ^ 5 < (q₀ : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 5 ≤ 2 * e₁ - 1)) hq1_2e1_sub1_lt_q0)
  have helim := goormaghtigh_three_prime_elim_e1o3 K hABC 480 (by decide)
    hq₀_p hq₁_p hq₂_p hr_p hne1r hne12 hne2r hσ1_eq hσr_eq
  have hq0_82 : (q₀ : ℝ) < K0 ^ 82 := by
    rcases helim with ⟨hEsh, _⟩ | ⟨hr_sub, hEB⟩
    · have hR_gen := case_IIIB_sigma_r_abc_n480 K hABC hq₀_p hq₁_p hq₂_p hr_p her_2 hσr_eq
      rcases (by omega : 3 ≤ er ∨ er = 2) with her3 | her2
      · exact case_IIIB_EA_er_ge3_n480 K hABC hq₀_p hq₁_p hq₂_p hr_p her3 hq1_5_lt_q0 hq2_sq_lt_q1 hEsh hR_gen
      · have her2' : P.m.factorization r = 2 := her2
        have hEsh2 : (q₀ : ℝ) ^ (480 + 1) <
            2 * K (1 / (480 : ℝ)) ^ 480 * (r : ℝ) ^ (2 * 480 + 3 + 2 * 2) *
              (q₁ : ℝ) ^ (480 + 2) * (if b₁ = br then (1 : ℝ) else (q₂ : ℝ) ^ (480 + 1)) := by
          simpa only [her2', Nat.cast_ofNat] using hEsh
        have hR2 : (r : ℝ) ^ (960 * 2 - 482) <
            K (1 / (480 : ℝ)) ^ 480 * (q₀ : ℝ) ^ 481 * (q₁ : ℝ) ^ 481 *
              (if br = 0 then (1 : ℝ) else (q₂ : ℝ) ^ 481) := by
          simpa only [show er = 2 from her2'] using hR_gen
        have hσr2 : σ 1 (r ^ 4) = q₀ * q₁ ^ ar * q₂ ^ br := by
          simpa only [her2'] using hσr_eq
        exact case_IIIB_EA_er2_n480 K hABC hq₀_p hq₁_p hq₂_p hr_p he1_3 he2_1 hbr_le
          hq2_2e2_lt_q1 hq1_2e1_sub1_lt_q0 hq1_5_lt_q0 hq2_sq_lt_q1 hσ1_eq hσ2_eq hσr2 hEsh2 hR2
    · exact case_IIIB_EB_n480 K hABC hq₀_p hq₁_p hq₂_p hr_p hne1r hb1_le
        hq2_2e2_lt_q1 hq1_5_lt_q0 hq2_sq_lt_q1 hr_sub hEB
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hq2_r : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
  have hrad_eq : radical P.index = q₀ * q₁ * q₂ := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have h10 : ((q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 10 < K0 ^ 1066 := by
    have hq12_10 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 < (q₀ : ℝ) ^ 3 := by
      have hq2_10 : (q₂ : ℝ) ^ 10 < (q₁ : ℝ) ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul]; exact pow_lt_pow_left₀ hq2_sq_lt_q1 (by positivity) (by decide)
      calc ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 = (q₁ : ℝ) ^ 10 * (q₂ : ℝ) ^ 10 := mul_pow _ _ _
        _ < (q₁ : ℝ) ^ 10 * (q₁ : ℝ) ^ 5 := mul_lt_mul_of_pos_left hq2_10 (by positivity)
        _ = ((q₁ : ℝ) ^ 5) ^ 3 := by rw [← pow_add, ← pow_mul]
        _ < (q₀ : ℝ) ^ 3 := pow_lt_pow_left₀ hq1_5_lt_q0 (by positivity) (by decide)
    calc ((q₀ : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 10
        = (q₀ : ℝ) ^ 10 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 10 := by rw [mul_assoc, mul_pow]
      _ < (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 3 := mul_lt_mul_of_pos_left hq12_10 (by positivity)
      _ = (q₀ : ℝ) ^ 13 := by rw [← pow_add]
      _ < (K0 ^ 82) ^ 13 := pow_lt_pow_left₀ hq0_82 (by positivity) (by decide)
      _ = K0 ^ 1066 := by rw [← pow_mul]
  rw [hrad_eq]; push_cast
  exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 10) h10 (by decide)

/-! ### Bloc 3 — Fermeture `Case III-B` (`c = 1, e₁ = 2, q₂ = 31, b₁ = 0`) à `N = 480` -/

/-- Fermeture `Case III-B` pour `e₁ = 2`, `q₂ = 31`, `b₁ = 0`, `q₀ = Φ₅(q₁)` à `N = 480` :
`(radical P.index : ℝ) < K (1 / 480) ^ 51`. -/
theorem alpha_one_omega_three_split_pure_v_c_one_e1_eq2_q2_31_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ q₁ r : ℕ} (_hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hpf : P.index.primeFactors = {q₀, q₁, 31})
    (hne01 : q₀ ≠ q₁) (hne02 : q₀ ≠ 31) (hne12 : q₁ ≠ 31)
    (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
    (he1 : P.m.factorization q₁ = 2) (her : 2 ≤ P.m.factorization r)
    (_hv1 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
    (hv2 : (σ 1 (31 ^ (2 * P.m.factorization 31))).factorization q₀ = 0)
    (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1)
    (hσr_lt_q02 : σ 1 (r ^ (2 * P.m.factorization r)) < q₀ ^ 2)
    (hc1 : (σ 1 (31 ^ (2 * P.m.factorization 31))).factorization q₁ = 1)
    (hq0_eq : q₀ = q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 51 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hK_pos : 0 < K0 := by linarith
  have h31_p : Nat.Prime 31 := by norm_num
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp
  have h31_d : 31 ∈ P.index.primeFactors := by rw [hpf]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
  have hr_nd : r ∉ P.index.primeFactors := (Finset.mem_sdiff.mp hr_pure).2
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hne0r : q₀ ≠ r := fun h ↦ hr_nd (by rw [← h, hpf]; simp)
  have hne1r : q₁ ≠ r := fun h ↦ hr_nd (by rw [← h]; exact hq₁_d)
  have hne2r : (31 : ℕ) ≠ r := fun h ↦ hr_nd (by rw [← h]; exact h31_d)
  have hq₁_m : q₁ ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₁_p, hq₁_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq₁_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  have h31_m : 31 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h31_p, h31_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors h31_d) hd_m2), (m_pos_e1o3 P).ne'⟩
  set e₂ := P.m.factorization 31
  set er := P.m.factorization r
  have he2_1 : 1 ≤ e₂ := (h31_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors h31_m)
  have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd h31_m hne02.symm
  have hσr_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd hr_m hne0r.symm
  have hsub_of : ∀ x : ℕ, x ∣ P.index → x.primeFactors ⊆ {q₀, q₁, 31} := fun x hx p hp ↦ by
    rw [← hpf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hx, (index_pos_e1o3 P).ne'⟩
  have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 h31_p _) (hsub_of _ hσ2_dvd)
  have hσr_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01 hne02 hne12 (sigma_pp_pos_e1o3 hr_p _) (hsub_of _ hσr_dvd)
  rw [hv2, pow_zero, one_mul, hc1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 h31_p),
    pow_zero, mul_one] at hσ2_eq
  rw [hvr, pow_one] at hσr_eq
  have hσ1_0 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ * 31 ^ 0 := by
    rw [he1, show 2 * 2 = 4 by decide, sigma_one_prime_pow hq₁_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    rw [hq0_eq]; ring
  set ar := (σ 1 (r ^ (2 * er))).factorization q₁
  set br := (σ 1 (r ^ (2 * er))).factorization 31
  have hbr_le : br ≤ 2 * e₂ := by
    have h1 := (Nat.factorization_le_iff_dvd (sigma_pp_pos_e1o3 hr_p _).ne' (index_pos_e1o3 P).ne').mpr hσr_dvd 31
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_e1o3 P).ne' (pow_ne_zero 2 (m_pos_e1o3 P).ne')).mpr hd_m2 31
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [br, er, e₂] at *; omega
  have h31_2e2_lt_q1 : 31 ^ (2 * e₂) < q₁ := hσ2_eq ▸ prime_pow_lt_sigma_e1o3 h31_p (by omega)
  have hq1_ge993 : 993 ≤ q₁ := by
    have hsub3 : Finset.range 3 ⊆ Finset.range (2 * e₂ + 1) := Finset.range_mono (by omega)
    have h1 : 993 ≤ σ 1 (31 ^ (2 * e₂)) := by
      rw [sigma_one_prime_pow h31_p]
      calc 993 = ∑ i ∈ Finset.range 3, 31 ^ i := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; norm_num
        _ ≤ ∑ i ∈ Finset.range (2 * e₂ + 1), 31 ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ Nat.zero_le _
    rw [hσ2_eq] at h1; exact h1
  have hq0_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hq1_r : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_p.pos
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_p.pos
  have hq1_4_lt_q0 : (q₁ : ℝ) ^ 4 < (q₀ : ℝ) := by
    have h1 : q₁ ^ 4 < q₀ := by rw [hq0_eq]; omega
    exact_mod_cast h1
  have hq0_lt_2q14 : (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ 4 := by
    have h1 : q₀ < 2 * q₁ ^ 4 := by
      rw [hq0_eq]
      have h2 : q₁ ^ 3 + q₁ ^ 2 + q₁ + 1 < q₁ ^ 4 := by nlinarith
      omega
    exact_mod_cast h1
  have h31_K2 : ((31 : ℕ) : ℝ) < K0 ^ 2 := by
    have : (31 : ℝ) < (10 : ℝ) ^ 2 := by norm_num
    exact lt_trans this (pow_lt_pow_left₀ hK10 (by norm_num) (by decide))
  have hrad_eq : radical P.index = q₀ * q₁ * 31 := by
    unfold radical; rw [hpf, Finset.prod_insert (by simp [hne01, hne02]), Finset.prod_pair hne12]; ring
  have helim := goormaghtigh_three_prime_elim_e1o3 K hABC 480 (by decide)
    hq₀_p hq₁_p h31_p hr_p hne1r hne12 hne2r hσ1_0 hσr_eq
  rcases helim with ⟨_, hEA_imp⟩ | ⟨hr_sub, hEB⟩
  · have hlt_q0 : q₁ ^ ar * 31 ^ br < q₀ := by
      have hmul : q₀ * (q₁ ^ ar * 31 ^ br) < q₀ * q₀ := by
        calc q₀ * (q₁ ^ ar * 31 ^ br) = q₀ * q₁ ^ ar * 31 ^ br := by ring
          _ = σ 1 (r ^ (2 * er)) := hσr_eq.symm
          _ < q₀ ^ 2 := hσr_lt_q02
          _ = q₀ * q₀ := sq q₀
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hEA : (q₀ : ℝ) ^ 479 < K0 ^ 1442 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 := by
      have h1 := hEA_imp hlt_q0
      have hK0_eq : K (1 / ((480 : ℕ) : ℝ)) = K0 := by norm_num [K0]
      have h31_481 : ((31 : ℕ) : ℝ) ^ 481 < K0 ^ 962 := by
        have hp := pow_lt_pow_left₀ h31_K2 (by positivity) (by decide : 481 ≠ 0)
        rwa [← pow_mul, show 2 * 481 = 962 by decide] at hp
      have hrearr : ∀ a b c d : ℝ, a * b * c * d = (a * d) * b * c := fun _ _ _ _ ↦ by ring
      calc (q₀ : ℝ) ^ 479
          = (q₀ : ℝ) ^ (480 - 1) := rfl
        _ < K (1 / ((480 : ℕ) : ℝ)) ^ 480 * (r : ℝ) ^ (2 * 480 + 3) * (q₁ : ℝ) ^ (480 + 2) *
            ((31 : ℕ) : ℝ) ^ (480 + 1) := h1
        _ = K0 ^ 480 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 * ((31 : ℕ) : ℝ) ^ 481 := by rw [hK0_eq]
        _ < K0 ^ 480 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 * K0 ^ 962 :=
            mul_lt_mul_of_pos_left h31_481 (by positivity)
        _ = K0 ^ 1442 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482 := by
            rw [hrearr (K0 ^ 480), ← pow_add]
    have hq0_39 : (q₀ : ℝ) < K0 ^ 39 := by
      rcases (by omega : 3 ≤ er ∨ er = 2) with her3 | her2
      · have hr3_lt_q0 : (r : ℝ) ^ 3 < (q₀ : ℝ) := by
          have hr6 : r ^ 6 < q₀ ^ 2 := by
            calc r ^ 6 ≤ r ^ (2 * er) := Nat.pow_le_pow_right hr_p.pos (by omega)
              _ < σ 1 (r ^ (2 * er)) := prime_pow_lt_sigma_e1o3 hr_p (by omega)
              _ < q₀ ^ 2 := hσr_lt_q02
          have hr3_sq : (r ^ 3) ^ 2 < q₀ ^ 2 := by rw [← pow_mul]; exact hr6
          exact_mod_cast (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le q₀) hr3_sq)
        have h4 := pow_lt_pow_left₀ hEA (by positivity) (by decide : 4 ≠ 0)
        have hr_pow : ((r : ℝ) ^ 963) ^ 4 < (q₀ : ℝ) ^ 1284 := by
          have hrew : ((r : ℝ) ^ 963) ^ 4 = ((r : ℝ) ^ 3) ^ 1284 := by
            rw [← pow_mul, ← pow_mul]
          rw [hrew]; exact pow_lt_pow_left₀ hr3_lt_q0 (by positivity) (by decide)
        have hq1_pow : ((q₁ : ℝ) ^ 482) ^ 4 < (q₀ : ℝ) ^ 482 := by
          have hrew : ((q₁ : ℝ) ^ 482) ^ 4 = ((q₁ : ℝ) ^ 4) ^ 482 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [hrew]; exact pow_lt_pow_left₀ hq1_4_lt_q0 (by positivity) (by decide)
        have h1 : (q₀ : ℝ) ^ 1766 * (q₀ : ℝ) ^ 150 < (q₀ : ℝ) ^ 1766 * K0 ^ 5768 := by
          calc (q₀ : ℝ) ^ 1766 * (q₀ : ℝ) ^ 150 = ((q₀ : ℝ) ^ 479) ^ 4 := by rw [← pow_add, ← pow_mul]
            _ < (K0 ^ 1442 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482) ^ 4 := h4
            _ = K0 ^ 5768 * (((r : ℝ) ^ 963) ^ 4 * ((q₁ : ℝ) ^ 482) ^ 4) := by
                rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
            _ < K0 ^ 5768 * ((q₀ : ℝ) ^ 1284 * (q₀ : ℝ) ^ 482) :=
                mul_lt_mul_of_pos_left (mul_lt_mul'' hr_pow hq1_pow (by positivity) (by positivity)) (by positivity)
            _ = (q₀ : ℝ) ^ 1766 * K0 ^ 5768 := by rw [← pow_add, mul_comm (K0 ^ 5768)]
        exact lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 150) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
      · have har0 : ar = 0 := by
          by_contra har_ne
          have hσr4 : σ 1 (r ^ 4) = q₀ * q₁ ^ ar * 31 ^ br := by
            simpa only [show P.m.factorization r = 2 from her2] using hσr_eq
          have hphi5_r : σ 1 (r ^ 4) = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
            rw [sigma_one_prime_pow hr_p]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have hq1_dvd_r : q₁ ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
            rw [← hphi5_r, hσr4]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q₁ har_ne) _) _
          have hq1_m5 : q₁ % 5 = 1 :=
            (cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.1 q₁ r hq₁_p hq1_dvd_r).resolve_left (by omega)
          have h5dvd : 5 ∣ q₀ := by
            have hm : ∀ k : ℕ, q₁ ^ k % 5 = 1 := fun k ↦ by
              induction k with
              | zero => simp
              | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hq1_m5]
            apply Nat.dvd_of_mod_eq_zero
            rw [hq0_eq]
            calc (q₁ ^ 4 + q₁ ^ 3 + q₁ ^ 2 + q₁ + 1) % 5
                = (q₁ ^ 4 % 5 + q₁ ^ 3 % 5 + q₁ ^ 2 % 5 + q₁ % 5 + 1) % 5 := by
                  simp only [Nat.add_mod, Nat.mod_mod]
              _ = 0 := by rw [hm 4, hm 3, hm 2, hq1_m5]
          have hq0_5 : q₀ = 5 := (hq₀_p.eq_one_or_self_of_dvd 5 h5dvd).resolve_left (by decide) |>.symm
          have h1000 : 1000 < q₀ := by rw [hq0_eq]; nlinarith
          omega
        have hr16_lt_q05 : (r : ℝ) ^ 16 < (q₀ : ℝ) ^ 5 := by
          have hr4_lt : r ^ 4 < q₀ * q₁ := by
            have h1 : r ^ 4 < σ 1 (r ^ (2 * er)) := by
              rw [her2]; exact prime_pow_lt_sigma_e1o3 hr_p (by decide)
            rw [hσr_eq, har0, pow_zero, mul_one] at h1
            have h2 : 31 ^ br < q₁ :=
              lt_of_le_of_lt (Nat.pow_le_pow_right h31_p.pos hbr_le) h31_2e2_lt_q1
            exact lt_trans h1 (Nat.mul_lt_mul_of_pos_left h2 hq₀_p.pos)
          have hr4_r : (r : ℝ) ^ 4 < (q₀ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hr4_lt
          calc (r : ℝ) ^ 16 = ((r : ℝ) ^ 4) ^ 4 := by rw [← pow_mul]
            _ < ((q₀ : ℝ) * (q₁ : ℝ)) ^ 4 := pow_lt_pow_left₀ hr4_r (by positivity) (by decide)
            _ = (q₀ : ℝ) ^ 4 * (q₁ : ℝ) ^ 4 := mul_pow _ _ _
            _ < (q₀ : ℝ) ^ 4 * (q₀ : ℝ) := mul_lt_mul_of_pos_left hq1_4_lt_q0 (by positivity)
            _ = (q₀ : ℝ) ^ 5 := by rw [← pow_succ]
        have h16 := pow_lt_pow_left₀ hEA (by positivity) (by decide : 16 ≠ 0)
        have hr_pow : ((r : ℝ) ^ 963) ^ 16 < (q₀ : ℝ) ^ 4815 := by
          have hrew : ((r : ℝ) ^ 963) ^ 16 = ((r : ℝ) ^ 16) ^ 963 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          rw [hrew, show (4815 : ℕ) = 5 * 963 by decide, pow_mul]
          exact pow_lt_pow_left₀ hr16_lt_q05 (by positivity) (by decide)
        have hq1_pow : ((q₁ : ℝ) ^ 482) ^ 16 < (q₀ : ℝ) ^ 1928 := by
          have hrew : ((q₁ : ℝ) ^ 482) ^ 16 = ((q₁ : ℝ) ^ 4) ^ 1928 := by
            rw [← pow_mul, ← pow_mul]
          rw [hrew]; exact pow_lt_pow_left₀ hq1_4_lt_q0 (by positivity) (by decide)
        have h1 : (q₀ : ℝ) ^ 6743 * (q₀ : ℝ) ^ 921 < (q₀ : ℝ) ^ 6743 * K0 ^ 23072 := by
          calc (q₀ : ℝ) ^ 6743 * (q₀ : ℝ) ^ 921 = ((q₀ : ℝ) ^ 479) ^ 16 := by rw [← pow_add, ← pow_mul]
            _ < (K0 ^ 1442 * (r : ℝ) ^ 963 * (q₁ : ℝ) ^ 482) ^ 16 := h16
            _ = K0 ^ 23072 * (((r : ℝ) ^ 963) ^ 16 * ((q₁ : ℝ) ^ 482) ^ 16) := by
                rw [mul_pow, mul_pow, ← pow_mul, mul_assoc]
            _ < K0 ^ 23072 * ((q₀ : ℝ) ^ 4815 * (q₀ : ℝ) ^ 1928) :=
                mul_lt_mul_of_pos_left (mul_lt_mul'' hr_pow hq1_pow (by positivity) (by positivity)) (by positivity)
            _ = (q₀ : ℝ) ^ 6743 * K0 ^ 23072 := by rw [← pow_add, mul_comm (K0 ^ 23072)]
        have h26 : (q₀ : ℝ) < K0 ^ 26 :=
          lt_pow_of_pow_lt_pow_e1o3 hK1 (by decide : 0 < 921) (lt_of_mul_lt_mul_left h1 (by positivity)) (by decide)
        exact lt_of_lt_of_le h26 (pow_le_pow_right₀ hK1 (by decide))
    have hq1_10 : (q₁ : ℝ) < K0 ^ 10 :=
      lt_pow_of_pow_lt_pow_e1o3 (E := 10) hK1 (by decide : 0 < 4) (lt_trans hq1_4_lt_q0 hq0_39) (by decide)
    rw [hrad_eq]; push_cast
    calc (q₀ : ℝ) * (q₁ : ℝ) * ((31 : ℕ) : ℝ)
        < K0 ^ 39 * K0 ^ 10 * K0 ^ 2 :=
          mul_lt_mul'' (mul_lt_mul'' hq0_39 hq1_10 (by positivity) (by positivity)) h31_K2
            (by positivity) (by positivity)
      _ = K0 ^ 51 := by rw [← pow_add, ← pow_add]
  · have hr_lt_q1 : (r : ℝ) < (q₁ : ℝ) := by
      have hmin : 0 - min 0 br = 0 := by omega
      rw [hmin, pow_zero, mul_one] at hr_sub
      exact_mod_cast (by omega : r < q₁)
    have hEB' : (q₀ : ℝ) ^ 480 < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * ((31 : ℕ) : ℝ) ^ 481 := by
      have hmin : 0 - min 0 br + (480 + 1) = 481 := by omega
      have hK0_eq : K (1 / ((480 : ℕ) : ℝ)) = K0 := by norm_num [K0]
      rw [hmin, hK0_eq] at hEB
      exact hEB
    have hq1_475 : (q₁ : ℝ) ^ 475 < K0 ^ 1442 := by
      have h31_481 : ((31 : ℕ) : ℝ) ^ 481 < K0 ^ 962 := by
        have hp := pow_lt_pow_left₀ h31_K2 (by positivity) (by decide : 481 ≠ 0)
        rwa [← pow_mul, show 2 * 481 = 962 by decide] at hp
      have hr_482 : (r : ℝ) ^ 482 < (q₁ : ℝ) ^ 482 := pow_lt_pow_left₀ hr_lt_q1 (by positivity) (by decide)
      have hrearr : ∀ a b c d : ℝ, a * b * c * d = (a * d) * (b * c) := fun _ _ _ _ ↦ by ring
      have h1 : (q₁ : ℝ) ^ 1445 * (q₁ : ℝ) ^ 475 < (q₁ : ℝ) ^ 1445 * K0 ^ 1442 := by
        calc (q₁ : ℝ) ^ 1445 * (q₁ : ℝ) ^ 475 = ((q₁ : ℝ) ^ 4) ^ 480 := by rw [← pow_add, ← pow_mul]
          _ < (q₀ : ℝ) ^ 480 := pow_lt_pow_left₀ hq1_4_lt_q0 (by positivity) (by decide)
          _ < K0 ^ 480 * (r : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * ((31 : ℕ) : ℝ) ^ 481 := hEB'
          _ < K0 ^ 480 * (q₁ : ℝ) ^ 482 * (q₁ : ℝ) ^ 963 * K0 ^ 962 :=
              mul_lt_mul'' (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr_482 (by positivity)) (by positivity))
                h31_481 (by positivity) (by positivity)
          _ = (q₁ : ℝ) ^ 1445 * K0 ^ 1442 := by
              rw [hrearr (K0 ^ 480), ← pow_add K0, ← pow_add (q₁ : ℝ), mul_comm (K0 ^ 1442)]
      exact lt_of_mul_lt_mul_left h1 (by positivity)
    have hq1_4 : (q₁ : ℝ) < K0 ^ 4 :=
      lt_pow_of_pow_lt_pow_e1o3 (E := 4) hK1 (by decide : 0 < 475) hq1_475 (by decide)
    have hq0_17 : (q₀ : ℝ) < K0 ^ 17 := by
      have h2K : (2 : ℝ) < K0 := by linarith
      calc (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ 4 := hq0_lt_2q14
        _ < K0 * (K0 ^ 4) ^ 4 := mul_lt_mul'' h2K (pow_lt_pow_left₀ hq1_4 (by positivity) (by decide))
            (by positivity) (by positivity)
        _ = K0 ^ 17 := by rw [← pow_mul, ← pow_succ']
    rw [hrad_eq]; push_cast
    have h23 : (q₀ : ℝ) * (q₁ : ℝ) * ((31 : ℕ) : ℝ) < K0 ^ 23 := by
      calc (q₀ : ℝ) * (q₁ : ℝ) * ((31 : ℕ) : ℝ)
          < K0 ^ 17 * K0 ^ 4 * K0 ^ 2 :=
            mul_lt_mul'' (mul_lt_mul'' hq0_17 hq1_4 (by positivity) (by positivity)) h31_K2
              (by positivity) (by positivity)
        _ = K0 ^ 23 := by rw [← pow_add, ← pow_add]
    exact lt_of_lt_of_le h23 (pow_le_pow_right₀ hK1 (by decide))

/-! ### Bloc 4 — Fermeture unifiée `100 %` (`g = 1 ∨ q₀ % 3 = 2`) à `N = 480` & Finitude 4-variantes -/

/-- Fermeture unifiée `100 %` de `P.α = 1, ω(d) = 3, e₀ = 1` pour `g = 1` et TOUT `q₀ % 3 = 2`
(`q₀ % 12 = 11` ET `q₀ % 12 = 5`) sous `EffectiveABC` seul à `N = 480` :
`(radical P.index : ℝ) < K (1 / 480) ^ 107`. -/
theorem alpha_one_omega_three_e0_one_mod3_eq2_or_g1_complete_n480_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1)
    (hcond : eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2) :
    (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107 := by
  set K0 := K (1 / (480 : ℝ))
  have hK10 : (10 : ℝ) < K0 := ten_lt_K_480_e1o3 K hABC
  have hK1 : (1 : ℝ) ≤ K0 := by linarith
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hT17 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₀_m hp_dvd he0
  have hq₀_d : q₀ ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq₀_p, (hq₀_p.dvd_iff_one_le_factorization (index_pos_e1o3 P).ne').mpr (by omega), (index_pos_e1o3 P).ne'⟩
  have hq0_mod3 : q₀ % 3 = 2 := by
    rcases hcond with hg1 | hm3
    · have h11 := (alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀_m hp_dvd he0 hg1).2.2.2.2 (by omega) |>.1
      omega
    · exact hm3
  have hno_phi3 : ∀ x : ℕ, ¬ (q₀ ∣ x ^ 2 + x + 1) :=
    not_dvd_phi3_of_prime_mod_three_eq_two hq₀_p hq0_mod3
  have he_ge2_of_dvd : ∀ q ∈ P.m.primeFactors, q₀ ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
      2 ≤ P.m.factorization q := by
    intro q hq_m hdvd
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    have hge1 : 1 ≤ P.m.factorization q :=
      (hq_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
    by_contra hlt2
    have he1 : P.m.factorization q = 1 := by omega
    rw [he1, mul_one, sigma_one_prime_pow hq_p] at hdvd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hdvd
    exact hno_phi3 q (by convert hdvd using 1; ring)
  have hcard_er : (P.index.primeFactors.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
  obtain ⟨q₁, q₂, hne12, her_eq⟩ := Finset.card_eq_two.mp hcard_er
  have hq₁_er : q₁ ∈ P.index.primeFactors.erase q₀ := by rw [her_eq]; simp
  have hq₂_er : q₂ ∈ P.index.primeFactors.erase q₀ := by rw [her_eq]; simp
  have hne01 : q₀ ≠ q₁ := (Finset.mem_erase.mp hq₁_er).1.symm
  have hne02 : q₀ ≠ q₂ := (Finset.mem_erase.mp hq₂_er).1.symm
  have hq₁_d : q₁ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₁_er).2
  have hq₂_d : q₂ ∈ P.index.primeFactors := (Finset.mem_erase.mp hq₂_er).2
  have hpf : P.index.primeFactors = {q₀, q₁, q₂} := by
    rw [← Finset.insert_erase hq₀_d, her_eq]
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ by
    have hx_p := Nat.prime_of_mem_primeFactors hx
    exact Nat.mem_primeFactors.mpr ⟨hx_p, hx_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd_m2), (m_pos_e1o3 P).ne'⟩
  have hq₁_m : q₁ ∈ P.m.primeFactors := hd_sub_m hq₁_d
  have hq₂_m : q₂ ∈ P.m.primeFactors := hd_sub_m hq₂_d
  have hT1 := alpha_one_e0_one_all_g_pure_v_val_sum_le_one hodd hperf P hα1 hq₀_m hp_dvd he0
  set v₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀
  set v₂ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀
  set Vp := ∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
    (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
  have hVp_le1 : Vp ≤ 1 := hT1.2.2.2.1
  have hsum_tot : Vp + (v₁ + v₂) = 2 := by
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
    have hidx : (∑ r ∈ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) = v₁ + v₂ := by
      rw [hpf, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12,
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 hq₀_p), zero_add]
    omega
  have hcaseIII : ∀ (a₁ a₂ : ℕ),
      P.index.primeFactors = {q₀, a₁, a₂} → q₀ ≠ a₁ → q₀ ≠ a₂ → a₁ ≠ a₂ →
      (σ 1 (a₁ ^ (2 * P.m.factorization a₁))).factorization q₀ = 1 →
      (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization q₀ = 0 →
      Vp = 1 → (radical P.index : ℝ) < K0 ^ 107 := by
    intro a₁ a₂ hpf' hne01' hne02' hne12' hva1 hva2 hVp1
    have ha₁_d : a₁ ∈ P.index.primeFactors := by rw [hpf']; simp
    have ha₂_d : a₂ ∈ P.index.primeFactors := by rw [hpf']; simp
    have ha₁_m : a₁ ∈ P.m.primeFactors := hd_sub_m ha₁_d
    have ha₂_m : a₂ ∈ P.m.primeFactors := hd_sub_m ha₂_d
    have ha₁_p : a₁.Prime := Nat.prime_of_mem_primeFactors ha₁_m
    have ha₂_p : a₂.Prime := Nat.prime_of_mem_primeFactors ha₂_m
    have hea1 : 2 ≤ P.m.factorization a₁ :=
      he_ge2_of_dvd a₁ ha₁_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 ha₁_p _).ne').mpr (by omega))
    obtain ⟨r, hr_pure, hr_ne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : Vp ≠ 0)
    have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr_pure).1
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hvr_ge1 : 1 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by omega
    have hvr_le1 : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤ 1 := by
      have hle : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ ≤ Vp :=
        Finset.single_le_sum (f := fun x ↦ (σ 1 (x ^ (2 * P.m.factorization x))).factorization q₀)
          (fun _ _ ↦ Nat.zero_le _) hr_pure
      omega
    have hvr1 : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1 := by omega
    have her2 : 2 ≤ P.m.factorization r :=
      he_ge2_of_dvd r hr_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 hr_p _).ne').mpr (by omega))
    set c := (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization a₁
    have hσ2_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd ha₂_m hne02'.symm
    have hsub2 : (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).primeFactors ⊆ {q₀, a₁, a₂} := fun x hx ↦ by
      rw [← hpf']
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, dvd_trans (Nat.dvd_of_mem_primeFactors hx) hσ2_dvd, (index_pos_e1o3 P).ne'⟩
    have hσ2_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01' hne02' hne12' (sigma_pp_pos_e1o3 ha₂_p _) hsub2
    rw [hva2, pow_zero, one_mul, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 ha₂_p),
      pow_zero, mul_one] at hσ2_eq
    have hc_ge1 : 1 ≤ c := by
      by_contra hz
      have h0 : c = 0 := by omega
      rw [show (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization a₁ = 0 from h0, pow_zero] at hσ2_eq
      have he2_pos : 1 ≤ P.m.factorization a₂ :=
        (ha₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors ha₂_m)
      have := prime_pow_lt_sigma_e1o3 ha₂_p (by omega : 1 ≤ 2 * P.m.factorization a₂)
      have := pow_pos ha₂_p.pos (2 * P.m.factorization a₂); omega
    rcases (by omega : 2 ≤ c ∨ c = 1) with hc2 | hc1
    · exact lt_of_lt_of_le
        (alpha_one_omega_three_split_pure_v_ge_two_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd
          hpf' hne01' hne02' hne12' hr_pure hea1 her2 hva1 hva2 hvr1 (hT1.2.2.1 r hr_pure).2 hc2)
        (pow_le_pow_right₀ hK1 (by decide))
    · rcases (by omega : 3 ≤ P.m.factorization a₁ ∨ P.m.factorization a₁ = 2) with hea1_3 | hea1_2
      · exact alpha_one_omega_three_split_pure_v_c_one_e1_ge_three_n480_abc K hABC P hα1 hq₀_m hp_dvd
          hpf' hne01' hne02' hne12' hr_pure hea1_3 her2 hva1 hva2 hvr1 hc1
      · have hσ1_dvd := sigma_prime_pow_dvd_index_of_ne_q0_e1o3 P hα1 hq₀_m hp_dvd ha₁_m hne01'.symm
        have hsub1 : (σ 1 (a₁ ^ (2 * P.m.factorization a₁))).primeFactors ⊆ {q₀, a₁, a₂} := fun x hx ↦ by
          rw [← hpf']
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, dvd_trans (Nat.dvd_of_mem_primeFactors hx) hσ1_dvd, (index_pos_e1o3 P).ne'⟩
        have hσ1_eq := sigma_prime_pow_eq_three_primes_e1o3 hne01' hne02' hne12' (sigma_pp_pos_e1o3 ha₁_p _) hsub1
        rw [hva1, pow_one, Nat.factorization_eq_zero_of_not_dvd (not_dvd_sigma_self_e1o3 ha₁_p), pow_zero, mul_one] at hσ1_eq
        rw [show (σ 1 (a₂ ^ (2 * P.m.factorization a₂))).factorization a₁ = 1 from hc1, pow_one] at hσ2_eq
        have ha₁_odd : Odd a₁ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ha₁_m) hm_n)
        have ha₂_odd : Odd a₂ := odd_of_dvd_odd_e1o3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors ha₂_m) hm_n)
        have he2_pos : 1 ≤ P.m.factorization a₂ :=
          (ha₂_p.dvd_iff_one_le_factorization (m_pos_e1o3 P).ne').mp (Nat.dvd_of_mem_primeFactors ha₂_m)
        rcases (by have := Nat.odd_iff.mp hq₀_odd; omega : q₀ % 4 = 3 ∨ q₀ % 4 = 1) with hq0_4 | hq0_4
        · exact False.elim (cyclotomic_phi5_phi7_phi9_pure_nat_obstructions.2.2.2.2.2
            a₁ a₂ (P.m.factorization a₂) ((σ 1 (a₁ ^ (2 * P.m.factorization a₁))).factorization a₂) q₀
            ha₁_p ha₂_p ha₁_odd ha₂_odd he2_pos hσ2_eq.symm hq₀_p hq0_4 (by simpa only [hea1_2] using hσ1_eq))
        · have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
          set g := eulerGeneratorCofactor P q₀
          have hg_mod4 : g % 4 = 3 := by
            have h := hstruct.2.2.2.2.2.2.2.2.2.2.1 hq0_4
            rw [he0] at h; exact h
          have hg1 : 1 < g := by omega
          have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
            have h := hstruct.2.1
            rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
            linarith
          have hg_dvd : g ∣ q₀ ^ 2 + q₀ + 1 := ⟨P.p, hpg.symm⟩
          have hg_sub : g.primeFactors ⊆ {a₁, a₂} := by
            intro p hp
            have hp_p := Nat.prime_of_mem_primeFactors hp
            have hp_d : p ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hp_p, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hstruct.2.2.2.2.2.1, (index_pos_e1o3 P).ne'⟩
            rw [hpf', Finset.mem_insert] at hp_d
            rcases hp_d with hp_eq | hp_a
            · exfalso
              apply hp_p.not_dvd_one
              rw [← hstruct.2.2.2.1]
              exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hp_eq ▸ dvd_rfl)
            · exact hp_a
          have hσ1_4 : σ 1 (a₁ ^ 4) = q₀ * a₂ ^ ((σ 1 (a₁ ^ (2 * P.m.factorization a₁))).factorization a₂) := by
            simpa only [hea1_2] using hσ1_eq
          obtain ⟨_, hq0_eq, ha2_31⟩ := mod3_eq2_e1_eq2_forces_b1_zero_and_q2_eq31_pure_nat
            hq₀_p ha₁_p ha₂_p ha₁_odd ha₂_odd he2_pos hq0_mod3 hσ2_eq.symm hσ1_4 hg1 hg_dvd hg_sub
          subst ha2_31
          exact lt_of_lt_of_le
            (alpha_one_omega_three_split_pure_v_c_one_e1_eq2_q2_31_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd
              hpf' hne01' hne02' hne12' hr_pure hea1_2 her2 hva1 hva2 hvr1 (hT1.2.2.1 r hr_pure).2 hc1 hq0_eq)
            (pow_le_pow_right₀ hK1 (by decide))
  rcases (by omega :
      (v₁ = 2 ∧ v₂ = 0) ∨ (v₁ = 0 ∧ v₂ = 2) ∨ (v₁ = 1 ∧ v₂ = 1) ∨
      (v₁ = 1 ∧ v₂ = 0 ∧ Vp = 1) ∨ (v₁ = 0 ∧ v₂ = 1 ∧ Vp = 1)) with
      ⟨hv1_2, hv2_0⟩ | ⟨hv1_0, hv2_2⟩ | ⟨hv1_1, hv2_1⟩ | ⟨hv1_1, hv2_0, hVp1⟩ | ⟨hv1_0, hv2_1, hVp1⟩
  · have hq0_sq : q₀ ^ 2 ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
      (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₁_m) _).ne').mpr (by omega)
    have hno_q2 : ¬ q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
      have := (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₂_m) _).ne').mp hd; omega
    have he1 : 2 ≤ P.m.factorization q₁ := he_ge2_of_dvd q₁ hq₁_m (dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq)
    exact lt_of_lt_of_le
      (alpha_one_omega_three_case_I_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd hpf hne01 hne02 hne12 he1 hq0_sq hno_q2)
      (pow_le_pow_right₀ hK1 (by decide))
  · have hpf' : P.index.primeFactors = {q₀, q₂, q₁} := by rw [hpf]; ext x; simp [or_comm]
    have hq0_sq : q₀ ^ 2 ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) :=
      (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₂_m) _).ne').mpr (by omega)
    have hno_q1 : ¬ q₀ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
      have := (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₁_m) _).ne').mp hd; omega
    have he2 : 2 ≤ P.m.factorization q₂ := he_ge2_of_dvd q₂ hq₂_m (dvd_trans (dvd_pow_self q₀ (by decide)) hq0_sq)
    exact lt_of_lt_of_le
      (alpha_one_omega_three_case_I_n480_abc K hABC hodd P hα1 hq₀_m hp_dvd hpf' hne02 hne01 hne12.symm he2 hq0_sq hno_q1)
      (pow_le_pow_right₀ hK1 (by decide))
  · have he1 : 2 ≤ P.m.factorization q₁ :=
      he_ge2_of_dvd q₁ hq₁_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₁_m) _).ne').mpr (by omega))
    have he2 : 2 ≤ P.m.factorization q₂ :=
      he_ge2_of_dvd q₂ hq₂_m ((hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1o3 (Nat.prime_of_mem_primeFactors hq₂_m) _).ne').mpr (by omega))
    exact lt_of_lt_of_le
      (alpha_one_omega_three_split_on_index_n480_abc K hABC P hα1 hq₀_m hp_dvd hpf hne01 hne02 hne12 he1 he2 hv1_1 hv2_1)
      (pow_le_pow_right₀ hK1 (by decide))
  · exact hcaseIII q₁ q₂ hpf hne01 hne02 hne12 hv1_1 hv2_0 hVp1
  · have hpf' : P.index.primeFactors = {q₀, q₂, q₁} := by rw [hpf]; ext x; simp [or_comm]
    exact hcaseIII q₂ q₁ hpf' hne02 hne01 hne12.symm hv2_1 hv1_0 hVp1

/-- Finitude 4-variantes *abc* (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`, zéro `Poly = 0`)
de `P.α = 1 ∧ omega P.index = 3 ∧ P.m.factorization q₀ = 1 ∧ (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2)`. -/
theorem alpha_one_omega_three_e0_one_mod3_eq2_or_g1_finite_of_abc :
    let S_cap : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧
        omega P.index = 3 ∧
        ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧
          (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_cap, ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = 3 →
        (∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ = 1 ∧ (eulerGeneratorCofactor P q₀ = 1 ∨ q₀ % 3 = 2)) →
        (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 107) ∧
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (ABCConjectureStmt → S_cap.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite) := by
  intro S_cap
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_cap, n < B) ∧ S_cap.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt (K (1 / (480 : ℝ)) ^ 107)
    obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
    have hlt : ∀ n ∈ S_cap, n < B := by
      rintro n ⟨hodd, hperf, P, hα1, hω3, q₀, hq₀_m, hp_dvd, he0, hcond⟩
      have hrad := alpha_one_omega_three_e0_one_mod3_eq2_or_g1_complete_n480_abc
        K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0 hcond
      have hrad_le : radical P.index ≤ R := Nat.le_of_lt (by exact_mod_cast (lt_trans hrad hR))
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P hα1 hω3 ⟨q₀, hq₀_m, hp_dvd, he0, hcond⟩ ↦
      alpha_one_omega_three_e0_one_mod3_eq2_or_g1_complete_n480_abc
        K hABC hn.1 hn.2.1 P hα1 hω3 hq₀_m hp_dvd he0 hcond,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_e1o3 hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

end Strategy.Proofs
end
