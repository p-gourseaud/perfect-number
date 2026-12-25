module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBDrisDeepClosure
public import Strategy.Proofs.LockCZeroPolyDeepClosure
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.EulerExponent

/-!
# Lock B (`α = 5`) — Total 100% 0-`Poly` Annihilation (`6 → 5` Flat Locks in Part A)

Standalone Lean `v4.37.0` module (`0 sorry`, `0 axiom`, `0 native_decide`, `0 instance` [`IMP-06`], anti-`IMP-12`):
`p - 1 = 2 * w ^ 2` (`2 ∣ w`), sharpened Euler-*abc* (`6^97`), uniform `ResLockBAlpha5` bound `(n : ℝ) < K (1 / 96) ^ 714`,
Ochem–Rao impossibility, `6 → 5` flat locks in Part A under `EffectiveABC`, lock-free `α = 5` finiteness under `ABC`, and anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private Helpers (`_lb5tk`) -/

private theorem m_pos_lb5tk {n : ℕ} (P : OddPerfectParams n) : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem nineteen_lt_K_96_lb5tk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : (19 : ℝ) < K (1 / 96) := by
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 96) (by norm_num)
  have hrad : radical (1 * 4374 * 4375) ≤ 210 := radical_le_of_primeFactors_dvd (by decide) fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ 2 * 3 ^ 7 * 5 ^ 4 * 7 := by simpa only [show 1 * 4374 * 4375 = 2 * 3 ^ 7 * 5 ^ 4 * 7 by decide] using Nat.dvd_of_mem_primeFactors hr
    exact (hrp.dvd_mul.mp hrd).elim (fun h1 ↦ (hrp.dvd_mul.mp h1).elim (fun h2 ↦ (hrp.dvd_mul.mp h2).elim
      (fun h ↦ dvd_trans h (by decide)) (fun h ↦ dvd_trans (hrp.dvd_of_dvd_pow h) (by decide))) (fun h ↦ dvd_trans (hrp.dvd_of_dvd_pow h) (by decide))) (fun h ↦ dvd_trans h (by decide))
  have h1 : (4375 : ℝ) < K (1 / 96) * (210 : ℝ) ^ (97 / 96 : ℝ) := lt_of_lt_of_le (hK 1 4374 4375 (by decide) (by decide) (by decide) (Nat.coprime_one_left 4374))
    (mul_le_mul_of_nonneg_left (by rw [show (1 : ℝ) + 1 / 96 = 97 / 96 by norm_num]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by norm_num)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
  rw [mul_pow, ← Real.rpow_natCast ((210 : ℝ) ^ (97 / 96 : ℝ)) 96, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 210),
    show (97 / 96 : ℝ) * ((96 : ℕ) : ℝ) = ((97 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have h19 : (19 : ℝ) ^ 96 * (210 : ℝ) ^ 97 < (4375 : ℝ) ^ 96 := calc
    (19 : ℝ) ^ 96 * (210 : ℝ) ^ 97 = 210 * ((19 * 210 : ℝ) ^ 8) ^ 12 := by rw [← pow_mul, mul_pow, mul_left_comm, ← pow_succ']
    _ < (2 : ℝ) ^ 12 * ((19 * 210 : ℝ) ^ 8) ^ 12 := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = (2 * (19 * 210 : ℝ) ^ 8) ^ 12 := by rw [← mul_pow]
    _ < ((4375 : ℝ) ^ 8) ^ 12 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
    _ = (4375 : ℝ) ^ 96 := by rw [← pow_mul]
  exact lt_of_pow_lt_pow_left₀ 96 hK_pos.le (lt_of_mul_lt_mul_right (lt_trans h19 hpow) (by positivity))

private theorem three_pow_97_lt_K_37_lb5tk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : (3 : ℝ) ^ 97 < K (1 / 96) ^ 37 := by
  have h96 : (3 : ℝ) ^ 96 < (19 : ℝ) ^ 36 := by
    rw [show (3 : ℝ) ^ 96 = ((3 : ℝ) ^ 8) ^ 12 by rw [← pow_mul], show (19 : ℝ) ^ 36 = ((19 : ℝ) ^ 3) ^ 12 by rw [← pow_mul]]; exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
  exact lt_trans (by rw [pow_succ' (3 : ℝ) 96, pow_succ' (19 : ℝ) 36]; exact mul_lt_mul'' (by norm_num) h96 (by positivity) (by positivity))
    (pow_lt_pow_left₀ (nineteen_lt_K_96_lb5tk K hABC) (by positivity) (by decide))

private theorem prod_pow_dvd_lb5tk {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ) (hpr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) : (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (Nat.Coprime.prod_right fun q hq ↦ ((Nat.coprime_primes (hpr a (Finset.mem_insert_self a s)) (hpr q (Finset.mem_insert_of_mem hq))).mpr fun h ↦ ha (h ▸ hq)).pow _ _).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s)) (ih (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)) fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private theorem q_pow_pred_dvd_km_lb5tk {n q : ℕ} (P : OddPerfectParams n) (hqm : q ∈ P.m.primeFactors) : q ^ (P.m.factorization q - 1) ∣ P.m / radical P.m := by
  have hrad := radical_dvd_self (m_pos_lb5tk P).ne'; have hkm : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd (m_pos_lb5tk P) hrad.1) hrad.2
  have hrf : (radical P.m).factorization q = 1 := by
    unfold radical; rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero,
      Finset.sum_congr rfl fun r hr ↦ by rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply], Finset.sum_ite_eq]; simp only [hqm, ↓reduceIte]
  have hsum : (radical P.m).factorization q + (P.m / radical P.m).factorization q = P.m.factorization q := by rw [← add_apply, ← Nat.factorization_mul hrad.2.ne' hkm.ne', Nat.mul_div_cancel' hrad.1]
  rw [(Nat.prime_of_mem_primeFactors hqm).pow_dvd_iff_le_factorization hkm.ne']; omega

private theorem n_lt_K714_of_p_pow_lt_lb5tk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n D E : ℕ} (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) (hD : 0 < D) (hDE : 15 * E ≤ 714 * D) (hpD : (P.p : ℝ) ^ D < K (1 / 96) ^ E) : (n : ℝ) < K (1 / 96) ^ 714 := by
  have hK1 : 1 < K (1 / 96) := by linarith [nineteen_lt_K_96_lb5tk K hABC]
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by exact_mod_cast (show n < P.p ^ 15 from calc n = P.p ^ 5 * P.m ^ 2 := by conv_lhs => rw [P.hn_eq, hα5]
    _ < P.p ^ 5 * (P.p ^ 5) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos 5)
    _ = P.p ^ 15 := by ring)
  exact lt_of_pow_lt_pow_left₀ D (by positivity) (calc (n : ℝ) ^ D < ((P.p : ℝ) ^ 15) ^ D := pow_lt_pow_left₀ hn15 (Nat.cast_nonneg _) hD.ne'
    _ = ((P.p : ℝ) ^ D) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (K (1 / 96) ^ E) ^ 15 := pow_lt_pow_left₀ hpD (by positivity) (by decide)
    _ = K (1 / 96) ^ (15 * E) := by rw [← pow_mul, mul_comm]
    _ ≤ K (1 / 96) ^ (714 * D) := pow_le_pow_right₀ hK1.le hDE
    _ = (K (1 / 96) ^ 714) ^ D := by rw [← pow_mul])

private theorem radical_index_le_m_lb5tk {n : ℕ} (P : OddPerfectParams n) : radical P.index ≤ P.m :=
  radical_le_of_primeFactors_dvd (m_pos_lb5tk P) fun r hr ↦ ((Nat.prime_of_mem_primeFactors hr).dvd_mul.mp (Nat.dvd_of_mem_primeFactors hr)).elim
    (fun hrs ↦ dvd_trans hrs ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩)
    (fun hru2 ↦ dvd_trans ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow hru2) ⟨P.s * P.v, by dsimp only [OddPerfectParams.m]; ring⟩)

/-! ### Block 1 (`L1`) — Reciprocal `Φ₃`-Minus Vieta Jumping (`p - 1 = 2 * w ^ 2`, `2 ∣ w`) -/

/-- **Block 1 (`L1`)**: Reciprocal `Φ₃`-minus Vieta jumping + mod-5 obstruction forces `p - 1 = 2 * w ^ 2` (`2 ∣ w`). -/
theorem p_sub_one_eq_two_mul_sq_of_vieta_minus {p q : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hq : q.Prime) (hcop : Nat.Coprime p q)
    (hp_dvd : p ∣ q ^ 2 + q + 1) (hq_dvd : q ∣ p ^ 2 - p + 1) :
    ∃ w : ℕ, 1 ≤ w ∧ 2 ∣ w ∧ p - 1 = 2 * w ^ 2 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h3 := ((reciprocal_phi3_vieta_jumping_pure_nat hp.one_le hq.one_le hcop hp_dvd).2 hq_dvd).1
  have h3Z : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 - (p : ℤ) + (q : ℤ) + 1 = 3 * (p : ℤ) * (q : ℤ) := by zify [show p ≤ p ^ 2 + q ^ 2 by nlinarith only [hp5]] at h3; linarith
  set a := p - 1; set b := 5 * p + 3; set t := (2 * (q : ℤ) - 3 * (p : ℤ) + 1).natAbs; set g := Nat.gcd a b; set A := a / g; set B := b / g
  have hab_sq : a * b = t ^ 2 := by
    exact_mod_cast (show ((a * b : ℕ) : ℤ) = ((t ^ 2 : ℕ) : ℤ) by
      rw [show ((t ^ 2 : ℕ) : ℤ) = (2 * (q : ℤ) - 3 * (p : ℤ) + 1) ^ 2 by dsimp only [t]; rw [Nat.cast_pow, Int.natAbs_sq], Nat.cast_mul]
      dsimp only [a, b]; zify [hp.one_le]; linear_combination -4 * h3Z)
  have hb_eq : b = 5 * a + 8 := by dsimp only [a, b]; omega
  have h4_g : 4 ∣ g := Nat.dvd_gcd (by dsimp only [a]; omega) (by rw [hb_eq]; exact dvd_add (dvd_mul_of_dvd_right (by dsimp only [a]; omega) 5) (by decide))
  have hg_8 : g ∣ 8 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) 5)).mp (hb_eq ▸ Nat.gcd_dvd_right a b)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_8 (by decide); have hcop_AB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hA_eq : g * A = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b); have hB_eq : g * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  obtain ⟨s, hs⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (⟨A * B, by rw [← hab_sq, ← hA_eq, ← hB_eq]; ring⟩ : g ^ 2 ∣ t ^ 2)
  have hAB_sq : A * B = s ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (calc g ^ 2 * (A * B) = (g * A) * (g * B) := by ring
    _ = g ^ 2 * s ^ 2 := by rw [hA_eq, hB_eq, hab_sq, hs]; ring)
  obtain ⟨u₀, hu₀⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd A B) by change IsUnit (Nat.gcd A B); rw [hcop_AB.gcd_eq_one]; exact isUnit_one) hAB_sq
  obtain ⟨v₀, hv₀⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (gcd B A) by change IsUnit (Nat.gcd B A); rw [hcop_AB.symm.gcd_eq_one]; exact isUnit_one) (mul_comm A B ▸ hAB_sq)
  rcases (show g = 4 ∨ g = 8 by have := Nat.le_of_dvd (by decide) hg_8; rcases h4_g with ⟨k, hk⟩; omega) with hg4 | hg8
  · exfalso
    have hmod : (v₀ % 5) * (v₀ % 5) % 5 = 2 := by
      have : 4 * v₀ ^ 2 = 5 * (4 * u₀ ^ 2) + 8 := by rw [← hu₀, ← hv₀, ← hg4, hA_eq, hB_eq, hb_eq]
      have h2 : v₀ ^ 2 % 5 = 2 := by omega
      rwa [sq, Nat.mul_mod] at h2
    have hv5 : v₀ % 5 < 5 := Nat.mod_lt v₀ (by decide); interval_cases (v₀ % 5) <;> omega
  · have hu₀_pos : 1 ≤ u₀ := by by_contra h0; have : u₀ = 0 := by omega
                                rw [this, zero_pow (by decide : 2 ≠ 0)] at hu₀; rw [hu₀, mul_zero] at hA_eq; dsimp only [a] at hA_eq; omega
    exact ⟨2 * u₀, by omega, ⟨u₀, rfl⟩, by have : a = 8 * u₀ ^ 2 := by rw [← hu₀, ← hg8]; exact hA_eq.symm
                                           linarith⟩

/-! ### Block 2 (`L2`) — Sharpened Euler-*abc* (`6^97 * (eulerVsq P)^194 < K(1/96)^192 * p^109`) -/

/-- **Block 2 (`L2`)**: Sharpened radical-squarefree Euler-*abc* when `P.α = 5` and `P.p - 1 = 2 * w ^ 2` (`2 ∣ w`). -/
theorem euler_eq_v_sq_sharpened_of_p_sub_one_two_sq
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n w : ℕ} (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) (hw1 : 1 ≤ w) (h2w : 2 ∣ w) (hp1 : P.p - 1 = 2 * w ^ 2) :
    (6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109 := by
  have _ := hm_lt; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  set g := Nat.gcd P.s P.v; set s' := P.s / g; set rv := radical P.v; set kv := P.v / rv
  have hgs' : g * s' = P.s := Nat.mul_div_cancel' (Nat.gcd_dvd_left P.s P.v); have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hs'_pos : 0 < s' := Nat.pos_of_ne_zero fun h0 ↦ P.hs_pos.ne' (by rw [← hgs', h0, mul_zero]); have hrv_kv : rv * kv = P.v := Nat.mul_div_cancel' hrad_v.1
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ 6 := by have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; rwa [P.hsigma_p, hα5] at h
  obtain ⟨hK_pos, hbound⟩ := hABC (1 / 96) (by norm_num)
  have habc := hbound 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ 6) Nat.zero_lt_one (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))) heq (Nat.coprime_one_left _)
  set R := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ 6)
  have hR_le : R ≤ w * s' * rv * P.p := radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hs'_pos) hrad_v.2) P.hp_prime.pos) fun r hr_mem ↦ by
    have hr := Nat.prime_of_mem_primeFactors hr_mem; have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ 6 := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    have hrv_v : r ∣ P.v → r ∣ rv := fun h ↦ Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, h, P.hv_pos.ne'⟩)
    exact (hr.dvd_mul.mp hr_d).elim (fun hrb ↦ (hr.dvd_mul.mp hrb).elim
      (fun hrp1 ↦ (hr.dvd_mul.mp (hp1 ▸ hrp1)).elim (fun h ↦ dvd_trans (dvd_trans h h2w) ⟨s' * rv * P.p, by ring⟩) (fun h ↦ dvd_trans (hr.dvd_of_dvd_pow h) ⟨s' * rv * P.p, by ring⟩))
      (fun hr2sv ↦ (hr.dvd_mul.mp hr2sv).elim (fun hr2s ↦ (hr.dvd_mul.mp hr2s).elim (fun h ↦ dvd_trans (dvd_trans h h2w) ⟨s' * rv * P.p, by ring⟩)
        (fun hrs ↦ (hr.dvd_mul.mp (hgs'.symm ▸ hrs)).elim (fun hrg ↦ dvd_trans (hrv_v (dvd_trans hrg (Nat.gcd_dvd_right P.s P.v))) ⟨w * s' * P.p, by ring⟩) (fun hrs' ↦ dvd_trans hrs' ⟨w * rv * P.p, by ring⟩)))
        (fun hrv2 ↦ dvd_trans (hrv_v (hr.dvd_of_dvd_pow hrv2)) ⟨w * s' * P.p, by ring⟩))) (fun hrp ↦ dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨w * s' * rv, by ring⟩)
  have h4wVR : (4 * w) * eulerVsq P * R < P.p ^ 7 := calc (4 * w) * eulerVsq P * R ≤ (4 * w) * (P.v * g * kv) * (w * s' * rv * P.p) := Nat.mul_le_mul_left _ hR_le
    _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hp1, ← hgs', ← hrv_kv, sq]; ring
    _ < P.p ^ 6 * P.p := Nat.mul_lt_mul_of_pos_right (by omega) P.hp_prime.pos
    _ = P.p ^ 7 := by ring
  have h6VR2 : 6 * (eulerVsq P) ^ 2 * R ^ 2 < P.p ^ 13 := Nat.lt_of_mul_lt_mul_left (a := P.p) (by
    have h6p : 6 * P.p ≤ (4 * w) ^ 2 := by have : (4 * w) ^ 2 = 8 * (P.p - 1) := by rw [hp1]; ring
                                           omega
    calc P.p * (6 * (eulerVsq P) ^ 2 * R ^ 2) = (6 * P.p) * ((eulerVsq P) ^ 2 * R ^ 2) := by ring
      _ ≤ ((4 * w) * eulerVsq P * R) ^ 2 := by rw [show ((4 * w) * eulerVsq P * R) ^ 2 = (4 * w) ^ 2 * ((eulerVsq P) ^ 2 * R ^ 2) by ring]; exact Nat.mul_le_mul_right _ h6p
      _ < P.p * P.p ^ 13 := by rw [show P.p * P.p ^ 13 = (P.p ^ 7) ^ 2 by ring]; exact Nat.pow_lt_pow_left h4wVR (by decide))
  have habc192 : (P.p : ℝ) ^ 1152 < K (1 / 96) ^ 192 * (R : ℝ) ^ 194 := by
    have hpow := pow_lt_pow_left₀ (by simpa only [Nat.cast_pow] using habc : (P.p : ℝ) ^ 6 < K (1 / 96) * (R : ℝ) ^ (1 + 1 / 96 : ℝ)) (by positivity) (by decide : 192 ≠ 0)
    rwa [← pow_mul, mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ _) 192, ← Real.rpow_mul (Nat.cast_nonneg R), show (1 + 1 / 96 : ℝ) * ((192 : ℕ) : ℝ) = ((194 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
  have h6VR2_97 : (6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 * (R : ℝ) ^ 194 < (P.p : ℝ) ^ 1261 := by simpa only [mul_pow, ← pow_mul] using pow_lt_pow_left₀ (by exact_mod_cast h6VR2 : (6 : ℝ) * (eulerVsq P : ℝ) ^ 2 * (R : ℝ) ^ 2 < (P.p : ℝ) ^ 13) (by positivity) (by decide : 97 ≠ 0)
  have hV_pos : 0 < eulerVsq P := Nat.mul_pos (Nat.mul_pos P.hv_pos (Nat.gcd_pos_of_pos_left P.v P.hs_pos)) (Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2)
  exact lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 1152) (calc (6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 * (P.p : ℝ) ^ 1152 < (6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 * (K (1 / 96) ^ 192 * (R : ℝ) ^ 194) := mul_lt_mul_of_pos_left habc192 (by positivity)
    _ = K (1 / 96) ^ 192 * ((6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 * (R : ℝ) ^ 194) := by ring
    _ < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 1261 := mul_lt_mul_of_pos_left h6VR2_97 (by positivity)
    _ = (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) * (P.p : ℝ) ^ 1152 := by rw [mul_assoc, ← pow_add]) (by positivity)

/-! ### Block 3 (`L4`) — Total 100% 0-`Poly` Annihilation of `ResLockBAlpha5` (`n < K(1/96)^714`) -/

private theorem exists_vieta_minus_in_sqfreeS_lb5tk {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hp12 : P.p % 12 = 1) (hp37 : 37 ≤ P.p) (h2 : 2 ≤ (eulerPreimagesSqfreeS P).card) :
    ∃ q ∈ eulerPreimagesSqfreeS P, q.Prime ∧ Nat.Coprime P.p q ∧ P.p ∣ q ^ 2 + q + 1 ∧ q ∣ P.p ^ 2 - P.p + 1 := by
  classical
  obtain ⟨s₀, s₁, s₂, sB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF0, hF1, hF2, _, _, hPs, _, _, _, _, _, _, _, _, _, _, hmod1, _, _, _, _, _⟩ := hB.hthree
  have hPs_prod : P.s = s₀ * s₁ * s₂ := by rw [hPs, (hmod1 (by omega)).2.2.1]; ring
  have h3_phi2 : 3 ∣ P.p ^ 2 + P.p + 1 := ⟨3 * (P.p / 3) ^ 2 + 3 * (P.p / 3) + 1, by
    have hp3 : P.p = 3 * (P.p / 3) + 1 := by omega
    calc P.p ^ 2 + P.p + 1 = (3 * (P.p / 3) + 1) ^ 2 + (3 * (P.p / 3) + 1) + 1 := by rw [← hp3]
      _ = 3 * (3 * (P.p / 3) ^ 2 + 3 * (P.p / 3) + 1) := by ring⟩
  set S1s := eulerPreimagesSqfreeS P; set T₁ := S1s.filter (fun q ↦ q ∣ s₁); set T₂ := S1s.filter (fun q ↦ q ∣ s₂)
  have hq_ok : ∀ q ∈ S1s, q.Prime ∧ Nat.Coprime P.p q ∧ P.p ∣ q ^ 2 + q + 1 ∧ q ≠ 3 ∧ (q ∣ s₁ ∨ q ∣ s₂) := fun q hq ↦ by
    have hqE := (Finset.mem_filter.mp hq).1; have hqs := (Finset.mem_filter.mp hq).2.1; have hqe1 := (Finset.mem_filter.mp hq).2.2
    have hqm := (Finset.mem_filter.mp hqE).1; have hqp := Nat.prime_of_mem_primeFactors hqm
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := by have h1 := (Finset.mem_filter.mp hqE).2; rw [hqe1, mul_one, sigma_one_prime_pow hqp 2] at h1; simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, show 1 + q + q ^ 2 = q ^ 2 + q + 1 by ring] using h1
    have hcop : Nat.Coprime P.p q := P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans h (Nat.dvd_of_mem_primeFactors hqm)))
    have hne3 : q ≠ 3 := by rintro rfl; have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num : Nat.Prime 13)).mp (by simpa only [Nat.reducePow, Nat.reduceAdd] using hp_dvd); omega
    rw [hPs_prod] at hqs; exact ⟨hqp, hcop, hp_dvd, hne3, (hqp.dvd_mul.mp hqs).imp (fun h01 ↦ (hqp.dvd_mul.mp h01).resolve_left fun h ↦ hB.halpha5_div.1 q hqE hqe1 (hF0.symm ▸ dvd_mul_of_dvd_left h _)) id⟩
  have hT2_le1 : T₂.card ≤ 1 := by
    by_contra hgt; obtain ⟨q_a, ha, q_b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T₂.card)
    have hfeq : ∀ q ∈ T₂, q.Prime ∧ q ≠ 3 ∧ (P.p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (P.p : ℤ) + (q : ℤ) + 1 = 5 * (P.p : ℤ) * (q : ℤ) := fun q hq ↦ by
      obtain ⟨hpr, hcop, hpa, hne3, _⟩ := hq_ok q (Finset.mem_filter.mp hq).1; exact ⟨hpr, hne3, by exact_mod_cast ((reciprocal_phi3_vieta_jumping_pure_nat P.hp_prime.one_le hpr.one_le hcop hpa).1 (hF2.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq).2 _)).1⟩
    obtain ⟨hqa_pr, hne3_a, hfa⟩ := hfeq q_a ha; obtain ⟨hqb_pr, hne3_b, hfb⟩ := hfeq q_b hb
    have hsumZ : (q_a : ℤ) + (q_b : ℤ) = 5 * (P.p : ℤ) - 1 := (mul_eq_zero.mp (show ((q_a : ℤ) - (q_b : ℤ)) * ((q_a : ℤ) + (q_b : ℤ) - (5 * (P.p : ℤ) - 1)) = 0 by linear_combination hfa - hfb)).elim (fun h ↦ absurd (by omega) hne) (fun h ↦ by linarith)
    have hprod : q_a * q_b = P.p ^ 2 + P.p + 1 := by exact_mod_cast (show (q_a : ℤ) * (q_b : ℤ) = (P.p : ℤ) ^ 2 + (P.p : ℤ) + 1 by linear_combination -hfa + (q_a : ℤ) * hsumZ)
    exact (Nat.prime_three.dvd_mul.mp (hprod.symm ▸ h3_phi2)).elim (fun h ↦ hne3_a ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqa_pr).mp h).symm) (fun h ↦ hne3_b ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqb_pr).mp h).symm)
  have hsub : S1s ⊆ T₁ ∪ T₂ := fun q hq ↦ (hq_ok q hq).2.2.2.2.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)) (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩))
  obtain ⟨q, hq1⟩ := Finset.card_pos.mp (by have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le T₁ T₂); omega : 0 < T₁.card)
  obtain ⟨hqp, hcop, hp_dvd, _, _⟩ := hq_ok q (Finset.mem_filter.mp hq1).1; exact ⟨q, (Finset.mem_filter.mp hq1).1, hqp, hcop, hp_dvd, hF1.symm ▸ dvd_mul_of_dvd_left (Finset.mem_filter.mp hq1).2 _⟩

private theorem vsq_sharp_kill_lb5tk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n r D : ℕ} (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) (hn_ge : K (1 / 96) ^ 714 ≤ (n : ℝ)) (hr : 1 ≤ r) (hD : 0 < D) (hDr : D + 109 * r = 97 * (r + 1)) (h15 : 15 * (192 * r + 37) ≤ 714 * D)
    (hv_sharp : (6 : ℝ) ^ 97 * (eulerVsq P : ℝ) ^ 194 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) (hpr : P.p ^ (r + 1) < 3 ^ (r + 1) * 2 ^ (r - 1) * (eulerVsq P) ^ (2 * r)) : False := by
  have hK_pos := (hABC (1 / 96) (by norm_num)).1; have hp_pos : (0 : ℝ) < P.p := Nat.cast_pos.mpr P.hp_prime.pos
  set A2 := (2 : ℝ) ^ (97 * (r - 1)); set B2 := (2 : ℝ) ^ 97; set C2 := (2 : ℝ) ^ (97 * r); set A3 := (3 : ℝ) ^ (97 * r); set B3 := (3 : ℝ) ^ 97; set C3 := (3 : ℝ) ^ (97 * (r + 1))
  set Ap := (P.p : ℝ) ^ (109 * r); set Bp := (P.p : ℝ) ^ D; set Cp := (P.p : ℝ) ^ (97 * (r + 1))
  have hC2 : C2 = A2 * B2 := by dsimp only [C2, A2, B2]; rw [← pow_add]; congr 1; omega
  have hC3 : C3 = A3 * B3 := by dsimp only [C3, A3, B3]; rw [← pow_add]; congr 1
  have hCp : Cp = Ap * Bp := by dsimp only [Cp, Ap, Bp]; rw [← pow_add]; congr 1; omega
  have hvr : C2 * A3 * (eulerVsq P : ℝ) ^ (194 * r) < K (1 / 96) ^ (192 * r) * Ap := by
    have h := pow_lt_pow_left₀ hv_sharp (by positivity) (by omega : r ≠ 0); rwa [mul_pow, mul_pow, show ((6 : ℝ) ^ 97) ^ r = C2 * A3 by dsimp only [C2, A3]; rw [← pow_mul, ← mul_pow, show (2 : ℝ) * 3 = 6 by norm_num], ← pow_mul, ← pow_mul, ← pow_mul] at h
  have hpr97 : Cp < C3 * A2 * (eulerVsq P : ℝ) ^ (194 * r) := by
    have h := pow_lt_pow_left₀ (by exact_mod_cast hpr : (P.p : ℝ) ^ (r + 1) < (3 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r - 1) * (eulerVsq P : ℝ) ^ (2 * r)) (by positivity) (by decide : 97 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h; simpa only [Cp, C3, A2, show (r + 1) * 97 = 97 * (r + 1) by ring, show (r - 1) * 97 = 97 * (r - 1) by ring, show 2 * r * 97 = 194 * r by ring] using h
  have h2p : B2 * Bp < B3 * K (1 / 96) ^ (192 * r) := lt_of_mul_lt_mul_left (a := A2 * A3 * Ap) (calc
    (A2 * A3 * Ap) * (B2 * Bp) = C2 * A3 * Cp := by rw [hC2, hCp]; ac_rfl
    _ < C2 * A3 * (C3 * A2 * (eulerVsq P : ℝ) ^ (194 * r)) := mul_lt_mul_of_pos_left hpr97 (by positivity)
    _ = C3 * A2 * (C2 * A3 * (eulerVsq P : ℝ) ^ (194 * r)) := by ac_rfl
    _ < C3 * A2 * (K (1 / 96) ^ (192 * r) * Ap) := mul_lt_mul_of_pos_left hvr (by positivity)
    _ = (A2 * A3 * Ap) * (B3 * K (1 / 96) ^ (192 * r)) := by rw [hC3]; ac_rfl) (by positivity)
  have hpD : (P.p : ℝ) ^ D < K (1 / 96) ^ (192 * r + 37) := calc Bp ≤ B2 * Bp := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    _ < B3 * K (1 / 96) ^ (192 * r) := h2p
    _ < K (1 / 96) ^ 37 * K (1 / 96) ^ (192 * r) := mul_lt_mul_of_pos_right (three_pow_97_lt_K_37_lb5tk K hABC) (by positivity)
    _ = K (1 / 96) ^ (192 * r + 37) := by rw [← pow_add, add_comm]
  exact not_lt_of_ge hn_ge (n_lt_K714_of_p_pow_lt_lb5tk K hABC P hα5 hm_lt hD h15 hpD)

private theorem mega_a_vsq_kill_lb5tk (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {n a b D : ℕ} (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) (hn_ge : K (1 / 96) ^ 714 ≤ (n : ℝ)) (hD : 0 < D) (hDb : D + 103 * b = 97 * a) (hb : 0 < b) (h15 : 15 * (96 * b) ≤ 714 * D) (hpab : P.p ^ a < (4 * eulerVsq P) ^ b) : False := by
  have hv97 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by have h := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide); rwa [hα5] at h
  have hpD : (P.p : ℝ) ^ D < K (1 / 96) ^ (96 * b) := lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (103 * b)) (calc
    (P.p : ℝ) ^ D * (P.p : ℝ) ^ (103 * b) = ((P.p : ℝ) ^ a) ^ 97 := by rw [← pow_add, hDb, ← pow_mul, mul_comm]
    _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ b) ^ 97 := pow_lt_pow_left₀ (by exact_mod_cast hpab) (by positivity) (by decide)
    _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b 97]
    _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ b := pow_lt_pow_left₀ hv97 (by positivity) hb.ne'
    _ = K (1 / 96) ^ (96 * b) * (P.p : ℝ) ^ (103 * b) := by rw [mul_pow, ← pow_mul, ← pow_mul]) (by positivity)
  exact not_lt_of_ge hn_ge (n_lt_K714_of_p_pow_lt_lb5tk K hABC P hα5 hm_lt hD h15 hpD)

/-- **Block 3 (`L4` — HEADLINE TOTAL 0-`Poly` ANNIHILATION OF `ResLockBAlpha5`!)**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `Poly = 0`), EVERY `ResLockBAlpha5` odd
perfect number satisfies `(n : ℝ) < K (1 / 96) ^ 714`. -/
theorem resLockBAlpha5_total_zero_poly_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hB : ResLockBAlpha5 a b R S n P) : (n : ℝ) < K (1 / 96) ^ 714 := by
  classical
  by_contra hn_ge; push Not at hn_ge
  have hK19 := nineteen_lt_K_96_lb5tk K hABC; have hK1 : 1 < K (1 / 96) := by linarith
  have hcoll := resLockBAlpha5_card5_collapse_zero_poly K hABC hodd hperf P hB (le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn_ge)
  have hmast := resLockBAlpha5_complete_zero_poly_master K hABC hodd hB (le_trans (pow_le_pow_right₀ hK1.le (by decide)) hn_ge)
  have hp12 := hmast.1; have hcard5 := hcoll.1; have hall_q := hmast.2.2.2.1
  have hp37 : 37 ≤ P.p := by
    have hne13 : P.p ≠ 13 := fun h13 ↦ not_lt_of_ge hn_ge (n_lt_K714_of_p_pow_lt_lb5tk K hABC P hB.hα5 hB.hm_lt (D := 1) (E := 1) (by decide) (by decide) (by rw [h13, pow_one, pow_one]; exact lt_trans (by norm_num : ((13 : ℕ) : ℝ) < 19) hK19))
    have hne25 : P.p ≠ 25 := fun h ↦ absurd (h ▸ P.hp_prime) (by norm_num); have := hB.hp13; omega
  have hv_eq1 : ∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 := by
    have hge1 : ∀ q ∈ eulerPreimages P, 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1; exact (P.hp_prime.dvd_iff_one_le_factorization (by rw [sigma_one_prime_pow hqp]; exact (Finset.sum_pos (fun j _ ↦ pow_pos hqp.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).ne')).mp (Finset.mem_filter.mp hq).2
    intro q hq; have hsum5 : ∑ r ∈ eulerPreimages P, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p = 5 := hB.hα5 ▸ (eulerPreimages_sum_factorization_and_card_bounds P).1
    have her : 4 ≤ ∑ r ∈ (eulerPreimages P).erase q, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p := calc 4 = ∑ _r ∈ (eulerPreimages P).erase q, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hq, hcard5]
      _ ≤ _ := Finset.sum_le_sum fun r hr ↦ hge1 r (Finset.mem_of_mem_erase hr)
    have := Finset.sum_erase_add (eulerPreimages P) (fun r ↦ (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p) hq; have := hge1 q hq; omega
  have hord_2p : ∀ q ∈ eulerPreimages P, orderOf (q : ZMod P.p) = 2 * P.m.factorization q + 1 ∧ 2 * P.p < 3 * q ^ (2 * P.m.factorization q) := fun q hq ↦ by
    have hd := eulerPreimage_order_lte_decomposition hodd P hq; dsimp only at hd; have hr1 := (hall_q q hq).1; have hb0 := (hall_q q hq).2.1
    have hord : orderOf (q : ZMod P.p) = 2 * P.m.factorization q + 1 := by have h := hd.2.2.2.2.2.1; rwa [hr1, mul_one] at h
    have he1 := ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).dvd_iff_one_le_factorization (m_pos_lb5tk P).ne').mp (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
    have ha1 : eulerPreimageBaseVal P q = 1 := by have := hd.2.2.2.2.2.2.2.1; have := hv_eq1 q hq; omega
    have h2p := (hd.2.2.2.2.2.2.2.2.2 (show eulerPreimageOrder P q ≠ 1 by change orderOf (q : ZMod P.p) ≠ 1; omega)).2.2.1
    rw [hr1, ha1, pow_one, mul_one, pow_one] at h2p; exact ⟨hord, h2p⟩
  set S1s := eulerPreimagesSqfreeS P; set Su1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u); set Sge2 := (eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)
  have hdisj_1u : Disjoint S1s Su1 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have hs1 := (hqp.dvd_iff_one_le_factorization P.hs_pos.ne').mp (Finset.mem_filter.mp h1).2.1; have hu1 := (hqp.dvd_iff_one_le_factorization P.hu_pos.ne').mp (Finset.mem_filter.mp h2).2.2
    have hfm : P.m.factorization q = P.s.factorization q + P.u.factorization q + P.v.factorization q := by dsimp only [OddPerfectParams.m]; rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply, Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    have := (Finset.mem_filter.mp h1).2.2; omega
  have hdisj_12 : Disjoint S1s Sge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_u2 : Disjoint Su1 Sge2 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_sum : S1s.card + Su1.card + Sge2.card = 5 := by
    have hpart : S1s ∪ (Su1 ∪ Sge2) = eulerPreimages P := by
      ext q; simp only [S1s, Su1, Sge2, eulerPreimagesSqfreeS, Finset.mem_union, Finset.mem_filter]; refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hq ↦ ?_⟩
      have hqm := (Finset.mem_filter.mp hq).1; have hqp := Nat.prime_of_mem_primeFactors hqm; have he1 := (hqp.dvd_iff_one_le_factorization (m_pos_lb5tk P).ne').mp (Nat.dvd_of_mem_primeFactors hqm)
      by_cases h2 : 2 ≤ P.m.factorization q
      · exact Or.inr (Or.inr ⟨hq, h2⟩)
      · have heq1 : P.m.factorization q = 1 := by omega
        exact (hqp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hqm)).elim (fun hsu ↦ (hqp.dvd_mul.mp hsu).elim (fun hs ↦ Or.inl ⟨hq, hs, heq1⟩) (fun hu ↦ Or.inr (Or.inl ⟨hq, heq1, hu⟩))) (fun hv ↦ absurd hv ((hall_q q hq).2.2 heq1))
    have h := congrArg Finset.card hpart; rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_1u, hdisj_12⟩), Finset.card_union_of_disjoint hdisj_u2, hcard5] at h; omega
  have hwt_card : 2 * Su1.card + Sge2.card ≤ 4 := by
    have hvc : ∀ T ⊆ eulerPreimages P, eulerPreimagesValSum P T = T.card := fun T hT ↦ by unfold eulerPreimagesValSum; rw [Finset.sum_congr rfl fun q hq ↦ hv_eq1 q (hT hq)]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have h := hmast.2.2.2.2.2; rwa [hvc Su1 (Finset.filter_subset _ _), hvc Sge2 (Finset.filter_subset _ _)] at h
  set W := P.u * Nat.gcd P.s P.v * (P.v / radical P.v); have hrad_v := radical_dvd_self P.hv_pos.ne'
  have hkv_pos : 0 < P.v / radical P.v := Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2; have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  have hW_lt : W < 2 * eulerVsq P := by unfold eulerVsq; calc W < (2 * P.v) * Nat.gcd P.s P.v * (P.v / radical P.v) := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hB.hv_bounds.1 hg_pos) hkv_pos
    _ = 2 * (P.v * Nat.gcd P.s P.v * (P.v / radical P.v)) := by ring
  have hprod_le_W : (∏ q ∈ Su1, q) * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ≤ W := by
    let f : ℕ → ℕ := fun q ↦ if q ∈ Su1 then 1 else P.m.factorization q - 1
    have h1 : ∏ q ∈ Su1, q = ∏ q ∈ Su1, q ^ f q := Finset.prod_congr rfl fun q hq ↦ by simp only [f, hq, ↓reduceIte, pow_one]
    have h2 : ∏ q ∈ Sge2, q ^ (P.m.factorization q - 1) = ∏ q ∈ Sge2, q ^ f q := Finset.prod_congr rfl fun q hq ↦ by have hn := Finset.disjoint_right.mp hdisj_u2 hq; simp only [f, hn, ↓reduceIte]
    rw [h1, h2, ← Finset.prod_union hdisj_u2]
    refine Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hkv_pos) (prod_pow_dvd_lb5tk (Su1 ∪ Sge2) f
      (fun q hq ↦ (Finset.mem_union.mp hq).elim (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (fun h ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1))
      fun q hq ↦ (Finset.mem_union.mp hq).elim (fun h ↦ by simp only [f, h, ↓reduceIte, pow_one]; exact dvd_trans (Finset.mem_filter.mp h).2.2 ⟨Nat.gcd P.s P.v * (P.v / radical P.v), by dsimp only [W]; ring⟩)
        (fun h ↦ by have hn := Finset.disjoint_right.mp hdisj_u2 h; simp only [f, hn, ↓reduceIte]; exact dvd_trans (q_pow_pred_dvd_km_lb5tk P (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (radical_quotient_m_dvd_u_gcd_Kv P).1))
  have hD2_le_W : (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ≤ W := le_trans (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos)) hprod_le_W
  have h2p_k : ∀ q ∈ Sge2, ∀ k, 2 * P.m.factorization q ≤ k * (P.m.factorization q - 1) → 2 * P.p < 3 * (q ^ (P.m.factorization q - 1)) ^ k := fun q hq k hk ↦ by
    rw [← pow_mul]; exact lt_of_lt_of_le (hord_2p q (Finset.mem_filter.mp hq).1).2 (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos (by nlinarith only [hk])))
  have h2p_pow12 : ∀ q ∈ Sge2, ∀ k r, 0 < r → 2 * P.m.factorization q ≤ k * (P.m.factorization q - 1) → k * r = 12 → (2 * P.p) ^ r < 3 ^ r * (q ^ (P.m.factorization q - 1)) ^ 12 := fun q hq k r hr hk hkr ↦ calc
    (2 * P.p) ^ r < (3 * (q ^ (P.m.factorization q - 1)) ^ k) ^ r := Nat.pow_lt_pow_left (h2p_k q hq k hk) hr.ne'
    _ = 3 ^ r * (q ^ (P.m.factorization q - 1)) ^ 12 := by rw [mul_pow, ← pow_mul, hkr]
  have hjump5 : ∀ u ∈ Sge2, ∀ v ∈ Sge2, u ≠ v → P.m.factorization u = 2 → P.m.factorization v = 2 → P.p ^ 3 < 2 * (u * v) ^ 4 := fun u hu v hv huv heu hev ↦ by
    have hodd_of : ∀ q ∈ eulerPreimages P, Odd q := fun q hq ↦ (Nat.even_or_odd q).elim (fun he ↦ False.elim <| (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) (by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) (by decide)) _)))) id
    have hne_p : ∀ q ∈ eulerPreimages P, P.p ≠ q := fun q hq h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
    exact (cyclotomic_order_d_pair_jumps_pure_nat P.hp_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1) (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1)
      (Nat.odd_iff.mpr (by omega)) (hodd_of u (Finset.mem_filter.mp hu).1) (hodd_of v (Finset.mem_filter.mp hv).1) huv (hne_p u (Finset.mem_filter.mp hu).1) (hne_p v (Finset.mem_filter.mp hv).1)).1
      (by rw [(hord_2p u (Finset.mem_filter.mp hu).1).1, heu]) (by rw [(hord_2p v (Finset.mem_filter.mp hv).1).1, hev])
  by_cases hA : S1s.card = 1
  · have hSge2_4 : Sge2.card = 4 := by omega
    by_cases hall2 : ∀ q ∈ Sge2, P.m.factorization q = 2
    · obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < Sge2.card); have h3 : (Sge2.erase q₁).card = 3 := by rw [Finset.card_erase_of_mem hq₁, hSge2_4]
      obtain ⟨q₂, hq₂'⟩ := Finset.card_pos.mp (by omega : 0 < (Sge2.erase q₁).card)
      obtain ⟨q₃, q₄, h34, hpair⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hq₂', h3] : ((Sge2.erase q₁).erase q₂).card = 2)
      have hq₂ := Finset.mem_of_mem_erase hq₂'; have hq₃ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hpair]; exact Finset.mem_insert_self _ _))
      have hq₄ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (by rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hprod4 : q₁ * q₂ * q₃ * q₄ = ∏ q ∈ Sge2, q ^ (P.m.factorization q - 1) := by
        rw [Finset.prod_congr rfl fun q hq ↦ by rw [hall2 q hq, show 2 - 1 = 1 by decide, pow_one],
          ← Finset.mul_prod_erase Sge2 (fun q ↦ q) hq₁, ← Finset.mul_prod_erase (Sge2.erase q₁) (fun q ↦ q) hq₂', hpair, Finset.prod_pair h34]; ring
      exact mega_a_vsq_kill_lb5tk K hABC P hB.hα5 hB.hm_lt hn_ge (D := 73) (by decide) rfl (by decide) (by decide) (calc
        P.p ^ 5 ≤ P.p ^ 6 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
        _ = P.p ^ 3 * P.p ^ 3 := by ring
        _ < (2 * (q₁ * q₂) ^ 4) * (2 * (q₃ * q₄) ^ 4) := Nat.mul_lt_mul_of_lt_of_lt (hjump5 q₁ hq₁ q₂ hq₂ (Finset.mem_erase.mp hq₂').1.symm (hall2 q₁ hq₁) (hall2 q₂ hq₂)) (hjump5 q₃ hq₃ q₄ hq₄ h34 (hall2 q₃ hq₃) (hall2 q₄ hq₄))
        _ = 4 * (q₁ * q₂ * q₃ * q₄) ^ 4 := by ring
        _ ≤ 4 * W ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (hprod4 ▸ hD2_le_W) 4)
        _ < 4 * (2 * eulerVsq P) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by decide)
        _ ≤ (4 * eulerVsq P) ^ 4 := by ring_nf; omega)
    · push Not at hall2; obtain ⟨q₀, hq₀, hne2⟩ := hall2; have he0_3 : 3 ≤ P.m.factorization q₀ := by have := (Finset.mem_filter.mp hq₀).2; omega
      have hrest_le : ((2 * P.p) ^ 3) ^ 3 ≤ (3 ^ 3) ^ 3 * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 12 := by
        have hc3 : (Sge2.erase q₀).card = 3 := by rw [Finset.card_erase_of_mem hq₀, hSge2_4]
        calc ((2 * P.p) ^ 3) ^ 3 = ∏ _q ∈ Sge2.erase q₀, (2 * P.p) ^ 3 := by rw [Finset.prod_const, hc3]
          _ ≤ ∏ q ∈ Sge2.erase q₀, (3 ^ 3 * (q ^ (P.m.factorization q - 1)) ^ 12) := Finset.prod_le_prod fun q hq ↦ le_of_lt (h2p_pow12 q (Finset.mem_of_mem_erase hq) 4 3 (by decide) (by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2; omega) rfl)
          _ = (3 ^ 3) ^ 3 * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 12 := by rw [Finset.prod_mul_distrib, Finset.prod_const, hc3, Finset.prod_pow]
      exact mega_a_vsq_kill_lb5tk K hABC P hB.hα5 hB.hm_lt hn_ge (D := 25) (by decide) rfl (by decide) (by decide) (Nat.lt_of_mul_lt_mul_left (a := 2 ^ 13) (calc
        2 ^ 13 * P.p ^ 13 = (2 * P.p) ^ 4 * ((2 * P.p) ^ 3) ^ 3 := by ring
        _ < (3 ^ 4 * (q₀ ^ (P.m.factorization q₀ - 1)) ^ 12) * ((3 ^ 3) ^ 3 * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 12) := Nat.mul_lt_mul_of_lt_of_le' (h2p_pow12 q₀ hq₀ 3 4 (by decide) (by omega) rfl) hrest_le (by positivity)
        _ = 3 ^ 13 * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ^ 12 := by rw [← Finset.mul_prod_erase Sge2 (fun q ↦ q ^ (P.m.factorization q - 1)) hq₀, mul_pow]; ring
        _ ≤ 3 ^ 13 * W ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD2_le_W 12)
        _ < 3 ^ 13 * (2 * eulerVsq P) ^ 12 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by decide)
        _ = 3 ^ 13 * 2 ^ 12 * (eulerVsq P) ^ 12 := by ring
        _ ≤ (2 * 4 ^ 12) * 2 ^ 12 * (eulerVsq P) ^ 12 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = 2 ^ 13 * (4 * eulerVsq P) ^ 12 := by ring))
  · have hS1s_ge2 : 2 ≤ (eulerPreimagesSqfreeS P).card := by have := hcoll.2.2.1; change S1s.card ≠ 1 at hA; change 2 ≤ S1s.card; omega
    obtain ⟨q_s, _, hqs_pr, hqs_cop, hqs_phi, hqs_m⟩ := exists_vieta_minus_in_sqfreeS_lb5tk hB hp12 hp37 hS1s_ge2
    obtain ⟨w, hw1, h2w, hp1_w⟩ := p_sub_one_eq_two_mul_sq_of_vieta_minus P.hp_prime P.hp4 hqs_pr hqs_cop hqs_phi hqs_m
    have hv_sharp := euler_eq_v_sq_sharpened_of_p_sub_one_two_sq K hABC P hB.hα5 hB.hm_lt hw1 h2w hp1_w
    by_cases hwt3 : 3 ≤ 2 * Su1.card + Sge2.card
    · obtain ⟨q₀, hq₀_e, hq₀_2⟩ := hcoll.2.1; have hq₀ : q₀ ∈ Sge2 := Finset.mem_filter.mpr ⟨hq₀_e, hq₀_2⟩
      have hSu1_le : (2 * P.p) ^ (2 * Su1.card) ≤ 3 ^ (2 * Su1.card) * (∏ q ∈ Su1, q) ^ 4 := calc
        (2 * P.p) ^ (2 * Su1.card) = ∏ _q ∈ Su1, (2 * P.p) ^ 2 := by rw [Finset.prod_const, ← pow_mul]
        _ ≤ ∏ q ∈ Su1, (3 ^ 2 * q ^ 4) := Finset.prod_le_prod fun q hq ↦ by
            have h := (hord_2p q (Finset.mem_filter.mp hq).1).2; rw [(Finset.mem_filter.mp hq).2.1, mul_one] at h
            exact le_of_lt (by simpa only [mul_pow, ← pow_mul] using Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
        _ = 3 ^ (2 * Su1.card) * (∏ q ∈ Su1, q) ^ 4 := by rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_pow]
      have hSge2_lt : (2 * P.p) ^ Sge2.card < 3 ^ Sge2.card * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ^ 4 := by
        have her : (2 * P.p) ^ (Sge2.card - 1) ≤ 3 ^ (Sge2.card - 1) * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 4 := by
          have hc : (Sge2.erase q₀).card = Sge2.card - 1 := Finset.card_erase_of_mem hq₀
          calc (2 * P.p) ^ (Sge2.card - 1) = ∏ _q ∈ Sge2.erase q₀, (2 * P.p) := by rw [Finset.prod_const, hc]
            _ ≤ ∏ q ∈ Sge2.erase q₀, (3 * (q ^ (P.m.factorization q - 1)) ^ 4) := Finset.prod_le_prod fun q hq ↦ le_of_lt (h2p_k q (Finset.mem_of_mem_erase hq) 4 (by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2; omega))
            _ = 3 ^ (Sge2.card - 1) * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 4 := by rw [Finset.prod_mul_distrib, Finset.prod_const, hc, Finset.prod_pow]
        have hc1 : 1 + (Sge2.card - 1) = Sge2.card := Nat.add_sub_of_le (Finset.card_pos.mpr ⟨q₀, hq₀⟩)
        calc (2 * P.p) ^ Sge2.card = (2 * P.p) * (2 * P.p) ^ (Sge2.card - 1) := by conv_lhs => rw [← hc1, pow_add, pow_one]
          _ < (3 * (q₀ ^ (P.m.factorization q₀ - 1)) ^ 4) * (3 ^ (Sge2.card - 1) * (∏ q ∈ Sge2.erase q₀, q ^ (P.m.factorization q - 1)) ^ 4) := Nat.mul_lt_mul_of_lt_of_le' (h2p_k q₀ hq₀ 4 (by omega)) her (by positivity)
          _ = 3 ^ Sge2.card * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ^ 4 := by
            conv_rhs => rw [← hc1, pow_add, pow_one, ← Finset.mul_prod_erase Sge2 (fun q ↦ q ^ (P.m.factorization q - 1)) hq₀, mul_pow]
            exact mul_mul_mul_comm 3 _ _ _
      have hall_lt : (2 * P.p) ^ (2 * Su1.card + Sge2.card) < 3 ^ (2 * Su1.card + Sge2.card) * (2 * eulerVsq P) ^ 4 := calc
        (2 * P.p) ^ (2 * Su1.card + Sge2.card) = (2 * P.p) ^ Sge2.card * (2 * P.p) ^ (2 * Su1.card) := by rw [pow_add, mul_comm]
        _ < (3 ^ Sge2.card * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1)) ^ 4) * (3 ^ (2 * Su1.card) * (∏ q ∈ Su1, q) ^ 4) := Nat.mul_lt_mul_of_lt_of_le' hSge2_lt hSu1_le (by positivity)
        _ = 3 ^ (2 * Su1.card + Sge2.card) * ((∏ q ∈ Su1, q) * (∏ q ∈ Sge2, q ^ (P.m.factorization q - 1))) ^ 4 := by rw [pow_add, mul_pow]; ring
        _ ≤ 3 ^ (2 * Su1.card + Sge2.card) * W ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod_le_W 4)
        _ < 3 ^ (2 * Su1.card + Sge2.card) * (2 * eulerVsq P) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by positivity)
      exact vsq_sharp_kill_lb5tk K hABC P hB.hα5 hB.hm_lt hn_ge (r := 2) (D := 73) (by decide) (by decide) rfl (by decide) hv_sharp (by
        show P.p ^ 3 < 54 * (eulerVsq P) ^ 4
        rcases (by omega : 2 * Su1.card + Sge2.card = 3 ∨ 2 * Su1.card + Sge2.card = 4) with h3 | h4
        · rw [h3, mul_pow, mul_pow] at hall_lt; clear * - hall_lt; omega
        · rw [h4, mul_pow, mul_pow] at hall_lt
          have h2p3 : 2 * P.p ^ 3 ≤ P.p ^ 4 := by calc 2 * P.p ^ 3 ≤ P.p * P.p ^ 3 := Nat.mul_le_mul_right _ (by omega)
            _ = P.p ^ 4 := by ring
          clear * - hall_lt h2p3; omega)
    · obtain ⟨qa, qb, hab, hpair⟩ := Finset.card_eq_two.mp (by have := hcoll.2.2.2.1; omega : Sge2.card = 2)
      have hqa : qa ∈ Sge2 := by rw [hpair]; exact Finset.mem_insert_self _ _
      have hqb : qb ∈ Sge2 := by rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hD2_eq : qa ^ (P.m.factorization qa - 1) * qb ^ (P.m.factorization qb - 1) ≤ W := by rw [hpair, Finset.prod_pair hab] at hD2_le_W; exact hD2_le_W
      by_cases h22 : P.m.factorization qa = 2 ∧ P.m.factorization qb = 2
      · exact vsq_sharp_kill_lb5tk K hABC P hB.hα5 hB.hm_lt hn_ge (r := 2) (D := 73) (by decide) (by decide) rfl (by decide) hv_sharp (by
          have hqab : qa * qb ≤ W := by rw [h22.1, h22.2, show 2 - 1 = 1 by decide, pow_one, pow_one] at hD2_eq; exact hD2_eq
          calc P.p ^ 3 < 2 * (qa * qb) ^ 4 := hjump5 qa hqa qb hqb hab h22.1 h22.2
            _ ≤ 2 * W ^ 4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqab 4)
            _ < 2 * (2 * eulerVsq P) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by decide)
            _ ≤ 3 ^ 3 * 2 ^ 1 * (eulerVsq P) ^ 4 := by ring_nf; omega)
      · obtain ⟨u, v, hu, hv, heu3, huv_le⟩ : ∃ u v, u ∈ Sge2 ∧ v ∈ Sge2 ∧ 3 ≤ P.m.factorization u ∧ u ^ (P.m.factorization u - 1) * v ^ (P.m.factorization v - 1) ≤ W := by
          have := (Finset.mem_filter.mp hqa).2; have := (Finset.mem_filter.mp hqb).2
          by_cases h3a : 3 ≤ P.m.factorization qa
          · exact ⟨qa, qb, hqa, hqb, h3a, hD2_eq⟩
          · exact ⟨qb, qa, hqb, hqa, by omega, by rwa [mul_comm]⟩
        exact vsq_sharp_kill_lb5tk K hABC P hB.hα5 hB.hm_lt hn_ge (r := 6) (D := 25) (by decide) (by decide) rfl (by decide) hv_sharp (Nat.lt_of_mul_lt_mul_left (a := 2 ^ 7) (by
          have := (Finset.mem_filter.mp hv).2
          calc 2 ^ 7 * P.p ^ 7 = (2 * P.p) ^ 4 * (2 * P.p) ^ 3 := by ring
            _ < (3 ^ 4 * (u ^ (P.m.factorization u - 1)) ^ 12) * (3 ^ 3 * (v ^ (P.m.factorization v - 1)) ^ 12) := Nat.mul_lt_mul_of_lt_of_lt (h2p_pow12 u hu 3 4 (by decide) (by omega) rfl) (h2p_pow12 v hv 4 3 (by decide) (by omega) rfl)
            _ = 3 ^ 7 * (u ^ (P.m.factorization u - 1) * v ^ (P.m.factorization v - 1)) ^ 12 := by rw [mul_pow]; ring
            _ ≤ 3 ^ 7 * W ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huv_le 12)
            _ < 3 ^ 7 * (2 * eulerVsq P) ^ 12 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hW_lt (by decide)) (by decide)
            _ = 2 ^ 7 * (3 ^ 7 * 2 ^ 5 * (eulerVsq P) ^ 12) := by ring))

/-- **Ochem–Rao `10^2200` Impossibility of ALL `ResLockBAlpha5` at `K (1 / 96) ≤ 10 ^ 3`** (`3 * 714 = 2142 < 2200`). -/
theorem resLockBAlpha5_impossible_of_ochem_rao_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hOR : OchemRaoUpdatedLowerBoundStmt)
    (hK : K (1 / 96) ≤ 10 ^ 3) {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hB : ResLockBAlpha5 a b R S n P) : False :=
  lt_asymm (lt_trans (resLockBAlpha5_total_zero_poly_bound K hABC hodd hperf P hB)
    (lt_of_le_of_lt (calc K (1 / 96) ^ 714 ≤ ((10 : ℝ) ^ 3) ^ 714 := pow_le_pow_left₀ (hABC (1 / 96) (by norm_num)).1.le hK 714
      _ = (10 : ℝ) ^ 2142 := by rw [← pow_mul]) (pow_lt_pow_right₀ (by norm_num) (by decide))))
    (by exact_mod_cast (hOR n hodd hperf).1 : (10 : ℝ) ^ 2200 < (n : ℝ))

/-! ### Block 4 — `6 → 5` Flat Locks in Part A & Lock-Free Finitude under `ABC` Alone -/

/-- **Part A Upgrade (`6 → 5` Flat Locks, Explicit Bound)**: `ResLockBAlpha5` 100% eliminated! -/
theorem odd_perfect_lt_bound_of_effective_abc_and_five_locks
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁) (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ)) (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂) (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ)) (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ)) (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R) (hR_a5 : M₉₆ ^ 238 ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ)) (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ)) (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ)) (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B) (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B) (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R S n P → False) (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R K_d S n P → False) (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False) : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B :=
  odd_perfect_lt_bound_of_effective_abc_and_locks K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192 hResB_not3
    (fun n hodd hperf P hB ↦ by
      have hM714 : M₉₆ ^ 714 < n := calc M₉₆ ^ 714 = (M₉₆ ^ 238) ^ 3 := by rw [← pow_mul]
        _ ≤ R ^ 3 := Nat.pow_le_pow_left hR_a5 3
        _ < P.m ^ 3 := Nat.pow_lt_pow_left (lt_of_lt_of_le hB.hrad_gt (radical_index_le_m_lb5tk P)) (by decide)
        _ = P.m * P.m ^ 2 := by ring
        _ < P.p ^ 5 * P.m ^ 2 := Nat.mul_lt_mul_of_pos_right hB.hm_lt (pow_pos (m_pos_lb5tk P) 2)
        _ = n := by conv_rhs => rw [P.hn_eq, hB.hα5]
      exact lt_asymm (resLockBAlpha5_total_zero_poly_bound K hABC hodd hperf P hB)
        (lt_of_le_of_lt (pow_le_pow_left₀ (hABC (1 / 96) (by norm_num)).1.le (le_trans (le_max_left _ _) hM₉₆) 714) (by exact_mod_cast hM714)))
    hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **Part A Upgrade (`6 → 5` Flat Locks, Anti-`IMP-12` Master Reduction)**: `ResLockBAlpha5` 100% eliminated! -/
theorem no_odd_perfect_of_effective_abc_and_five_locks
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁) (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ)) (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂) (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ)) (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ)) (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R) (hR_a5 : M₉₆ ^ 238 ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ)) (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ)) (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ)) (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B) (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B) (hB_192 : M₁₉₂ ^ 1411 ≤ B) (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R S n P → False) (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R K_d S n P → False) (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False) : OddPerfectTarget := fun n hodd hperf ↦
  hBelow n (odd_perfect_lt_bound_of_effective_abc_and_five_locks K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hR_a5 hXs hXS hV hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
    hResB_not3 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf) hodd hperf

/-- **Part A Master Synthesis (ONLY 5 Flat Locks under `EffectiveABC` Alone)**:
For arbitrary `R₀`, `ResLockBAlpha5` is 100% eliminated and `4 ≤ omega P.index` is attached
to `ResLockCOmegaGe3G1` via `lock_c_omega_three_g1_total_zero_poly_closure`. -/
theorem odd_perfect_bounded_and_finite_of_effective_abc_and_five_locks
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R₀ K_d M n P q₀ → 4 ≤ omega P.index → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧ {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨B_g1, hB_g1⟩ := lock_c_omega_three_g1_total_zero_poly_closure K hABC R₀ K_d M
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24)); obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192)); obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239)); obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  have hM96_1 : 1 ≤ M₉₆ := by exact_mod_cast le_trans (le_max_right (K (1 / 96)) 1) hM₉₆.le
  set R := max (max R₀ B_g1) (max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 238)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _); have hR_a5 : M₉₆ ^ 238 ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := max_le (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (le_trans (Nat.pow_le_pow_right hM96_1 (by decide)) hR_a5)) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7); set B₁ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35); set B_p := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7); set B₂ := max B₂₀ 1
  obtain ⟨X_s, hXs₀⟩ := exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b)); obtain ⟨X_S, hXS₀⟩ := exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
  obtain ⟨V, hV₀⟩ := exists_nat_gt (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39); obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ := exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b)); obtain ⟨B_S, hB_S₀⟩ := exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B := max (max (max B_A B_s) (max B_S (max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1)))
    (max (max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))))
      (max (2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13) (M₁₉₂ ^ 1411)))
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_five_locks K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)) (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)) hM₀ hM₉₆.le hM₁₉₂ hM₂₃₉ hM₄₈₀.le hR_v10 hR_a5 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    (le_trans hB_s₀.le (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    (le_trans hB_S₀.le (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt }) (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P q₀ h ↦ by
      have h0 : ResLockCOmegaGe3G1 R₀ K_d M n P q₀ := { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt }
      rcases (by have := h.hω3; omega : omega P.index = 3 ∨ 4 ≤ omega P.index) with hω3 | hω4
      · have hm_lt_n : P.m < n := calc P.m < 2 * P.m := by have := m_pos_lb5tk P; omega
          _ ≤ P.p ^ P.α * (P.m * P.m) := Nat.mul_le_mul (le_trans P.hp_prime.two_le (Nat.le_self_pow (by have := P.hα4; omega) P.p)) (Nat.le_mul_of_pos_right _ (m_pos_lb5tk P))
          _ = n := by conv_rhs => rw [P.hn_eq, sq]
        exact lt_asymm (hB_g1 n ho hp P q₀ h0 hω3) (lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (lt_of_lt_of_le h.hrad_gt (radical_index_le_m_lb5tk P))) hm_lt_n)
      · exact hResC_g1 n ho hp P q₀ h0 hω4)
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-- **Lock-Free Finitude of ALL Lock B `α = 5` Odd Perfect Numbers under `ABC` Alone** (0 locks, 0 `Poly`). -/
theorem odd_perfect_alpha_five_lock_b_finite_of_abc (hABC : ABCConjectureStmt) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 5 ∧ P.m < P.p ^ 5}.Finite := by
  classical
  let K : ℝ → ℝ := fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1
  have hEff : EffectiveABCConjectureStmt K := fun ε hε ↦ by dsimp only [K]; simp only [dite_eq_left, hε]; exact (hABC ε hε).choose_spec
  obtain ⟨B, hB⟩ := exists_nat_gt (max (max (K (1 / 24) ^ 3240) (K (1 / 96) ^ 714)) (K (1 / 192) ^ 1411))
  refine (Set.finite_lt_nat B).subset fun n ⟨hodd, hperf, P, hα5, hm_lt⟩ ↦ ?_
  by_contra hlt; have hge : B ≤ n := Nat.le_of_not_lt hlt
  have hK24 : 1 < K (1 / 24) := by linarith [(abc_witness_seven_and_ten_lt_K K hEff).1 24 (by decide)]
  have hK96 : 1 < K (1 / 96) := by linarith [nineteen_lt_K_96_lb5tk K hEff]
  have hn24 : K (1 / 24) ^ 3240 ≤ (n : ℝ) := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB.le)) (by exact_mod_cast hge)
  have hn96 : K (1 / 96) ^ 714 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB.le)) (by exact_mod_cast hge)
  have hn192 : K (1 / 192) ^ 1411 ≤ (n : ℝ) := le_trans (le_trans (le_max_right _ _) hB.le) (by exact_mod_cast hge)
  have hα_ge5 : 5 ≤ P.α := by omega
  have hk3 : 3 ∣ (P.α + 1) / 2 := by rw [hα5]
  have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα_ge5 hk3; have hcoup := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα_ge5).2.2.2.2.2.2 hk3
  have hca := (alpha_five_lock_b_preimages_volet_a_tight K hEff P hα5 hm_lt).resolve_left (not_lt_of_ge (le_trans (pow_le_pow_right₀ hK24.le (by decide)) hn24))
  have hT19 := alpha_five_preimages_sharp_volet_a_upgrade K hEff hodd P hα5 hm_lt; have hT7 := lock_b_alpha_five_product_miracle_tight_abc K hEff hodd hperf P hα5 hm_lt
  have hpm := lock_b_product_miracle_v_bounds_pure_nat hodd hperf P (hα5 ▸ hm_lt)
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀, hs₁, hs₂, hsB, hy₀, hz₁, hz₂, hy, hs₀f, hs₁f, hs₂f, hsBf, _, hF0, hF1, hF2, hBfac, hsBy2, hPs, hPv, _⟩ := alpha_five_exact_three_factorization n P hα5
  have hstruc := alpha_five_pairwise_product_and_eisenstein_tight P hα5 hs₀ hs₁ hs₂ hsB hy₀ hz₁ hz₂ hy hs₀f hs₁f hs₂f hsBf hF0 hF1 hF2 hsBy2 hPs
  have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hα5, show (5 + 1) / 2 / 3 = 1 by decide, pow_one]
  have hk3_eq : (P.α + 1) / 2 = 3 := by omega
  have hAfac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s₂ * z₂ ^ 2 := by rw [hk3_eq, show (3 : ℕ) - 1 = 2 by decide, sigma_one_prime_pow P.hp_prime]; simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, show 1 + P.p + P.p ^ 2 = P.p ^ 2 + P.p + 1 by ring] using hF2
  have hpad := lock_b_half_equations_padic_log_criteria P hα_ge5 hs₂ hsB hz₂ hy hs₂f hsBf hAfac (by rwa [hk3_eq])
  have h219 := hcoup.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁ hs₂ hz₁ hz₂ hs₁f hs₂f (by simpa only [hQ1] using hF1) (by simpa only [hQ1] using hF2); have hS_c := hstruc.2.2.1 0 hsB (Nat.mul_pos hs₁ hs₂) (Nat.mul_pos hs₀ hs₂)
  have hs1p := hT7.1.resolve_left (not_lt_of_ge (le_trans (pow_le_pow_right₀ hK24.le (by decide)) hn24)); have hW24 := hT7.2.2.2.2.resolve_left (not_lt_of_ge hn192)
  have hp32_3 := (hT7.2.2.2.1.resolve_left (not_lt_of_ge (le_trans (pow_le_pow_right₀ hK96.le (by decide)) hn96))).2
  have hAuv4 : eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 := by have h := hW24.1; unfold eulerPreimagesWeightedScore at h; clear * - h; omega
  have hq_s : ∃ q ∈ eulerPreimages P, q ∣ P.s := by
    set Ts := (eulerPreimages P).filter (fun q ↦ q ∣ P.s); have hsp : eulerPreimagesValSum P Ts + eulerPreimagesValSum P (eulerPreimagesNotS P) = 5 := by unfold eulerPreimagesValSum eulerPreimagesNotS; rw [Finset.sum_filter_add_sum_filter_not]; exact hα5 ▸ (eulerPreimages_sum_factorization_and_card_bounds P).1
    obtain ⟨q, hq⟩ := Finset.ne_empty_iff_nonempty.mp fun he : Ts = ∅ ↦ by
      have hz : eulerPreimagesValSum P Ts = 0 := by unfold eulerPreimagesValSum; rw [he, Finset.sum_empty]
      clear * - hsp hz hAuv4; omega
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hΩ19 : 19 ≤ bigOmega n := by have h := ((odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P).2.2.2.1 hα_ge5).1; have h6 := kuhnel_omega_ge_six n hodd hperf; clear * - h h6; omega
  exact not_lt_of_ge hn96 (resLockBAlpha5_total_zero_poly_bound K hEff (a := 0) (b := 1) (R := 0) (S := 0) hodd hperf P
    { hα5 := hα5, hp13 := hsr.2.2.2.2.1, h3m := hsr.1, h3n := hsr.2.1, hn36 := hsr.2.2.1, hm_lt := hm_lt,
      hsb_lt := by simpa only [pow_zero, pow_one] using (by have h := hcoup.1; clear * - h; omega : 1 < P.s),
      hrad_gt := (radical_dvd_self (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne').2, hn17 := by by_contra hc; exact no_odd_perfect_below_10_pow_17 n (Nat.lt_of_not_ge hc) hodd hperf,
      hω6 := kuhnel_omega_ge_six n hodd hperf, h217 := hcoup.1, h15s := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα_ge5).1, hm984 := m_ge_984555 n hodd hperf P, hΩ19 := hΩ19,
      hrad_sq := ((radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα_ge5).1, hrad8_tight := (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1, hrad50_31 := odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα_ge5),
      hthree := ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀, hs₁, hs₂, hsB, hy₀, hz₁, hz₂, hy, hs₀f, hs₁f, hs₂f, hsBf, hF0, hF1, hF2, hBfac, hsBy2, hPs, hPv, h219.1, h219.2, hsB, Nat.mul_pos hs₁ hs₂, Nat.mul_pos hs₀ hs₂, hS_c.1, hS_c.2.1, hstruc.1, hstruc.2.1,
        fun hp31 ↦ let h := hstruc.2.2.2.1 hp31; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 0 hsB (Nat.mul_pos hs₁ hs₂) (Nat.mul_pos hs₀ hs₂)⟩,
        fun hp32 ↦ let h := ((alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure n hodd hperf P hα_ge5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ s₂ sB z₂ y hs₀ hs₁ hs₂ hy₀ hz₁ hz₂ hs₂ hsB hz₂ hy hs₀f hs₁f hs₂f hs₂f hsBf (by simpa only [hQ1] using hF0) (by simpa only [hQ1] using hF1) (by simpa only [hQ1] using hF2) hAfac (by rwa [hk3_eq]) hPs hPv).2.2.2.2.2.2.2 hp32; ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1, (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩,
        hstruc.2.2.2.2.1, hstruc.2.2.2.2.2.2.1, hstruc.2.2.2.2.2.2.2.2.1, ⟨fun ℓ hℓ hℓ2 hmod ↦ let h := hpad.1 ℓ hℓ hℓ2 hmod; ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun ℓ hℓ hℓ2 hmod ↦ let h := hpad.2 ℓ hℓ hℓ2 hmod; ⟨h.1, h.2.1, h.2.2.2⟩⟩⟩,
      hcandA_val := hca.1, hcandA_card := hca.2.1, hcandA_v2 := hT19.2.2.resolve_left (fun h ↦ not_lt_of_ge hn24 h.1), hcandA_p32 := hca.2.2.2, hphi3_not_sq := hT19.1, he1_v2_pure_u := hT19.2.1,
      hv_bounds := ⟨hpm.1, hpm.2.1, hpm.2.2.1⟩, hmiracle := ⟨hpm.2.2.2.1, hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1⟩, halpha5_s1 := ⟨hs1p.1, hs1p.2.1, hs1p.2.2.1, hs1p.2.2.2, hT7.2.1.resolve_left (not_lt_of_ge (le_trans (pow_le_pow_right₀ hK24.le (by decide)) hn24))⟩,
      halpha5_div := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα_ge5 hk3).2 hα5, halpha5_score := ⟨hW24.1, hAuv4, hq_s, hW24.2.1, fun hp32 ↦ ⟨(hp32_3 hp32).1, (hp32_3 hp32).2, hW24.2.2 hp32⟩⟩,
      hkanold := ⟨no_odd_perfect_all_m_factorization_eq_five n hodd hperf P, no_odd_perfect_all_m_factorization_eq_ten n hodd hperf P, no_odd_perfect_all_m_factorization_eq_twelve n hodd hperf P, no_odd_perfect_all_m_factorization_eq_sixteen n hodd hperf P, no_odd_perfect_all_m_factorization_eq_seventeen n hodd hperf P,
        no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P, no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P, no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P, no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P, no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩ })

/-! ### Block 5 — Anti-Spoof Filter & Exact Arithmetic Witnesses -/

/-- Certified anti-spoof filter on Descartes' spoof `198585576189`, Vieta-minus Pell witness `(129, 337)`,
and all critical exponent balances. -/
theorem descartesSpoof_lockB_alpha5_total_kill_filter :
    IsSpoofPerfect descartesSpoof ∧ spoofValue descartesSpoof = 198585576189 ∧ ¬ Nat.Prime 22021 ∧
    (129 % 4 = 1 ∧ 129 - 1 = 2 * 8 ^ 2 ∧ 2 ∣ 8 ∧ 129 ^ 2 + 337 ^ 2 - 129 + 337 + 1 = 3 * 129 * 337) ∧
    (3 ^ 8 < 19 ^ 3 ∧ 3 ^ 13 ≤ 2 * 4 ^ 12 ∧ 15 * 1189 ≤ 714 * 25 ∧ 3 * 714 < 2200 ∧ 238 * 3 = 714) :=
  ⟨descartesSpoof_isSpoofPerfect, by decide, by norm_num,
   ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

end Strategy.Proofs
