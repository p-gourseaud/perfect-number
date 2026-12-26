module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions

import Assumptions.Proofs.Euler
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.AlphaMod16AndCompositeClosure
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.EulerExponent
import Strategy.Proofs.LockBDrisDeepClosure
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockCOmegaGeThreeDeep
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.RealQuadStormerPellAndRunge
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`5 ≤ α`, `ω(d) = 3`) Engine — Shared `N = 240` *abc* Engine, Pure-`ℕ` Pillars U1/U2,
Total `9 ≤ α ∧ ω(d) = 3` Closure under `EffectiveABC` Alone, & General-`k` Closure

Self-contained Lean `v4.37.0` module (complete proofs, pure standard foundations,
zero global typeclass declarations [`IMP-06`], strictly anti-`IMP-12`):
- **Block 0** (PUBLIC for reuse in `LockCAlphaGeFiveOmegaThreeZeroPolyClosure`):
  general `N` & `N = 240` *abc* engine (`19 < K (1 / 240)`, Euler-*abc* on `s`, `sA`, `sB`,
  even-power `σ` *abc*, `Φ₃ = p^c` (`3 ≤ c`), `k ^ 10 ≤ 5000 * 5 ^ k`, `¬ (9 ∣ p^2 ± p + 1)`).
- **Block 1** (PUBLIC for reuse):
  unconditional pure-`ℕ` Pillar U1 (`∃ q ∈ P.index.primeFactors, q < ((P.α + 1) / 2) * (P.p + 1)`)
  via `no_sq_sigma_three_even_pow_eq_one_mod_four` + `lte_alt_pow_odd_prime`, and Pillar U2
  congruence caps `dual_modulus_pow_cap_u2a`, `mod_p_phi3_cap_u2b`, `quad_factor_cap_u2c`,
  `half_add_one_e2_cap_u2d`, and `alpha5_quartic_e2_cap_u2e`.
- **Block 2**: 100% 0-`Poly`, 0-`JRB`, 0-`hTV` closure of `9 ≤ P.α ∧ P.p ^ P.α < P.m ∧ ω(P.index) = 3`
  under `EffectiveABCConjectureStmt K` alone (`lock_c_alpha_ge_nine_omega_three_closed_of_effective_abc`).
- **Block 3**: General-`k` (`ω(d) ≤ k`, `5 ≤ P.α`, large `e_max`) closure under `EffectiveABC` alone
  (`lock_c_alpha_ge_five_general_k_large_emax_closed_of_effective_abc`) and certified anti-spoof
  filter (`descartes_and_voight_alpha_ge5_omega3_engine_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Shared `N = 240` *abc* Engine & Arithmetic Utilities (PUBLIC) -/

/-- Radical upper bound from divisibility into a power `a ∣ M ^ k`. -/
theorem rad_le_of_dvd_pow_lc53 {a M k : ℕ} (hM : 0 < M) (hd : a ∣ M ^ k) : radical a ≤ M :=
  radical_le_of_primeFactors_dvd hM fun _ hr ↦
    (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hd)

/-- General-`N` integer-power form of `EffectiveABCConjectureStmt K` at `ε = 1 / N`. -/
theorem abc_nat_pow_of_rad_le_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {N a b c R : ℕ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (heq : a + b = c)
    (hcop : Nat.Coprime a b) (hR : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_pos
  obtain ⟨hK_pos, hK⟩ := hABC (1 / (N : ℝ)) hε_pos
  have h1 : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le (hK a b c ha hb heq hcop) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR) (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ h1 (Nat.cast_nonneg c) hN.ne'
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 + 1 / (N : ℝ))) N,
    ← Real.rpow_mul (Nat.cast_nonneg R)] at hpow
  have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    field_simp [hN_pos.ne']; push_cast; ring
  rw [hexp, Real.rpow_natCast] at hpow
  exact hpow

/-- `N = 240` power form of `EffectiveABCConjectureStmt K`. -/
theorem abc240_pow_of_rad_le_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (heq : a + b = c) (hcop : Nat.Coprime a b)
    (hR : radical (a * b * c) ≤ R) :
    (c : ℝ) ^ 240 < K (1 / 240) ^ 240 * (R : ℝ) ^ 241 := by
  have h := abc_nat_pow_of_rad_le_lc53 hABC (N := 240) (by decide) ha hb heq hcop hR
  simpa only [Nat.cast_ofNat] using h

/-- Universal effective lower bound `(19 : ℝ) < K (1 / 240)` from the classical *abc* triple
`1 + 4374 = 4375` (`rad ≤ 210`). -/
theorem nineteen_lt_K_240_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    (19 : ℝ) < K (1 / 240) := by
  have hpow := abc240_pow_of_rad_le_lc53 hABC (a := 1) (b := 4374) (c := 4375) (R := 210)
    (by decide) (by decide) (by decide) (Nat.coprime_one_left 4374)
    (rad_le_of_dvd_pow_lc53 (M := 210) (k := 7) (by decide) (by decide))
  have hstep16 : (4 : ℝ) < ((4375 : ℝ) / (3990 : ℝ)) ^ 16 := by norm_num
  have hstep64 : (210 : ℝ) < ((4375 : ℝ) / (3990 : ℝ)) ^ 64 := by
    calc (210 : ℝ) < (4 : ℝ) ^ 4 := by norm_num
      _ < (((4375 : ℝ) / (3990 : ℝ)) ^ 16) ^ 4 := pow_lt_pow_left₀ hstep16 (by norm_num) (by decide)
      _ = ((4375 : ℝ) / (3990 : ℝ)) ^ 64 := by rw [← pow_mul]
  have hstep240 : (210 : ℝ) < ((4375 : ℝ) / (3990 : ℝ)) ^ 240 :=
    lt_of_lt_of_le hstep64 (pow_le_pow_right₀ (by norm_num) (by decide))
  have hnum : (19 : ℝ) ^ 240 * (210 : ℝ) ^ 241 < ((4375 : ℕ) : ℝ) ^ 240 := by
    have hmul : (210 : ℝ) * (3990 : ℝ) ^ 240 < ((4375 : ℕ) : ℝ) ^ 240 := by
      have hdiv := mul_lt_mul_of_pos_right hstep240 (pow_pos (by norm_num : (0 : ℝ) < 3990) 240)
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 240 (by norm_num : (3990 : ℝ) ≠ 0))] at hdiv
      simpa only [Nat.cast_ofNat] using hdiv
    calc (19 : ℝ) ^ 240 * (210 : ℝ) ^ 241
        = (210 : ℝ) * ((19 : ℝ) * 210) ^ 240 := by rw [mul_pow, pow_succ]; ring
      _ = (210 : ℝ) * (3990 : ℝ) ^ 240 := by norm_num
      _ < ((4375 : ℕ) : ℝ) ^ 240 := hmul
  exact lt_of_pow_lt_pow_left₀ 240 (hABC (1 / 240) (by norm_num)).1.le
    (lt_of_mul_lt_mul_right (lt_trans hnum hpow) (by positivity))

/-- Absorb a numeric constant `c ^ a < 19 ^ e` into a power of `K > 19`. -/
theorem const_mul_K_pow_lt_lc53 {K c : ℝ} (h19 : (19 : ℝ) < K) {a b e : ℕ}
    (he : 0 < e) (hc : c ^ a < (19 : ℝ) ^ e) : c ^ a * K ^ b < K ^ (e + b) := by
  rw [pow_add]
  exact mul_lt_mul_of_pos_right
    (lt_trans hc (pow_lt_pow_left₀ h19 (by norm_num) he.ne')) (pow_pos (by linarith) b)

/-- Power elimination between `x ^ a < A * y ^ b` and `y ^ c < B * x ^ d`. -/
theorem elim_pow_lc53 {x y A B : ℝ} (hx : 0 < x) (hy : 0 < y) {a b c d : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hsub : d * b ≤ a * c)
    (h1 : x ^ a < A * y ^ b) (h2 : y ^ c < B * x ^ d) : x ^ (a * c - d * b) < A ^ c * B ^ b := by
  have hA : 0 < A := pos_of_mul_pos_left (lt_trans (pow_pos hx a) h1) (by positivity)
  refine lt_of_mul_lt_mul_right (a := x ^ (d * b)) ?_ (by positivity)
  calc x ^ (a * c - d * b) * x ^ (d * b) = (x ^ a) ^ c := by
        rw [← pow_add, Nat.sub_add_cancel hsub, pow_mul]
    _ < (A * y ^ b) ^ c := pow_lt_pow_left₀ h1 (by positivity) hc.ne'
    _ = A ^ c * (y ^ c) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b c]
    _ < A ^ c * (B * x ^ d) ^ b :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h2 (by positivity) hb.ne') (pow_pos hA c)
    _ = (A ^ c * B ^ b) * x ^ (d * b) := by rw [mul_pow, ← pow_mul]; ring

/-- Scaled `p ^ α < K ^ D` extraction from `p ^ A < K ^ B` with `C * α ≤ A` and `B < C * D`. -/
theorem p_pow_alpha_lt_of_scaled_lc53 {p K : ℝ} (hp : 1 ≤ p) (hK : 1 < K)
    {α A B C D : ℕ} (h : p ^ A < K ^ B) (hCA : C * α ≤ A) (hBD : B < C * D) : p ^ α < K ^ D :=
  lt_of_pow_lt_pow_left₀ C (by positivity) <| by
    calc (p ^ α) ^ C = p ^ (C * α) := by rw [← pow_mul, mul_comm]
      _ ≤ p ^ A := pow_le_pow_right₀ hp hCA
      _ < K ^ B := h
      _ < K ^ (C * D) := pow_lt_pow_right₀ hK hBD
      _ = (K ^ D) ^ C := by rw [← pow_mul, mul_comm]

/-- Euler-*abc* bound on `P.s` at `N = 240`: `p ^ (239 * α - 484) < K(1/240) ^ 480 * s ^ 241`. -/
theorem euler_abc_240_s_bound_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (P.p : ℝ) ^ (239 * P.α - 484) < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hR_pos : 0 < (P.p - 1) * P.s * P.v * P.p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hs_pos) P.hv_pos) P.hp_prime.pos
  have hrad : radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) ≤
      (P.p - 1) * P.s * P.v * P.p := by
    refine rad_le_of_dvd_pow_lc53 (k := P.α + 1) hR_pos ?_
    have h2 : 2 * (P.p - 1) ∣ (P.p - 1) ^ (P.α + 1) := dvd_trans
      (by rw [sq]; exact Nat.mul_dvd_mul_right (by have := P.hp4; omega : 2 ∣ P.p - 1) (P.p - 1))
      (pow_dvd_pow _ (by omega))
    rw [mul_pow, mul_pow, mul_pow,
      show 1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) =
        (2 * (P.p - 1)) * P.s * P.v ^ 2 * P.p ^ (P.α + 1) by ring]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h2 (dvd_pow_self P.s (by omega)))
      (pow_dvd_pow P.v (by omega))) dvd_rfl
  have h1 : (P.p : ℝ) ^ (240 * (P.α + 1)) <
      K (1 / 240) ^ 240 * (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ 241 := by
    simpa only [Nat.cast_pow, ← pow_mul, mul_comm] using abc240_pow_of_rad_le_lc53 hABC Nat.zero_lt_one
      (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2)))
      heq (Nat.coprime_one_left _) hrad
  have h2 : (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ 2 < (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4) := by
    have hpsv : (P.p - 1) * P.s * P.v ^ 2 < P.p ^ (P.α + 1) := by
      have : 2 * ((P.p - 1) * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by linarith
      omega
    exact_mod_cast (calc ((P.p - 1) * P.s * P.v * P.p) ^ 2
        = ((P.p - 1) * P.s * P.v ^ 2 * (P.p - 1)) * (P.s * P.p ^ 2) := by ring
      _ < (P.p ^ (P.α + 1) * P.p) * (P.s * P.p ^ 2) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hpsv (by omega))
            (Nat.mul_pos P.hs_pos (pow_pos P.hp_prime.pos 2))
      _ = P.s * P.p ^ (P.α + 4) := by
          rw [show P.α + 4 = (P.α + 1) + 1 + 2 by omega, pow_add, pow_add, pow_one]; ring)
  simpa only [show 240 * (P.α + 1) * 2 - (P.α + 4) * 241 = 239 * P.α - 484 by omega, ← pow_mul] using
    elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hR_pos)
      (by decide) (by decide) (by omega) h1 h2

/-- Euler-*abc* bound on `sA` (`σ 1 (p ^ (k - 1)) = sA * x ^ 2`) at `N = 240` for `4 ≤ k`:
`p ^ (239 * k - 723) < K(1/240) ^ 480 * sA ^ 241`. -/
theorem euler_abc_240_sA_bound_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {p k sA x : ℕ} (hp : p.Prime) (hk4 : 4 ≤ k) (hsA_pos : 0 < sA) (hx_pos : 0 < x)
    (hA : σ 1 (p ^ (k - 1)) = sA * x ^ 2) :
    (p : ℝ) ^ (239 * k - 723) < K (1 / 240) ^ 480 * (sA : ℝ) ^ 241 := by
  have hp2 := hp.two_le
  have heq : 1 + (p - 1) * (sA * x ^ 2) = p ^ k := by
    have h := one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
    rwa [hA, show k - 1 + 1 = k by omega] at h
  have hR_pos : 0 < (p - 1) * sA * x * p :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hsA_pos) hx_pos) hp.pos
  have hrad : radical (1 * ((p - 1) * (sA * x ^ 2)) * p ^ k) ≤ (p - 1) * sA * x * p := by
    refine rad_le_of_dvd_pow_lc53 (k := k) hR_pos ?_
    rw [mul_pow, mul_pow, mul_pow,
      show 1 * ((p - 1) * (sA * x ^ 2)) * p ^ k = (p - 1) * sA * x ^ 2 * p ^ k by ring]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_pow_self (p - 1) (by omega))
      (dvd_pow_self sA (by omega))) (pow_dvd_pow x (by omega))) dvd_rfl
  have h1 : (p : ℝ) ^ (240 * k) < K (1 / 240) ^ 240 * (((p - 1) * sA * x * p : ℕ) : ℝ) ^ 241 := by
    simpa only [Nat.cast_pow, ← pow_mul, mul_comm] using abc240_pow_of_rad_le_lc53 hABC Nat.zero_lt_one
      (Nat.mul_pos (by omega) (Nat.mul_pos hsA_pos (pow_pos hx_pos 2))) heq (Nat.coprime_one_left _) hrad
  have h2 : (((p - 1) * sA * x * p : ℕ) : ℝ) ^ 2 < (sA : ℝ) * (p : ℝ) ^ (k + 3) := by
    have hlt : (p - 1) * (sA * x ^ 2) < p ^ k := by omega
    exact_mod_cast (calc ((p - 1) * sA * x * p) ^ 2
        = ((p - 1) * (sA * x ^ 2) * (p - 1)) * (sA * p ^ 2) := by ring
      _ < (p ^ k * p) * (sA * p ^ 2) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hlt (by omega))
            (Nat.mul_pos hsA_pos (pow_pos hp.pos 2))
      _ = sA * p ^ (k + 3) := by rw [show k + 3 = k + 1 + 2 by omega, pow_add, pow_add, pow_one]; ring)
  simpa only [show 240 * k * 2 - (k + 3) * 241 = 239 * k - 723 by omega, ← pow_mul] using
    elim_pow_lc53 (by exact_mod_cast hp.pos) (by exact_mod_cast hR_pos)
      (by decide) (by decide) (by omega) h1 h2

/-- Euler-*abc* bound on `sB` (`p ^ k + 1 = 2 * sB * y ^ 2`) at `N = 240` for `3 ≤ k`:
`p ^ (239 * k - 482) < 2 ^ 241 * K(1/240) ^ 480 * sB ^ 241`. -/
theorem euler_abc_240_sB_bound_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {p k sB y : ℕ} (hp : p.Prime) (hk3 : 3 ≤ k) (hsB_pos : 0 < sB) (hy_pos : 0 < y)
    (hB : p ^ k + 1 = 2 * sB * y ^ 2) :
    (p : ℝ) ^ (239 * k - 482) < 2 ^ 241 * K (1 / 240) ^ 480 * (sB : ℝ) ^ 241 := by
  set c : ℕ := 2 * sB * y ^ 2
  have hc_pos : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide) hsB_pos) (pow_pos hy_pos 2)
  have hR_pos : 0 < 2 * p * sB * y :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hsB_pos) hy_pos
  have hrad : radical (1 * p ^ k * c) ≤ 2 * p * sB * y := by
    refine rad_le_of_dvd_pow_lc53 (k := k) hR_pos ?_
    rw [mul_pow, mul_pow, mul_pow,
      show 1 * p ^ k * c = 2 * p ^ k * sB * y ^ 2 by dsimp only [c]; ring]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_pow_self 2 (by omega)) dvd_rfl)
      (dvd_pow_self sB (by omega))) (pow_dvd_pow y (by omega))
  have h1 : (c : ℝ) ^ 240 < K (1 / 240) ^ 240 * ((2 * p * sB * y : ℕ) : ℝ) ^ 241 :=
    abc240_pow_of_rad_le_lc53 hABC Nat.zero_lt_one (pow_pos hp.pos k) (by omega)
      (Nat.coprime_one_left _) hrad
  have hsq := pow_lt_pow_left₀ h1 (by positivity) (by decide : 2 ≠ 0)
  have hR2 : ((2 * p * sB * y : ℕ) : ℝ) ^ 2 = 2 * (p : ℝ) ^ 2 * (sB : ℝ) * (c : ℝ) := by
    dsimp only [c]; push_cast; ring
  have hc239 : (c : ℝ) ^ 239 < 2 ^ 241 * K (1 / 240) ^ 480 * (p : ℝ) ^ 482 * (sB : ℝ) ^ 241 := by
    refine lt_of_mul_lt_mul_right (a := (c : ℝ) ^ 241) ?_ (by positivity)
    calc (c : ℝ) ^ 239 * (c : ℝ) ^ 241 = ((c : ℝ) ^ 240) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 240 * ((2 * p * sB * y : ℕ) : ℝ) ^ 241) ^ 2 := hsq
      _ = K (1 / 240) ^ 480 * (((2 * p * sB * y : ℕ) : ℝ) ^ 2) ^ 241 := by ring
      _ = K (1 / 240) ^ 480 * (2 * (p : ℝ) ^ 2 * (sB : ℝ) * (c : ℝ)) ^ 241 := by rw [hR2]
      _ = (2 ^ 241 * K (1 / 240) ^ 480 * (p : ℝ) ^ 482 * (sB : ℝ) ^ 241) * (c : ℝ) ^ 241 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
  have hpk_lt_c : (p : ℝ) ^ k < (c : ℝ) := by exact_mod_cast (by omega : p ^ k < c)
  refine lt_of_mul_lt_mul_right (a := (p : ℝ) ^ 482) ?_ (by positivity)
  calc (p : ℝ) ^ (239 * k - 482) * (p : ℝ) ^ 482
      = ((p : ℝ) ^ k) ^ 239 := by
        rw [← pow_add, show 239 * k - 482 + 482 = 239 * k by omega, ← pow_mul, mul_comm]
    _ < (c : ℝ) ^ 239 := pow_lt_pow_left₀ hpk_lt_c (by positivity) (by decide)
    _ < (2 ^ 241 * K (1 / 240) ^ 480 * (sB : ℝ) ^ 241) * (p : ℝ) ^ 482 := by linarith

/-- Even-power `σ` *abc* bound at `N = 240`:
`(q : ℝ) ^ (480 * e - 242) < K (1 / 240) ^ 240 * (R : ℝ) ^ 241`. -/
theorem sigma_even_abc_240_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q e R : ℕ} (hq : q.Prime) (he : 1 ≤ e) (hR_pos : 0 < R)
    (hR : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ R) :
    (q : ℝ) ^ (480 * e - 242) < K (1 / 240) ^ 240 * (R : ℝ) ^ 241 := by
  have hq2 := hq.two_le
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hrad : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * R := by
    refine le_trans (b := (q - 1) * q * R)
      (radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (by omega) hq.pos) hR_pos) fun r hr ↦ ?_)
      (Nat.mul_le_mul_right R (by rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)))
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp hrd with h1 | hqp
    · rcases hrp.dvd_mul.mp h1 with hq1 | hσ
      · exact dvd_trans hq1 ⟨q * R, by ring⟩
      · exact dvd_trans (hR r (Nat.mem_primeFactors.mpr ⟨hrp, hσ, hσ_pos.ne'⟩)) ⟨(q - 1) * q, by ring⟩
    · exact dvd_trans (hrp.dvd_of_dvd_pow hqp) ⟨(q - 1) * R, by ring⟩
  refine lt_of_mul_lt_mul_right (a := (q : ℝ) ^ 482) ?_ (by positivity)
  calc (q : ℝ) ^ (480 * e - 242) * (q : ℝ) ^ 482 = ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ 240 := by
        rw [← pow_add, show 480 * e - 242 + 482 = (2 * e + 1) * 240 by omega, Nat.cast_pow, ← pow_mul]
    _ < K (1 / 240) ^ 240 * ((q ^ 2 * R : ℕ) : ℝ) ^ 241 :=
        abc240_pow_of_rad_le_lc53 hABC Nat.zero_lt_one (Nat.mul_pos (by omega) hσ_pos)
          (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad
    _ = K (1 / 240) ^ 240 * (R : ℝ) ^ 241 * (q : ℝ) ^ 482 := by push_cast; rw [mul_pow, ← pow_mul]; ring

/-- Helper: `2 ^ 241 < K (1 / 240) ^ 61`. -/
theorem two_pow_241_lt_K240_pow_61_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    (2 : ℝ) ^ 241 < K (1 / 240) ^ 61 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have h24 : (2 : ℝ) ^ 4 < (19 : ℝ) := by norm_num
  have h240 : (2 : ℝ) ^ 240 < (19 : ℝ) ^ 60 := by
    calc (2 : ℝ) ^ 240 = ((2 : ℝ) ^ 4) ^ 60 := by rw [← pow_mul]
      _ < (19 : ℝ) ^ 60 := pow_lt_pow_left₀ h24 (by norm_num) (by decide)
  have h241 : (2 : ℝ) ^ 241 < (19 : ℝ) ^ 61 := by
    rw [pow_succ, pow_succ]
    exact mul_lt_mul'' h240 (by norm_num) (by positivity) (by positivity)
  exact lt_trans h241 (pow_lt_pow_left₀ h19 (by norm_num) (by decide))

/-- *abc*(1/240) bound on `q ^ 2 + q + 1 = p ^ c` (`3 ≤ c`): `(q : ℝ) < K (1 / 240) ^ 4`. -/
theorem phi3_eq_prime_pow_ge3_abc240_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q p c : ℕ} (hq : q.Prime) (hp : p.Prime) (hc3 : 3 ≤ c) (hEq : q ^ 2 + q + 1 = p ^ c) :
    (q : ℝ) < K (1 / 240) ^ 4 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hσ2 : σ 1 (q ^ (2 * 1)) = q ^ 2 + q + 1 := by
    rw [mul_one, sigma_one_prime_pow hq 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hR : ∀ r ∈ (σ 1 (q ^ (2 * 1))).primeFactors, r ∣ p := fun r hr ↦ by
    rw [hσ2, hEq] at hr
    exact (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
  have hq238 : (q : ℝ) ^ 238 < K (1 / 240) ^ 240 * (p : ℝ) ^ 241 := by
    simpa only [show 480 * 1 - 242 = 238 by decide] using sigma_even_abc_240_lc53 hABC hq le_rfl hp.pos hR
  have hp3 : (p : ℝ) ^ 3 < (2 : ℝ) * (q : ℝ) ^ 2 := by
    have hq2 := hq.two_le
    exact_mod_cast (calc p ^ 3 ≤ p ^ c := Nat.pow_le_pow_right hp.pos hc3
      _ = q ^ 2 + q + 1 := hEq.symm
      _ < 2 * q ^ 2 := by nlinarith)
  have h232 : (q : ℝ) ^ 232 < (2 : ℝ) ^ 241 * K (1 / 240) ^ 720 :=
    lt_of_lt_of_eq (elim_pow_lc53 (by exact_mod_cast hq.pos) (by exact_mod_cast hp.pos)
      (by decide) (by decide) (by decide) hq238 hp3) (by ring)
  have h2K := two_pow_241_lt_K240_pow_61_lc53 hABC
  have h781 : (q : ℝ) ^ 232 < K (1 / 240) ^ 781 := by
    calc (q : ℝ) ^ 232 < (2 : ℝ) ^ 241 * K (1 / 240) ^ 720 := h232
      _ < K (1 / 240) ^ 61 * K (1 / 240) ^ 720 :=
          mul_lt_mul_of_pos_right h2K (pow_pos (by linarith) 720)
      _ = K (1 / 240) ^ 781 := by rw [← pow_add]
  exact lt_of_pow_lt_pow_left₀ 232 (by positivity) <|
    lt_trans h781 (by rw [← pow_mul]; exact pow_lt_pow_right₀ (by linarith) (by decide))

/-- Polynomial-vs-exponential domination `k ^ 10 ≤ 5000 * 5 ^ k` for all `k : ℕ` (Prober Fix #2). -/
theorem k_pow_ten_le_lc53 (k : ℕ) : k ^ 10 ≤ 5000 * 5 ^ k := by
  by_cases hk6 : k < 6
  · interval_cases k <;> norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
    clear hk6
    induction t with
    | zero => norm_num
    | succ t ih =>
      have h67 : 6 * (t + 1 + 6) ≤ 7 * (t + 6) := by omega
      have hpow : (6 * (t + 1 + 6)) ^ 10 ≤ (7 * (t + 6)) ^ 10 := Nat.pow_le_pow_left h67 10
      have hstep : (t + 1 + 6) ^ 10 ≤ 5 * (t + 6) ^ 10 := by
        have hmul : 6 ^ 10 * (t + 1 + 6) ^ 10 ≤ 6 ^ 10 * (5 * (t + 6) ^ 10) := by
          calc 6 ^ 10 * (t + 1 + 6) ^ 10 = (6 * (t + 1 + 6)) ^ 10 := (mul_pow _ _ _).symm
            _ ≤ (7 * (t + 6)) ^ 10 := hpow
            _ = 7 ^ 10 * (t + 6) ^ 10 := mul_pow _ _ _
            _ ≤ (6 ^ 10 * 5) * (t + 6) ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
            _ = 6 ^ 10 * (5 * (t + 6) ^ 10) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
      calc (t + 1 + 6) ^ 10 ≤ 5 * (t + 6) ^ 10 := hstep
        _ ≤ 5 * (5000 * 5 ^ (t + 6)) := Nat.mul_le_mul_left 5 ih
        _ = 5000 * 5 ^ (t + 1 + 6) := by
            rw [show t + 1 + 6 = (t + 6) + 1 by omega, pow_succ]; ring

/-- Universal mod-9 obstruction: `9` never divides `p ^ 2 + p + 1` or `p ^ 2 - p + 1`. -/
theorem not_nine_dvd_quad_pm_self_add_one_lc53 (p : ℕ) :
    ¬ (9 ∣ p ^ 2 + p + 1) ∧ ¬ (9 ∣ p ^ 2 - p + 1) := by
  have hZ : ∀ x : ZMod 9, x ^ 2 + x + 1 ≠ 0 ∧ x ^ 2 - x + 1 ≠ 0 := by decide
  constructor
  · intro h9
    have h0 := (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) 9).mpr h9
    push_cast at h0
    exact (hZ (p : ZMod 9)).1 h0
  · intro h9
    by_cases hp0 : p = 0
    · subst hp0; revert h9; decide
    · have hle : p ≤ p ^ 2 := by nlinarith
      have h0 := (ZMod.natCast_eq_zero_iff (p ^ 2 - p + 1) 9).mpr h9
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] at h0
      exact (hZ (p : ZMod 9)).2 h0

/-! ### Block 1 — Unconditional Pure-`ℕ` Pillars U1 & U2 (PUBLIC) -/

/-- **Ljunggren `q = 3` Mod-4 Corollary**: for any prime `p ≡ 1 [MOD 4]` and `e ≥ 1`,
`σ 1 (3 ^ (2 * e))` can never equal `(p ^ c) ^ 2` (3-line proof via `sq_sigma_three_pow_even_iff`). -/
theorem no_sq_sigma_three_even_pow_eq_one_mod_four {e p c : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (he : 1 ≤ e) :
    σ 1 (3 ^ (2 * e)) ≠ (p ^ c) ^ 2 := by
  let _ := hp
  intro h
  rcases sq_sigma_three_pow_even_iff.mp h with ⟨he0, _⟩ | ⟨_, hpc11⟩
  · omega
  · have hmod : p ^ c % 4 = 1 := by rw [Nat.pow_mod, hp4, one_pow]; decide
    omega

private lemma lte_alt_pow_prime_step_lc53 {w q : ℕ} (hw : w.Prime) (hw_odd : Odd w)
    (hd : w ∣ q + 1) : ((q ^ w + 1) / (q + 1)).factorization w = 1 := by
  have hw3 : 3 ≤ w := by rcases hw_odd with ⟨u, rfl⟩; have := hw.two_le; omega
  rcases hd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by by_contra h; rw [show t = 0 by omega, mul_zero] at ht; omega
  set M := (q ^ w + 1) / (q + 1)
  have hM_mul : (q + 1) * M = q ^ w + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hw_odd).1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
  have hM_Z : (M : ℤ) = ∑ j ∈ Finset.range w,
      (w.choose (j + 1) : ℤ) * ((t : ℤ) * w) ^ j * (-1 : ℤ) ^ (w - (j + 1)) := by
    apply mul_left_cancel₀ (show (t : ℤ) * w ≠ 0 by positivity)
    have hqZ : (q : ℤ) = (t : ℤ) * w + (-1 : ℤ) := by
      have : ((q + 1 : ℕ) : ℤ) = ((w * t : ℕ) : ℤ) := congrArg Nat.cast ht; push_cast at this; linarith
    have h1 : (t : ℤ) * w * (M : ℤ) = (q : ℤ) ^ w + 1 := by
      have : (((q + 1) * M : ℕ) : ℤ) = ((q ^ w + 1 : ℕ) : ℤ) := congrArg Nat.cast hM_mul
      rw [ht] at this; push_cast at this; linarith
    rw [h1, hqZ, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Nat.sub_zero, Odd.neg_pow hw_odd, one_pow, neg_add_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [show Finset.range w = Finset.range ((w - 1) + 1) by congr 1; omega, Finset.sum_range_succ',
    show (w.choose (0 + 1) : ℤ) * ((t : ℤ) * w) ^ 0 * (-1 : ℤ) ^ (w - (0 + 1)) = (w : ℤ) by
      rw [zero_add, Nat.choose_one_right, pow_zero, mul_one,
        show (-1 : ℤ) ^ (w - 1) = 1 by
          rcases hw_odd with ⟨u, rfl⟩; rw [Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow],
        mul_one]] at hM_Z
  have htail2 : ((w ^ 2 : ℕ) : ℤ) ∣ ∑ j ∈ Finset.range (w - 1),
      (w.choose (j + 1 + 1) : ℤ) * ((t : ℤ) * w) ^ (j + 1) * (-1 : ℤ) ^ (w - (j + 1 + 1)) :=
    Finset.dvd_sum fun j _ ↦ by
      cases j with
      | zero =>
        rw [show (w.choose (0 + 1 + 1) : ℤ) * ((t : ℤ) * w) ^ (0 + 1) = ((w.choose 2 : ℤ) * w) * t by ring]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by
          push_cast; rw [sq]
          exact mul_dvd_mul_right (Int.natCast_dvd_natCast.mpr (hw.dvd_choose_self (by decide) (by omega))) _) _) _
      | succ j =>
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (by push_cast; exact pow_dvd_pow _ (by omega)) _) _) _
  have hge1 : 1 ≤ M.factorization w := hw.factorization_pos_of_dvd hM_pos.ne'
    (Int.natCast_dvd_natCast.mp (hM_Z ▸ dvd_add (dvd_trans ⟨(w : ℤ), by push_cast; ring⟩ htail2) (dvd_refl _)))
  have hlt2 : ¬ 2 ≤ M.factorization w := fun h2 ↦ by
    have := Nat.le_of_dvd hw.pos (Int.natCast_dvd_natCast.mp ((dvd_add_right htail2).mp
      (hM_Z ▸ Int.natCast_dvd_natCast.mpr ((hw.pow_dvd_iff_le_factorization hM_pos.ne').mpr h2))))
    nlinarith
  omega

private lemma lte_alt_pow_coprime_lc53 {w q m : ℕ} (hw : w.Prime) (hm_odd : Odd m)
    (hd : w ∣ q + 1) (hnd : ¬ w ∣ m) : (q ^ m + 1).factorization w = (q + 1).factorization w := by
  set M := (q ^ m + 1) / (q + 1)
  have hM_mul : (q + 1) * M = q ^ m + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hm_odd).1
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
  have hndM : ¬ w ∣ M := fun hwM ↦ by
    let : Fact w.Prime := ⟨hw⟩
    have hq1 : (q : ZMod w) = -1 := eq_neg_of_add_eq_zero_left (by
      simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (q + 1) w).mpr hd)
    have h0 : ((M : ℤ) : ZMod w) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd_natCast.mpr hwM)
    rw [(alt_geom_dvd_and_eval hm_odd).2, Int.cast_sum] at h0
    exact hnd ((ZMod.natCast_eq_zero_iff m w).mp (by
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hq1,
        ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] using h0))
  rw [← hM_mul, Nat.factorization_mul (Nat.succ_ne_zero q) hM_pos.ne', add_apply,
    Nat.factorization_eq_zero_of_not_dvd hndM, add_zero]

/-- **Lifting the Exponent (`p ^ k + 1`) for Odd Prime `w` and Odd Exponent `k`**:
whenever `w ∣ p + 1`, `v_w(p ^ k + 1) = v_w(p + 1) + v_w(k)`. -/
theorem lte_alt_pow_odd_prime {w p k : ℕ} (hw : w.Prime) (hw_odd : Odd w)
    (hk_odd : Odd k) (hd : w ∣ p + 1) :
    (p ^ k + 1).factorization w = (p + 1).factorization w + k.factorization w := by
  have hk_ne0 : k ≠ 0 := by rcases hk_odd with ⟨t, rfl⟩; omega
  have hpow_step : ∀ a : ℕ, w ∣ p ^ (w ^ a) + 1 ∧
      (p ^ (w ^ a) + 1).factorization w = (p + 1).factorization w + a := by
    intro a
    induction a with
    | zero => rw [pow_zero, pow_one, add_zero]; exact ⟨hd, rfl⟩
    | succ a ih =>
      set q := p ^ (w ^ a)
      have hqw : p ^ (w ^ (a + 1)) + 1 = q ^ w + 1 := by rw [pow_succ, pow_mul]
      have hM_mul : (q + 1) * ((q ^ w + 1) / (q + 1)) = q ^ w + 1 :=
        Nat.mul_div_cancel' (alt_geom_dvd_and_eval hw_odd).1
      have hM_pos : 0 < (q ^ w + 1) / (q + 1) :=
        Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM_mul; omega
      refine ⟨hqw ▸ dvd_trans ih.1 (alt_geom_dvd_and_eval hw_odd).1, ?_⟩
      rw [hqw, ← hM_mul, Nat.factorization_mul (Nat.succ_ne_zero q) hM_pos.ne', add_apply,
        lte_alt_pow_prime_step_lc53 hw hw_odd ih.1, ih.2]; omega
  set a := k.factorization w
  set m := ordCompl[w] k
  have hk_split : w ^ a * m = k := Nat.ordProj_mul_ordCompl_eq_self k w
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hk_odd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hm_ev) ⟨w ^ a, by rw [mul_comm, hk_split]⟩))
    · exact hm_od
  have hndm : ¬ w ∣ m := Nat.not_dvd_ordCompl hw hk_ne0
  have hwa := hpow_step a
  rw [← hk_split, pow_mul, lte_alt_pow_coprime_lc53 hw hm_odd hwa.1 hndm, hwa.2]

/-- **Pillar U1 (Unconditional Small Index Prime for ALL `5 ≤ P.α`)**:
Every odd perfect number with `5 ≤ P.α` admits a prime `q ∈ P.index.primeFactors` satisfying
`q < ((P.α + 1) / 2) * (P.p + 1)`. -/
theorem opn_alpha_ge_five_exists_small_index_prime
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ∃ q ∈ P.index.primeFactors, q < ((P.α + 1) / 2) * (P.p + 1) := by
  let _ := hodd; let _ := hperf
  set k : ℕ := (P.α + 1) / 2
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk3 : 3 ≤ k := by omega
  have h2k : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hhalf_ge3 : 3 ≤ (P.p + 1) / 2 := by omega
  have h2half : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have hhalf_odd : Odd ((P.p + 1) / 2) := Nat.odd_iff.mpr (by have := P.hp4; omega)
  obtain ⟨r, hr_prime, hr_dvd_half⟩ := Nat.exists_prime_and_dvd (by omega : (P.p + 1) / 2 ≠ 1)
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hhalf_odd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hr_dvd_half))
    · exact hod
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hr_dvd_p1 : r ∣ P.p + 1 := dvd_trans hr_dvd_half ⟨2, by rw [mul_comm, h2half]⟩
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  by_cases hr_mem : r ∈ P.index.primeFactors
  · refine ⟨r, hr_mem, ?_⟩
    have hr_le : r ≤ (P.p + 1) / 2 := Nat.le_of_dvd (by omega) hr_dvd_half
    have hlt1 : (P.p + 1) / 2 < P.p + 1 := by omega
    have hle2 : P.p + 1 ≤ k * (P.p + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · obtain ⟨_, _, _, sA, sB, x, y, _, _, _, _, _, _, _, _, _, _, _, _, hA_eq, hB_eq, _, _, _, _, _, _⟩ :=
      alpha_ge_five_s_half_factorization n P hα5
    have hr_dvd_pk1 : r ∣ P.p ^ k + 1 := dvd_trans hr_dvd_p1 (alt_geom_dvd_and_eval hk_odd).1
    have hr_dvd_2sBy2 : r ∣ 2 * sB * y ^ 2 := hB_eq ▸ hr_dvd_pk1
    have hcop_r2 : Nat.Coprime r 2 := hr_prime.coprime_iff_not_dvd.mpr fun h2 ↦ by
      have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    have hr_dvd_sBy2 : r ∣ sB * y ^ 2 := hcop_r2.dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr_dvd_2sBy2)
    have hr_ndvd_d : ¬ r ∣ P.index := fun hd ↦ hr_mem (Nat.mem_primeFactors.mpr ⟨hr_prime, hd, hd_pos.ne'⟩)
    have hr_ndvd_s : ¬ r ∣ P.s := fun hs ↦ hr_ndvd_d (dvd_trans hs ⟨P.u ^ 2, rfl⟩)
    have hr_ndvd_u : ¬ r ∣ P.u := fun hu ↦ hr_ndvd_d (dvd_trans (dvd_pow hu (by decide)) ⟨P.s, mul_comm _ _⟩)
    have hσ_fac : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
      have h1 : 1 + (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (2 * k) := by
        have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α; rwa [← h2k] at h
      have h2 : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
        have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
        rwa [show k - 1 + 1 = k by omega] at h
      have hsum : 1 + (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) + P.p ^ k = P.p ^ (2 * k) + P.p ^ k := by
        calc 1 + (P.p - 1) * (σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1)) + P.p ^ k
            = (1 + (P.p - 1) * σ 1 (P.p ^ (k - 1))) * (P.p ^ k + 1) := by ring
          _ = P.p ^ k * (P.p ^ k + 1) := by rw [h2]
          _ = P.p ^ (2 * k) + P.p ^ k := by rw [two_mul, pow_add]; ring
      exact Nat.mul_left_cancel (by omega : 0 < P.p - 1)
        (Nat.add_left_cancel (h1.trans (Nat.add_right_cancel hsum).symm))
    have hr_dvd_m : r ∣ P.m := by
      have hr_dvd_σ : r ∣ 2 * P.s * P.v ^ 2 := by
        rw [← P.hsigma_p, hσ_fac]; exact dvd_mul_of_dvd_right hr_dvd_pk1 _
      have hr_dvd_sv2 : r ∣ P.s * P.v ^ 2 := hcop_r2.dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr_dvd_σ)
      have hr_dvd_v : r ∣ P.v := hr_prime.dvd_of_dvd_pow ((hr_prime.dvd_mul.mp hr_dvd_sv2).resolve_left hr_ndvd_s)
      exact dvd_trans hr_dvd_v ⟨P.s * P.u, by dsimp only [OddPerfectParams.m]; ring⟩
    set e := P.m.factorization r
    have he1 : 1 ≤ e := (hr_prime.dvd_iff_one_le_factorization hm_pos.ne').mp hr_dvd_m
    have he_eq_v : e = P.v.factorization r := by
      dsimp only [e, OddPerfectParams.m]
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd hr_ndvd_s, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_u,
        zero_add, zero_add]
    have hr_ndvd_A : ¬ r ∣ σ 1 (P.p ^ (k - 1)) := fun hrA ↦ by
      have h1 : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
        have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
        rwa [show k - 1 + 1 = k by omega] at h
      have h2 : r ∣ 2 := by
        have hsum : (P.p - 1) * σ 1 (P.p ^ (k - 1)) + 2 = P.p ^ k + 1 := by omega
        rw [← hsum] at hr_dvd_pk1
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hrA (P.p - 1))).mp hr_dvd_pk1
      have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    have hA_pos : 0 < σ 1 (P.p ^ (k - 1)) := by
      rw [sigma_one_prime_pow P.hp_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have h2e_eq : 2 * e = ((P.p + 1) / 2).factorization r + k.factorization r := by
      have hL : (σ 1 (P.p ^ P.α)).factorization r = 2 * e := by
        rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide) P.hs_pos.ne') (pow_ne_zero 2 P.hv_pos.ne'),
          add_apply, Nat.factorization_mul (by decide) P.hs_pos.ne', add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega),
          Nat.factorization_eq_zero_of_not_dvd hr_ndvd_s, zero_add, zero_add, he_eq_v]
      have hR : (σ 1 (P.p ^ P.α)).factorization r = (P.p ^ k + 1).factorization r := by
        rw [hσ_fac, Nat.factorization_mul hA_pos.ne' (Nat.succ_ne_zero _), add_apply,
          Nat.factorization_eq_zero_of_not_dvd hr_ndvd_A, zero_add]
      have hp1_f : (P.p + 1).factorization r = ((P.p + 1) / 2).factorization r := by
        conv_lhs => rw [← h2half]
        rw [Nat.factorization_mul (by decide) (by omega), add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h2 ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega),
          zero_add]
      rw [← hL, hR, lte_alt_pow_odd_prime hr_prime hr_odd hk_odd hr_dvd_p1, hp1_f]
    have hr2e_le : r ^ (2 * e) ≤ ((P.p + 1) / 2) * k := by
      refine Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) ?_
      rw [h2e_eq, pow_add]
      exact mul_dvd_mul (Nat.ordProj_dvd _ r) (Nat.ordProj_dvd _ r)
    have hσr_lt : σ 1 (r ^ (2 * e)) < k * (P.p + 1) := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (2 * e)
      have h2σ : 2 * σ 1 (r ^ (2 * e)) < 3 * r ^ (2 * e) := by
        refine Nat.lt_of_mul_lt_mul_left (a := r - 1) ?_
        calc (r - 1) * (2 * σ 1 (r ^ (2 * e))) = 2 * ((r - 1) * σ 1 (r ^ (2 * e))) := by ring
          _ < 2 * r ^ (2 * e + 1) := by omega
          _ = (2 * r) * r ^ (2 * e) := by rw [pow_succ']; ring
          _ ≤ (3 * (r - 1)) * r ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
          _ = (r - 1) * (3 * r ^ (2 * e)) := by ring
      have h4σ : 4 * σ 1 (r ^ (2 * e)) < 4 * (k * (P.p + 1)) := by
        calc 4 * σ 1 (r ^ (2 * e)) = 2 * (2 * σ 1 (r ^ (2 * e))) := by ring
          _ < 2 * (3 * r ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left h2σ (by decide)
          _ ≤ 2 * (3 * (((P.p + 1) / 2) * k)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 hr2e_le)
          _ = 3 * (k * (2 * ((P.p + 1) / 2))) := by ring
          _ = 3 * (k * (P.p + 1)) := by rw [h2half]
          _ < 4 * (k * (P.p + 1)) := by nlinarith
      omega
    have hσr_pos : 0 < σ 1 (r ^ (2 * e)) := by
      rw [sigma_one_prime_pow hr_prime]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hr_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hσr_dvd : σ 1 (r ^ (2 * e)) ∣ P.p ^ P.α * P.index := by
      have hm2 : r ^ (2 * e) * (ordCompl[r] P.m) ^ 2 = P.m ^ 2 := by
        rw [← mul_comm e 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
      rw [← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
        simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
        ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hr_prime hm_pos.ne').pow _ _)]
      exact dvd_mul_right _ _
    have hnot_ppow : ∀ c : ℕ, σ 1 (r ^ (2 * e)) ≠ P.p ^ c := fun c hc ↦ by
      rcases Nat.even_or_odd c with ⟨t, rfl⟩ | hc_odd
      · conv_rhs at hc => rw [← two_mul, mul_comm 2 t, pow_mul]
        rcases (by have := Nat.odd_iff.mp hr_odd; omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
        · exact no_sq_sigma_three_even_pow_eq_one_mod_four P.hp_prime P.hp4 he1 hc
        · exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_prime hr5 ⟨e, rfl⟩ (by omega)
            (by simpa only [show 2 * e + 1 - 1 = 2 * e by omega] using hc)
      · let : Fact r.Prime := ⟨hr_prime⟩
        have hL1 : ((σ 1 (r ^ (2 * e)) : ℕ) : ZMod r) = 1 := by
          rw [sigma_one_prime_pow hr_prime, Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_one,
            Nat.cast_sum]
          have h0 : ∑ i ∈ Finset.range (2 * e), ((r ^ (i + 1) : ℕ) : ZMod r) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [pow_succ, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          rw [h0, zero_add]
        have hp_neg1 : (P.p : ZMod r) = -1 := eq_neg_of_add_eq_zero_left (by
          simpa only [Nat.cast_add, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (P.p + 1) r).mpr hr_dvd_p1)
        have hR1 : ((P.p ^ c : ℕ) : ZMod r) = -1 := by
          rw [Nat.cast_pow, hp_neg1, Odd.neg_pow hc_odd, one_pow]
        rw [hc] at hL1
        have h2z : ((2 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_ofNat]; linear_combination hR1 - hL1
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h2z)
        omega
    have hex_q : ∃ q ∈ (σ 1 (r ^ (2 * e))).primeFactors, q ≠ P.p := by
      by_contra hall
      push Not at hall
      have hsub : (σ 1 (r ^ (2 * e))).factorization.support ⊆ {P.p} := fun q hq ↦ by
        rw [Nat.support_factorization] at hq
        exact Finset.mem_singleton.mpr (hall q hq)
      have heq_ppow : σ 1 (r ^ (2 * e)) = P.p ^ (σ 1 (r ^ (2 * e))).factorization P.p := by
        rw [← Finset.prod_singleton (f := fun q ↦ q ^ (σ 1 (r ^ (2 * e))).factorization q) P.p,
          ← Finset.prod_subset hsub (fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, pow_zero])]
        exact (Nat.prod_factorization_pow_eq_self hσr_pos.ne').symm
      exact hnot_ppow _ heq_ppow
    obtain ⟨q, hq_mem, hq_ne_p⟩ := hex_q
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_σ := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_dvd_d : q ∣ P.index :=
      (hq_prime.dvd_mul.mp (dvd_trans hq_dvd_σ hσr_dvd)).resolve_left fun hqp ↦
        hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp (hq_prime.dvd_of_dvd_pow hqp))
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d, hd_pos.ne'⟩,
      lt_of_le_of_lt (Nat.le_of_dvd hσr_pos hq_dvd_σ) hσr_lt⟩

/-- **Pillar U2a (Dual-Modulus Power Cap, 100% `ℕ`)**:
if `q ∣ p ^ k + 1 ∨ q ∣ p ^ k - 1` (`p ≥ 3` odd, `q` odd prime) and `p ^ c ∣ σ 1 (q ^ (2 * e))`,
then `q ^ (2 * e) * p ^ min c k < 2 * (p ^ k + 1) ^ (2 * e)`. -/
theorem dual_modulus_pow_cap_u2a {p q k e c : ℕ}
    (hp3 : 3 ≤ p) (hp_odd : Odd p) (hq : q.Prime) (hq_odd : Odd q)
    (hk : 1 ≤ k) (he : 1 ≤ e) (hc : 1 ≤ c)
    (hd_q : q ∣ p ^ k + 1 ∨ q ∣ p ^ k - 1)
    (hd_p : p ^ c ∣ σ 1 (q ^ (2 * e))) :
    q ^ (2 * e) * p ^ min c k < 2 * (p ^ k + 1) ^ (2 * e) := by
  let _ := he; let _ := hc
  set d := min c k
  have hd_le_c : d ≤ c := min_le_left c k
  have hd_le_k : d ≤ k := min_le_right c k
  have hpd_dvd_σ : p ^ d ∣ σ 1 (q ^ (2 * e)) := dvd_trans (pow_dvd_pow p hd_le_c) hd_p
  have hpk_ge3 : 3 ≤ p ^ k := le_trans hp3 (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hk)
  have hpk_odd : Odd (p ^ k) := Odd.pow hp_odd
  have hcop_2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
  have hsum_id : ∀ M : ℕ,
      ((M ^ (2 * e) * σ 1 (q ^ (2 * e)) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (2 * e + 1), ((M * q : ℕ) : ℤ) ^ j * (M : ℤ) ^ (2 * e - j) := fun M ↦ by
    rw [sigma_one_prime_pow hq, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    push_cast
    rw [mul_pow, show (M : ℤ) ^ j * (q : ℤ) ^ j * (M : ℤ) ^ (2 * e - j) =
      ((M : ℤ) ^ j * (M : ℤ) ^ (2 * e - j)) * (q : ℤ) ^ j by ring, ← pow_add, Nat.add_sub_of_le hj_le]
  rcases hd_q with ⟨M, hM⟩ | ⟨M, hM⟩
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM; omega
    have h2M : 2 ∣ M := hcop_2q.dvd_of_dvd_mul_right
      (by rw [mul_comm M q, ← hM]; rcases hpk_odd with ⟨u, hu⟩; exact ⟨u + 1, by omega⟩)
    have hM2 : 2 ≤ M := Nat.le_of_dvd hM_pos h2M
    have hMq : M * q = p ^ k + 1 := by rw [mul_comm, ← hM]
    have hdiff_dvd : ((p ^ d : ℕ) : ℤ) ∣
        ∑ j ∈ Finset.range (2 * e + 1), (((M * q : ℕ) : ℤ) ^ j - (1 : ℤ) ^ j) * (M : ℤ) ^ (2 * e - j) :=
      Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (dvd_trans (show ((p ^ d : ℕ) : ℤ) ∣ ((M * q : ℕ) : ℤ) - 1 by
        rw [hMq]; push_cast; rw [add_sub_cancel_right]; exact_mod_cast pow_dvd_pow p hd_le_k)
        (sub_dvd_pow_sub_pow _ _ j)) _
    have hpd_sum : p ^ d ∣ ∑ j ∈ Finset.range (2 * e + 1), M ^ (2 * e - j) := by
      refine Int.natCast_dvd_natCast.mp ?_
      have hsub_eq :
          (∑ j ∈ Finset.range (2 * e + 1), (((M * q : ℕ) : ℤ) ^ j - (1 : ℤ) ^ j) * (M : ℤ) ^ (2 * e - j)) =
            ((M ^ (2 * e) * σ 1 (q ^ (2 * e)) : ℕ) : ℤ) -
              ((∑ j ∈ Finset.range (2 * e + 1), M ^ (2 * e - j) : ℕ) : ℤ) := by
        rw [hsum_id M, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, Nat.cast_pow]; ring
      rw [hsub_eq] at hdiff_dvd
      have hL : ((p ^ d : ℕ) : ℤ) ∣ ((M ^ (2 * e) * σ 1 (q ^ (2 * e)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpd_dvd_σ _)
      have hR := dvd_sub hL hdiff_dvd
      simpa only [sub_sub_cancel] using hR
    have hsum_ref : ∑ j ∈ Finset.range (2 * e + 1), M ^ (2 * e - j) = ∑ i ∈ Finset.range (2 * e + 1), M ^ i := by
      rw [← Finset.sum_range_reflect (fun i ↦ M ^ i) (2 * e + 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1
    rw [hsum_ref] at hpd_sum
    have hsum_pos : 0 < ∑ i ∈ Finset.range (2 * e + 1), M ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hM_pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hsum_lt : ∑ i ∈ Finset.range (2 * e + 1), M ^ i < 2 * M ^ (2 * e) := by
      have hgeom : (M - 1) * ∑ i ∈ Finset.range (2 * e + 1), M ^ i + 1 = M ^ (2 * e + 1) := by
        have hz : ((M : ℤ) - 1) * ∑ i ∈ Finset.range (2 * e + 1), (M : ℤ) ^ i = (M : ℤ) ^ (2 * e + 1) - 1 := by
          rw [mul_comm]; exact geom_sum_mul (M : ℤ) (2 * e + 1)
        have : (((M - 1) * ∑ i ∈ Finset.range (2 * e + 1), M ^ i + 1 : ℕ) : ℤ) = ((M ^ (2 * e + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sum, Nat.cast_one]
          simp only [Nat.cast_pow]; linarith
        exact Int.natCast_inj.mp this
      refine Nat.lt_of_mul_lt_mul_left (a := M - 1) ?_
      calc (M - 1) * ∑ i ∈ Finset.range (2 * e + 1), M ^ i < M ^ (2 * e + 1) := by omega
        _ = M * M ^ (2 * e) := pow_succ' M (2 * e)
        _ ≤ ((M - 1) * 2) * M ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
        _ = (M - 1) * (2 * M ^ (2 * e)) := by ring
    have hpd_lt : p ^ d < 2 * M ^ (2 * e) := lt_of_le_of_lt (Nat.le_of_dvd hsum_pos hpd_sum) hsum_lt
    calc q ^ (2 * e) * p ^ d < q ^ (2 * e) * (2 * M ^ (2 * e)) :=
          Nat.mul_lt_mul_of_pos_left hpd_lt (pow_pos hq.pos _)
      _ = 2 * (M * q) ^ (2 * e) := by rw [mul_pow]; ring
      _ = 2 * (p ^ k + 1) ^ (2 * e) := by rw [hMq]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hM; omega
    have hMq : M * q = p ^ k - 1 := by rw [mul_comm, ← hM]
    have hdiff_dvd : ((p ^ d : ℕ) : ℤ) ∣
        ∑ j ∈ Finset.range (2 * e + 1), (((M * q : ℕ) : ℤ) ^ j - (-1 : ℤ) ^ j) * (M : ℤ) ^ (2 * e - j) :=
      Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (dvd_trans (show ((p ^ d : ℕ) : ℤ) ∣ ((M * q : ℕ) : ℤ) - (-1) by
        rw [hMq, Nat.cast_sub (by omega)]; push_cast; rw [sub_neg_eq_add, sub_add_cancel]
        exact_mod_cast pow_dvd_pow p hd_le_k) (sub_dvd_pow_sub_pow _ _ j)) _
    set A := (M ^ (2 * e + 1) + 1) / (M + 1)
    have hA_mul : (M + 1) * A = M ^ (2 * e + 1) + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval ⟨e, rfl⟩).1
    have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hA_mul; omega
    have hA_eval : (A : ℤ) = ∑ j ∈ Finset.range (2 * e + 1), (-1 : ℤ) ^ j * (M : ℤ) ^ (2 * e - j) := by
      rw [(alt_geom_dvd_and_eval ⟨e, rfl⟩).2, ← Finset.sum_range_reflect (fun i ↦ (-1 : ℤ) ^ i * (M : ℤ) ^ i) (2 * e + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hneg : (-1 : ℤ) ^ (2 * e - j) = (-1 : ℤ) ^ j := by
        have h1 : (-1 : ℤ) ^ (2 * e - j) * (-1 : ℤ) ^ j = 1 := by
          rw [← pow_add, Nat.sub_add_cancel hj_le, pow_mul, neg_one_sq, one_pow]
        have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        linear_combination (-1 : ℤ) ^ j * h1 - (-1 : ℤ) ^ (2 * e - j) * h2
      rw [show 2 * e + 1 - 1 - j = 2 * e - j by omega, hneg]
    have hpd_A : p ^ d ∣ A := by
      refine Int.natCast_dvd_natCast.mp ?_
      have hsub_eq :
          (∑ j ∈ Finset.range (2 * e + 1), (((M * q : ℕ) : ℤ) ^ j - (-1 : ℤ) ^ j) * (M : ℤ) ^ (2 * e - j)) =
            ((M ^ (2 * e) * σ 1 (q ^ (2 * e)) : ℕ) : ℤ) - (A : ℤ) := by
        rw [hsum_id M, hA_eval, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub_eq] at hdiff_dvd
      have hL : ((p ^ d : ℕ) : ℤ) ∣ ((M ^ (2 * e) * σ 1 (q ^ (2 * e)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpd_dvd_σ _)
      simpa only [sub_sub_cancel] using dvd_sub hL hdiff_dvd
    have hA_le : A ≤ M ^ (2 * e) := by
      have hmul : (M + 1) * A ≤ (M + 1) * M ^ (2 * e) := by
        rw [hA_mul, add_mul, one_mul, ← pow_succ']
        exact Nat.add_le_add_left (pow_pos hM_pos _) _
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos M)
    have hpd_lt : p ^ d < 2 * M ^ (2 * e) := by
      have := Nat.le_of_dvd hA_pos hpd_A
      have : 0 < M ^ (2 * e) := pow_pos hM_pos _
      omega
    calc q ^ (2 * e) * p ^ d < q ^ (2 * e) * (2 * M ^ (2 * e)) :=
          Nat.mul_lt_mul_of_pos_left hpd_lt (pow_pos hq.pos _)
      _ = 2 * (M * q) ^ (2 * e) := by rw [mul_pow]; ring
      _ = 2 * (p ^ k - 1) ^ (2 * e) := by rw [hMq]
      _ ≤ 2 * (p ^ k + 1) ^ (2 * e) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)

private lemma phi3_cofactor_dvd_of_mod_one_lc53 {p q t N : ℕ}
    (hN_eq : q * t = N) (hN_mod : (p : ℤ) ∣ (N : ℤ) - 1)
    (hd_p : p ∣ q ^ 2 + q + 1) : p ∣ t ^ 2 + t + 1 := by
  refine Int.natCast_dvd_natCast.mp ?_
  have hid : ((t ^ 2 * (q ^ 2 + q + 1) : ℕ) : ℤ) =
      ((N : ℤ) - 1) * ((N : ℤ) + (t : ℤ) + 1) + ((t ^ 2 + t + 1 : ℕ) : ℤ) := by
    have hN' : (q : ℤ) * (t : ℤ) = (N : ℤ) := by exact_mod_cast hN_eq
    push_cast; rw [← hN']; ring
  have hL : (p : ℤ) ∣ ((t ^ 2 * (q ^ 2 + q + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd_p _)
  have h1 : (p : ℤ) ∣ ((N : ℤ) - 1) * ((N : ℤ) + (t : ℤ) + 1) := dvd_mul_of_dvd_left hN_mod _
  rw [hid] at hL
  exact (dvd_add_right h1).mp hL

private lemma half_sigma_mod_one_and_bound_lc53 {p k : ℕ} (hp : p.Prime) (hk_odd : Odd k) (hk3 : 3 ≤ k) :
    (0 < σ 1 (p ^ (k - 1)) ∧ σ 1 (p ^ (k - 1)) < 2 * p ^ (k - 1) ∧
      (p : ℤ) ∣ ((σ 1 (p ^ (k - 1)) : ℕ) : ℤ) - 1) ∧
    (0 < (p ^ k + 1) / (p + 1) ∧ (p ^ k + 1) / (p + 1) < 2 * p ^ (k - 1) ∧
      (p : ℤ) ∣ (((p ^ k + 1) / (p + 1) : ℕ) : ℤ) - 1) := by
  have hp2 := hp.two_le
  have hA_pos : 0 < σ 1 (p ^ (k - 1)) := by
    rw [sigma_one_prime_pow hp]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hA_eq : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have h := one_add_pred_mul_sigma_one_prime_pow hp (k - 1); rwa [show k - 1 + 1 = k by omega] at h
  have hA_lt : σ 1 (p ^ (k - 1)) < 2 * p ^ (k - 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := p - 1) ?_
    calc (p - 1) * σ 1 (p ^ (k - 1)) < p ^ k := by omega
      _ = p * p ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      _ ≤ ((p - 1) * 2) * p ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (p - 1) * (2 * p ^ (k - 1)) := by ring
  have hA_mod : (p : ℤ) ∣ ((σ 1 (p ^ (k - 1)) : ℕ) : ℤ) - 1 := by
    refine ⟨(σ 1 (p ^ (k - 1)) : ℤ) - (p : ℤ) ^ (k - 1), ?_⟩
    have hZ : (1 : ℤ) + ((p : ℤ) - 1) * (σ 1 (p ^ (k - 1)) : ℤ) = (p : ℤ) ^ k := by
      have : ((1 + (p - 1) * σ 1 (p ^ (k - 1)) : ℕ) : ℤ) = ((p ^ k : ℕ) : ℤ) := congrArg Nat.cast hA_eq
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow] at this
      exact this
    have hpk : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpk] at hZ; linarith
  set B := (p ^ k + 1) / (p + 1)
  have hB_mul : (p + 1) * B = p ^ k + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval hk_odd).1
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hB_mul; omega
  have hB_lt : B < 2 * p ^ (k - 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := p + 1) ?_
    have hpk1 : 1 < p ^ (k - 1) := one_lt_pow₀ (by omega) (by omega)
    have hpk_nat : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc (p + 1) * B = p ^ k + 1 := hB_mul
      _ < p ^ k + p ^ (k - 1) := by omega
      _ = (p + 1) * p ^ (k - 1) := by rw [hpk_nat]; ring
      _ < (p + 1) * (2 * p ^ (k - 1)) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos p)
  have hB_mod : (p : ℤ) ∣ (B : ℤ) - 1 := by
    refine ⟨(p : ℤ) ^ (k - 1) - (B : ℤ), ?_⟩
    have hZ : ((p : ℤ) + 1) * (B : ℤ) = (p : ℤ) ^ k + 1 := by exact_mod_cast hB_mul
    have hpk : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpk] at hZ; linarith
  exact ⟨⟨hA_pos, hA_lt, hA_mod⟩, ⟨hB_pos, hB_lt, hB_mod⟩⟩

/-- **Pillar U2b (Mod-`p` `Φ₃` Cap, 100% `ℕ`)**:
if `q ∣ σ 1 (p ^ (k - 1)) ∨ q ∣ (p ^ k + 1) / (p + 1)` and `p ∣ q ^ 2 + q + 1`, then
`q ^ 2 < 8 * p ^ (2 * k - 3)`. -/
theorem mod_p_phi3_cap_u2b {p q k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hq_pos : 0 < q)
    (hd_q : q ∣ σ 1 (p ^ (k - 1)) ∨ q ∣ (p ^ k + 1) / (p + 1))
    (hd_p : p ∣ q ^ 2 + q + 1) :
    q ^ 2 < 8 * p ^ (2 * k - 3) := by
  have hhalf := half_sigma_mod_one_and_bound_lc53 hp hk_odd hk3
  have hcore : ∀ N : ℕ, 0 < N → N < 2 * p ^ (k - 1) → (p : ℤ) ∣ (N : ℤ) - 1 → q ∣ N →
      q ^ 2 < 8 * p ^ (2 * k - 3) := fun N hN_pos hN_lt hN_mod ⟨t, ht⟩ ↦ by
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have hp_t : p ∣ t ^ 2 + t + 1 := phi3_cofactor_dvd_of_mod_one_lc53 ht.symm hN_mod hd_p
    have ht2 : 2 ≤ t := by
      by_contra hlt; have ht1 : t = 1 := by omega
      rw [ht1] at hp_t; have := Nat.le_of_dvd (by decide : 0 < 3) hp_t; omega
    have hp_lt_2t2 : p < 2 * t ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hp_t) (by nlinarith)
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    calc p * q ^ 2 < (2 * t ^ 2) * q ^ 2 := Nat.mul_lt_mul_of_pos_right hp_lt_2t2 (pow_pos hq_pos 2)
      _ = 2 * (q * t) ^ 2 := by ring
      _ = 2 * N ^ 2 := by rw [← ht]
      _ < 2 * (2 * p ^ (k - 1)) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hN_lt (by decide)) (by decide)
      _ = 8 * p ^ (2 * (k - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2]; ring
      _ = p * (8 * p ^ (2 * k - 3)) := by
          rw [show 2 * (k - 1) = (2 * k - 3) + 1 by omega, pow_succ']; ring
  rcases hd_q with hA | hB
  · exact hcore _ hhalf.1.1 hhalf.1.2.1 hhalf.1.2.2 hA
  · exact hcore _ hhalf.2.1 hhalf.2.2.1 hhalf.2.2.2 hB

/-- **Pillar U2c (Quadratic-Factor `Φ₃` Cap, 100% `ℕ`)**:
if `q * x ^ 2 = σ 1 (p ^ (k - 1)) ∨ q * x ^ 2 = (p ^ k + 1) / (p + 1)` and `p ∣ q ^ 2 + q + 1`,
then `q < 4 * p ^ (k - 2)`. -/
theorem quad_factor_cap_u2c {p q x k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (hq_pos : 0 < q)
    (hN : q * x ^ 2 = σ 1 (p ^ (k - 1)) ∨ q * x ^ 2 = (p ^ k + 1) / (p + 1))
    (hd_p : p ∣ q ^ 2 + q + 1) :
    q < 4 * p ^ (k - 2) := by
  have hhalf := half_sigma_mod_one_and_bound_lc53 hp hk_odd hk3
  have hcore : ∀ N : ℕ, 0 < N → N < 2 * p ^ (k - 1) → (p : ℤ) ∣ (N : ℤ) - 1 → q * x ^ 2 = N →
      q < 4 * p ^ (k - 2) := fun N hN_pos hN_lt hN_mod hqx ↦ by
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by decide), mul_zero] at hqx; omega
    have hp_t : p ∣ (x ^ 2) ^ 2 + x ^ 2 + 1 :=
      phi3_cofactor_dvd_of_mod_one_lc53 hqx hN_mod hd_p
    have hx2 : 2 ≤ x := by
      by_contra hlt; have hx1 : x = 1 := by omega
      rw [hx1] at hp_t; have := Nat.le_of_dvd (by decide : 0 < 3) hp_t; omega
    have hfac : (x ^ 2) ^ 2 + x ^ 2 + 1 = (x ^ 2 - x + 1) * (x ^ 2 + x + 1) := by
      zify [show x ≤ x ^ 2 by nlinarith]; ring
    rw [hfac] at hp_t
    have hp_lt_2x2 : p < 2 * x ^ 2 := by
      have hx_le : x ≤ x ^ 2 := by nlinarith
      rcases hp.dvd_mul.mp hp_t with h1 | h2
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by positivity) h2) (by nlinarith)
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    calc p * q < (2 * x ^ 2) * q := Nat.mul_lt_mul_of_pos_right hp_lt_2x2 hq_pos
      _ = 2 * N := by rw [← hqx]; ring
      _ < 2 * (2 * p ^ (k - 1)) := Nat.mul_lt_mul_of_pos_left hN_lt (by decide)
      _ = p * (4 * p ^ (k - 2)) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; ring
  rcases hN with hA | hB
  · exact hcore _ hhalf.1.1 hhalf.1.2.1 hhalf.1.2.2 hA
  · exact hcore _ hhalf.2.1 hhalf.2.2.1 hhalf.2.2.2 hB

/-- **Pillar U2d (Half-Add-One `e = 2` Cap, 100% `ℕ`)**:
if `q ∣ (p + 1) / 2` and `p ∣ σ 1 (q ^ 4)` (`p` prime `≡ 1 [MOD 4]`, `q` odd prime), then
`q ^ 3 < 4 * p ^ 2`. -/
theorem half_add_one_e2_cap_u2d {p q : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hq : q.Prime) (_hq_odd : Odd q) (hd_q : q ∣ (p + 1) / 2) (hd_p : p ∣ σ 1 (q ^ 4)) :
    q ^ 3 < 4 * p ^ 2 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have h2half : 2 * ((p + 1) / 2) = p + 1 := by omega
  rcases hd_q with ⟨t, ht⟩
  have h2tq : 2 * t * q = p + 1 := by
    calc 2 * t * q = 2 * (q * t) := by ring
      _ = 2 * ((p + 1) / 2) := by rw [← ht]
      _ = p + 1 := h2half
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [mul_zero, zero_mul] at h2tq; omega
    · exact hpos
  have hσ4 : σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  rw [hσ4] at hd_p
  set S : ℕ := 16 * t ^ 4 + 8 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1
  have hp_dvd_S : p ∣ S := by
    refine Int.natCast_dvd_natCast.mp ?_
    have h2tqZ : (2 * t * q : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h2tq
    have hid : ((16 * t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) - (S : ℤ) =
        ((2 * t * q : ℤ) - 1) * (((2 * t * q : ℤ) ^ 3 + (2 * t * q : ℤ) ^ 2 + (2 * t * q : ℤ) + 1) +
          2 * t * ((2 * t * q : ℤ) ^ 2 + (2 * t * q : ℤ) + 1) +
          4 * t ^ 2 * ((2 * t * q : ℤ) + 1) + 8 * t ^ 3) := by
      dsimp only [S]; push_cast; ring
    have hL : (p : ℤ) ∣ ((16 * t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd_p _)
    have hR : (p : ℤ) ∣ ((16 * t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) - (S : ℤ) := by
      rw [hid, h2tqZ, add_sub_cancel_right]; exact dvd_mul_right _ _
    simpa only [sub_sub_cancel] using dvd_sub hL hR
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    have h31 : p ∣ 31 := by
      have hS31 : S = 31 := by dsimp only [S]; rw [ht1]; norm_num
      rwa [hS31] at hp_dvd_S
    have hp31 : p = 31 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31
    omega
  rcases hp_dvd_S with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [mul_zero] at hm; dsimp only [S] at hm; omega
    · exact hpos
  have h2t_dvd_m1 : 2 * t ∣ m + 1 := by
    have hSm : S + m = (2 * t) * (q * m) := by
      calc S + m = (p + 1) * m := by rw [hm]; ring
        _ = (2 * t * q) * m := by rw [h2tq]
        _ = (2 * t) * (q * m) := by ring
    have hS1_eq : S = (2 * t) * (8 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1) + 1 := by dsimp only [S]; ring
    have hS1 : S - 1 = (2 * t) * (8 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1) := by omega
    have hsub : (S + m) - (S - 1) = m + 1 := by dsimp only [S]; omega
    rw [← hsub]
    exact Nat.dvd_sub ⟨q * m, hSm⟩ ⟨8 * t ^ 3 + 4 * t ^ 2 + 2 * t + 1, hS1⟩
  have hm_ge : 2 * t - 1 ≤ m := by
    have := Nat.le_of_dvd (Nat.succ_pos m) h2t_dvd_m1; omega
  have hp_lt_16t3 : p < 16 * t ^ 3 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 * t - 1) ?_
    have hS_lt : S < (2 * t - 1) * (16 * t ^ 3) := by
      dsimp only [S]
      zify [show 1 ≤ 2 * t by omega]
      obtain ⟨u, hu⟩ : ∃ u : ℤ, (t : ℤ) = u + 2 ∧ 0 ≤ u := ⟨(t : ℤ) - 2, by ring, by omega⟩
      rw [hu.1]; nlinarith [hu.2, sq_nonneg u, sq_nonneg (u ^ 2)]
    calc (2 * t - 1) * p ≤ m * p := Nat.mul_le_mul_right p hm_ge
      _ = S := by rw [mul_comm, ← hm]
      _ < (2 * t - 1) * (16 * t ^ 3) := hS_lt
  have h2p1_lt : 2 * (p + 1) ^ 3 < 4 * p ^ 3 := by
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, p = u + 5 := ⟨p - 5, by omega⟩
    nlinarith [sq_nonneg u]
  refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
  calc p * q ^ 3 < (16 * t ^ 3) * q ^ 3 := Nat.mul_lt_mul_of_pos_right hp_lt_16t3 (pow_pos hq.pos 3)
    _ = 2 * (2 * t * q) ^ 3 := by ring
    _ = 2 * (p + 1) ^ 3 := by rw [h2tq]
    _ < 4 * p ^ 3 := h2p1_lt
    _ = p * (4 * p ^ 2) := by ring

/-- **Pillar U2e (`α = 5` Quartic `e = 2` Cap, 100% `ℕ`)**:
if `q * c * z ^ 2 = p ^ 2 ± p + 1` (`c ∈ {1, 3}`) and `p ∣ σ 1 (q ^ 4)`, then
`q ^ 4 < 256 * p ^ 7`. -/
theorem alpha5_quartic_e2_cap_u2e {p q c z : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime) (_hc : c ∈ ({1, 3} : Finset ℕ))
    (hN : q * c * z ^ 2 = p ^ 2 + p + 1 ∨ q * c * z ^ 2 = p ^ 2 - p + 1)
    (hd_p : p ∣ σ 1 (q ^ 4)) :
    q ^ 4 < 256 * p ^ 7 := by
  have hσ4 : σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq 4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  rw [hσ4] at hd_p
  set t := c * z ^ 2
  have hcore : ∀ N : ℕ, 0 < N → N < 2 * p ^ 2 → (p : ℤ) ∣ (N : ℤ) - 1 → q * t = N →
      q ^ 4 < 256 * p ^ 7 := fun N hN_pos hN_lt hN_mod hqt ↦ by
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · rw [h0, mul_zero] at hqt; omega
      · exact hpos
    have hp_t : p ∣ t ^ 4 + t ^ 3 + t ^ 2 + t + 1 := by
      refine Int.natCast_dvd_natCast.mp ?_
      have hqtZ : (q : ℤ) * (t : ℤ) = (N : ℤ) := by exact_mod_cast hqt
      have hid : ((t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) -
          ((t ^ 4 + t ^ 3 + t ^ 2 + t + 1 : ℕ) : ℤ) =
          ((N : ℤ) - 1) * (((N : ℤ) ^ 3 + (N : ℤ) ^ 2 + (N : ℤ) + 1) +
            t * ((N : ℤ) ^ 2 + (N : ℤ) + 1) + t ^ 2 * ((N : ℤ) + 1) + t ^ 3) := by
        push_cast; rw [← hqtZ]; ring
      have hL : (p : ℤ) ∣ ((t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd_p _)
      have hR : (p : ℤ) ∣ ((t ^ 4 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℤ) -
          ((t ^ 4 + t ^ 3 + t ^ 2 + t + 1 : ℕ) : ℤ) := by
        rw [hid]; exact dvd_mul_of_dvd_left hN_mod _
      simpa only [sub_sub_cancel] using dvd_sub hL hR
    have hp_le : p ≤ 5 * t ^ 4 := by
      have h1 := Nat.le_of_dvd (by positivity) hp_t
      have h2 : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 ≤ 5 * t ^ 4 := by
        have ht1 : t ≤ t ^ 4 := by
          calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ 4 := Nat.pow_le_pow_right ht_pos (by decide)
        have ht2 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right ht_pos (by decide)
        have ht3 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right ht_pos (by decide)
        have ht0 : 1 ≤ t ^ 4 := Nat.one_le_pow 4 t ht_pos
        omega
      exact le_trans h1 h2
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    calc p * q ^ 4 ≤ (5 * t ^ 4) * q ^ 4 := Nat.mul_le_mul_right _ hp_le
      _ = 5 * (q * t) ^ 4 := by ring
      _ = 5 * N ^ 4 := by rw [hqt]
      _ < 5 * (2 * p ^ 2) ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hN_lt (by decide)) (by decide)
      _ = 80 * p ^ 8 := by ring
      _ < p * (256 * p ^ 7) := by
          have : 0 < p ^ 8 := pow_pos hp.pos 8
          rw [show p * (256 * p ^ 7) = 256 * p ^ 8 by ring]; omega
  rcases hN with hplus | hminus
  · exact hcore (p ^ 2 + p + 1) (by positivity) (by nlinarith)
      ⟨(p : ℤ) + 1, by push_cast; ring⟩ (by rw [← mul_assoc]; exact hplus)
  · have hle : p ≤ p ^ 2 := by nlinarith
    exact hcore (p ^ 2 - p + 1) (by omega) (by omega)
      ⟨(p : ℤ) - 1, by rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]; ring⟩
      (by rw [← mul_assoc]; exact hminus)

/-! ### Block 2 — Total Closure of `9 ≤ P.α ∧ P.p ^ P.α < P.m ∧ ω(P.index) = 3` under `EffectiveABC` Alone -/

private theorem triple_perm_123_lc53 {a b c : ℕ} :
    ({a, b, c} : Finset ℕ) = {b, a, c} ∧ ({a, b, c} : Finset ℕ) = {c, a, b} ∧
    ({a, b, c} : Finset ℕ) = {b, c, a} ∧ ({a, b, c} : Finset ℕ) = {c, b, a} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem odd_of_dvd_odd_lc53 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hab))
  · exact hod

private theorem omega_three_sorted_primes_lc53 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hω3 : omega P.index = 3) :
    ∃ q₁ q₂ q₃ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
      3 ≤ q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} := by
  unfold omega at hω3
  obtain ⟨a, b, c, hab, hac, hbc, hpf⟩ := Finset.card_eq_three.mp hω3
  have hsort : ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      ∃ u v w : ℕ, u < v ∧ v < w ∧ ({x, y, z} : Finset ℕ) = {u, v, w} := by
    intro x y z hxy hxz hyz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact ⟨x, y, z, h1, h3, rfl⟩
    · exact ⟨x, z, y, h2, h3, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨z, x, y, h2, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨y, x, z, h1, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · omega
    · exact ⟨y, z, x, h3, h2, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨z, y, x, h3, h1, by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  obtain ⟨q₁, q₂, q₃, h12, h23, heq⟩ := hsort a b c hab hac hbc
  have hpf' : P.index.primeFactors = {q₁, q₂, q₃} := hpf.trans heq
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact dvd_mul_of_dvd_right this _
  have hprop : ∀ q ∈ ({q₁, q₂, q₃} : Finset ℕ), q.Prime ∧ Odd q ∧ 3 ≤ q := fun q hq ↦ by
    rw [← hpf'] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqo := odd_of_dvd_odd_lc53 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_dvd_n)
    exact ⟨hqp, hqo, by have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega⟩
  have h1 := hprop q₁ (by simp only [Finset.mem_insert, true_or])
  have h2 := hprop q₂ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h3 := hprop q₃ (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  exact ⟨q₁, q₂, q₃, h1.1, h2.1, h3.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h12, h23, hpf'⟩

private theorem sigma_prime_pow_supp_three_lc53 {n qa qb qc : ℕ} (P : OddPerfectParams n)
    (hqa : qa.Prime) (hqb : qb.Prime) (hqc : qc.Prime)
    (hab : qa ≠ qb) (hac : qa ≠ qc) (hbc : qb ≠ qc)
    (hd_pf : P.index.primeFactors = {qa, qb, qc}) :
    let e := P.m.factorization qa
    let S := σ 1 (qa ^ (2 * e))
    1 ≤ e ∧ P.p ≠ qa ∧ P.p ≠ qb ∧ P.p ≠ qc ∧ S ∣ P.p ^ P.α * P.index ∧
    P.index.factorization qa ≤ 2 * e ∧
    (qa ∣ P.s → e = 1 → P.index.factorization qa = 1) ∧
    S = P.p ^ S.factorization P.p * qb ^ S.factorization qb * qc ^ S.factorization qc ∧
    (∀ r ∈ S.primeFactors, r ∣ P.p * qb * qc) ∧
    (¬ P.p ∣ S → ∀ r ∈ S.primeFactors, r ∣ qb * qc) ∧
    (¬ qb ∣ S → ∀ r ∈ S.primeFactors, r ∣ P.p * qc) := by
  intro e S
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hd_m2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hmem_m : ∀ q ∈ ({qa, qb, qc} : Finset ℕ), q ∣ P.m ∧ P.p ≠ q := fun q hq ↦ by
    rw [← hd_pf] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
    exact ⟨hqm, fun h ↦ P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hqm))⟩
  have hqa_m := hmem_m qa (by simp only [Finset.mem_insert, true_or])
  have hqb_m := hmem_m qb (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hqc_m := hmem_m qc (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have he1 : 1 ≤ e := (hqa.dvd_iff_one_le_factorization hm_pos.ne').mp hqa_m.1
  have hS_pos : 0 < S := by
    dsimp only [S]; rw [sigma_one_prime_pow hqa]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hqa.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hS_dvd : S ∣ P.p ^ P.α * P.index := by
    have hm2 : qa ^ (2 * e) * (ordCompl[qa] P.m) ^ 2 = P.m ^ 2 := by
      rw [← mul_comm e 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
    rw [← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
      simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
      ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hqa hm_pos.ne').pow _ _)]
    exact dvd_mul_right S _
  have hcop_qaS : Nat.Coprime qa S := coprime_prime_sigma_one_prime_pow hqa (2 * e)
  have hS_sub : S.primeFactors ⊆ {P.p, qb, qc} := fun r hr ↦ by
    have hrp := Nat.prime_of_mem_primeFactors hr; have hrS := Nat.dvd_of_mem_primeFactors hr
    have hr_ne_a : r ≠ qa := fun h ↦ hqa.not_dvd_one (hcop_qaS.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hrS))
    rcases hrp.dvd_mul.mp (dvd_trans hrS hS_dvd) with hrp' | hrd
    · rw [(Nat.prime_dvd_prime_iff_eq hrp P.hp_prime).mp (hrp.dvd_of_dvd_pow hrp')]
      exact Finset.mem_insert_self P.p {qb, qc}
    · have hmem : r ∈ ({qa, qb, qc} : Finset ℕ) := hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hrp, hrd, hd_pos.ne'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hr_ne_a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hS_eq : S = P.p ^ S.factorization P.p * qb ^ S.factorization qb * qc ^ S.factorization qc := by
    have hprod : ∏ r ∈ ({P.p, qb, qc} : Finset ℕ), r ^ S.factorization r =
        P.p ^ S.factorization P.p * qb ^ S.factorization qb * qc ^ S.factorization qc := by
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨hqb_m.2, hqc_m.2⟩),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hbc),
        Finset.prod_singleton, mul_assoc]
    rw [← hprod, ← Finset.prod_subset (by rwa [Nat.support_factorization] : S.factorization.support ⊆ {P.p, qb, qc})
      (fun r _ hr ↦ by rw [Finsupp.notMem_support_iff.mp hr, pow_zero])]
    exact (Nat.prod_factorization_pow_eq_self hS_pos.ne').symm
  have hd_fac : P.index.factorization qa = P.s.factorization qa + 2 * P.u.factorization qa := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hm_fac : e = P.s.factorization qa + P.u.factorization qa + P.v.factorization qa := by
    dsimp only [e, OddPerfectParams.m]
    rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
  have hs_le1 : P.s.factorization qa ≤ 1 := by
    by_contra h
    exact hqa.not_isUnit (P.hs_squarefree qa (by
      rw [← sq]; exact (hqa.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)))
  refine ⟨he1, hqa_m.2, hqb_m.2, hqc_m.2, hS_dvd, by omega, fun hqas he1' ↦ ?_, hS_eq,
    fun r hr ↦ ?_, fun hnp r hr ↦ ?_, fun hnb r hr ↦ ?_⟩
  · have hs1 : P.s.factorization qa = 1 := by
      have := (hqa.dvd_iff_one_le_factorization P.hs_pos.ne').mp hqas; omega
    omega
  · have hmem := hS_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  · have hmem := hS_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnp
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  · have hmem := hS_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnb
    · exact dvd_mul_left _ _

private theorem sigma_triple_prod_dvd_lc53 {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂)) *
      σ 1 (q₃ ^ (2 * P.m.factorization q₃)) ∣ P.p ^ P.α * P.index := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set e₁ := P.m.factorization q₁; set e₂ := P.m.factorization q₂; set e₃ := P.m.factorization q₃
  set m₁ := ordCompl[q₁] P.m
  have hm1_eq : q₁ ^ e₁ * m₁ = P.m := Nat.ordProj_mul_ordCompl_eq_self P.m q₁
  have hm1_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm1_eq; omega
  have hm1_f2 : m₁.factorization q₂ = e₂ := by
    have h := congrArg (fun x ↦ x.factorization q₂) hm1_eq
    rw [Nat.factorization_mul (pow_ne_zero e₁ hq1.ne_zero) hm1_pos.ne', add_apply,
      hq1.factorization_pow, Finsupp.single_eq_of_ne h12.symm, zero_add] at h
    exact h
  have hm1_f3 : m₁.factorization q₃ = e₃ := by
    have h := congrArg (fun x ↦ x.factorization q₃) hm1_eq
    rw [Nat.factorization_mul (pow_ne_zero e₁ hq1.ne_zero) hm1_pos.ne', add_apply,
      hq1.factorization_pow, Finsupp.single_eq_of_ne h13.symm, zero_add] at h
    exact h
  set m₂ := ordCompl[q₂] m₁
  have hm2_eq : q₂ ^ e₂ * m₂ = m₁ := by rw [← hm1_f2]; exact Nat.ordProj_mul_ordCompl_eq_self m₁ q₂
  have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm2_eq; omega
  have hm2_f3 : m₂.factorization q₃ = e₃ := by
    have h := congrArg (fun x ↦ x.factorization q₃) hm2_eq
    rw [Nat.factorization_mul (pow_ne_zero e₂ hq2.ne_zero) hm2_pos.ne', add_apply,
      hq2.factorization_pow, Finsupp.single_eq_of_ne h23.symm, zero_add, hm1_f3] at h
    exact h
  set m₃ := ordCompl[q₃] m₂
  have hm3_eq : q₃ ^ e₃ * m₃ = m₂ := by rw [← hm2_f3]; exact Nat.ordProj_mul_ordCompl_eq_self m₂ q₃
  have h1 : σ 1 (P.m ^ 2) = σ 1 (q₁ ^ (2 * e₁)) * σ 1 (m₁ ^ 2) := by
    rw [← hm1_eq, mul_pow, ← pow_mul, mul_comm e₁ 2,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq1 hm_pos.ne').pow _ _)]
  have h2 : σ 1 (m₁ ^ 2) = σ 1 (q₂ ^ (2 * e₂)) * σ 1 (m₂ ^ 2) := by
    rw [← hm2_eq, mul_pow, ← pow_mul, mul_comm e₂ 2,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq2 hm1_pos.ne').pow _ _)]
  have h3 : σ 1 (m₂ ^ 2) = σ 1 (q₃ ^ (2 * e₃)) * σ 1 (m₃ ^ 2) := by
    rw [← hm3_eq, mul_pow, ← pow_mul, mul_comm e₃ 2,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq3 hm2_pos.ne').pow _ _)]
  rw [← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
    simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m, h1, h2, h3]
  exact ⟨σ 1 (m₃ ^ 2), by ring⟩

private theorem u1_q1_bounds_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃}) :
    let k := (P.α + 1) / 2
    (q₁ : ℝ) ^ 10 < K (1 / 240) ^ 6 * (P.p : ℝ) ^ (k + 10) ∧
    (k = 5 → (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ)) := by
  intro k
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  obtain ⟨q, hq_mem, hq_lt⟩ := opn_alpha_ge_five_exists_small_index_prime hodd hperf P hα5
  have hq1_lt : q₁ < k * (P.p + 1) := by
    change q < k * (P.p + 1) at hq_lt
    rw [hd_pf] at hq_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl <;> omega
  refine ⟨?_, fun hk5 ↦ ?_⟩
  · have hq1_2kp : q₁ < 2 * k * P.p := by
      have : P.p + 1 ≤ 2 * P.p := by omega
      have : k * (P.p + 1) ≤ k * (2 * P.p) := Nat.mul_le_mul_left k this
      linarith
    have hq1_10 : q₁ ^ 10 < 5120000 * P.p ^ (k + 10) := by
      calc q₁ ^ 10 < (2 * k * P.p) ^ 10 := Nat.pow_lt_pow_left hq1_2kp (by decide)
        _ = 1024 * k ^ 10 * P.p ^ 10 := by ring
        _ ≤ 1024 * (5000 * 5 ^ k) * P.p ^ 10 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 (k_pow_ten_le_lc53 k))
        _ = 5120000 * (5 ^ k * P.p ^ 10) := by ring
        _ ≤ 5120000 * (P.p ^ k * P.p ^ 10) :=
            Nat.mul_le_mul_left 5120000 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp5 k))
        _ = 5120000 * P.p ^ (k + 10) := by rw [pow_add]
    have hconst : (5120000 : ℝ) < K (1 / 240) ^ 6 :=
      lt_trans (by norm_num : (5120000 : ℝ) < (19 : ℝ) ^ 6) (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
    calc (q₁ : ℝ) ^ 10 < (5120000 : ℝ) * (P.p : ℝ) ^ (k + 10) := by exact_mod_cast hq1_10
      _ < K (1 / 240) ^ 6 * (P.p : ℝ) ^ (k + 10) :=
          mul_lt_mul_of_pos_right hconst (pow_pos (by exact_mod_cast P.hp_prime.pos) _)
  · have hq1_6p : q₁ < 6 * P.p := by rw [hk5] at hq1_lt; omega
    calc (q₁ : ℝ) < (6 : ℝ) * (P.p : ℝ) := by exact_mod_cast hq1_6p
      _ < K (1 / 240) * (P.p : ℝ) := mul_lt_mul_of_pos_right (by linarith) (by exact_mod_cast P.hp_prime.pos)

private theorem u2b_q3_bound_k5_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₃ : ℕ} (P : OddPerfectParams n) (hk5 : (P.α + 1) / 2 = 5)
    (hq3 : q₃.Prime) (hq3_odd : Odd q₃) (hq3_ge3 : 3 ≤ q₃)
    (hq3_s : q₃ ∣ P.s) (hp_dvd : P.p ∣ σ 1 (q₃ ^ 2)) :
    (q₃ : ℝ) ^ 2 < K (1 / 240) * (P.p : ℝ) ^ 7 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hα5 : 5 ≤ P.α := by have := P.hα4; omega
  have hσ2 : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := by
    rw [sigma_one_prime_pow hq3 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  rw [hσ2] at hp_dvd
  obtain ⟨_, _, _, sA, sB, x, y, _, _, _, _, _, _, _, _, _, _, hs_eq, _, hA_eq, hB_eq, _, _, _, _, _, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  rw [hk5] at hA_eq hB_eq
  have hq3_AB : q₃ ∣ σ 1 (P.p ^ (5 - 1)) ∨ q₃ ∣ (P.p ^ 5 + 1) / (P.p + 1) := by
    rw [hs_eq] at hq3_s
    rcases hq3.dvd_mul.mp hq3_s with hA | hB
    · exact Or.inl (dvd_trans hA ⟨x ^ 2, hA_eq⟩)
    · right
      have hhalf_mul : ((P.p + 1) / 2) * ((P.p ^ 5 + 1) / (P.p + 1)) = sB * y ^ 2 := by
        apply Nat.mul_left_cancel (by decide : 0 < 2)
        have h2p1 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
        calc 2 * (((P.p + 1) / 2) * ((P.p ^ 5 + 1) / (P.p + 1)))
            = (2 * ((P.p + 1) / 2)) * ((P.p ^ 5 + 1) / (P.p + 1)) := by ring
          _ = (P.p + 1) * ((P.p ^ 5 + 1) / (P.p + 1)) := by rw [h2p1]
          _ = P.p ^ 5 + 1 := Nat.mul_div_cancel' (alt_geom_dvd_and_eval (by decide : Odd 5)).1
          _ = 2 * (sB * y ^ 2) := by rw [hB_eq]; ring
      have hq3_prod : q₃ ∣ ((P.p + 1) / 2) * ((P.p ^ 5 + 1) / (P.p + 1)) :=
        hhalf_mul.symm ▸ dvd_trans hB ⟨y ^ 2, rfl⟩
      exact (hq3.dvd_mul.mp hq3_prod).resolve_left fun hhalf ↦
        (odd_div_half_add_one_and_sub_one_phi3_reciprocity P.p q₃ hp_odd hp5 hq3_odd hq3_ge3).1 hhalf hp_dvd
  have hcap := mod_p_phi3_cap_u2b P.hp_prime hp5 (by decide : Odd 5) (by decide : 3 ≤ 5) hq3.pos hq3_AB hp_dvd
  rw [show 2 * 5 - 3 = 7 by decide] at hcap
  calc (q₃ : ℝ) ^ 2 < (8 : ℝ) * (P.p : ℝ) ^ 7 := by exact_mod_cast hcap
    _ < K (1 / 240) * (P.p : ℝ) ^ 7 :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos (by exact_mod_cast P.hp_prime.pos) 7)

private theorem s_le_triple_prod_lc53 {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃}) :
    P.s ≤ q₁ * q₂ * q₃ := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hsub : P.s.primeFactors ⊆ {q₁, q₂, q₃} :=
    hd_pf ▸ Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ hd_pos.ne'
  calc P.s = ∏ r ∈ P.s.primeFactors, r := (Nat.prod_primeFactors_of_squarefree P.hs_squarefree).symm
    _ ≤ ∏ r ∈ ({q₁, q₂, q₃} : Finset ℕ), r :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦ by
          rw [← hd_pf] at hr; exact (Nat.prime_of_mem_primeFactors hr).one_le
    _ = q₁ * q₂ * q₃ := by
        rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, mul_assoc]

/-- Branch 1 (`2 ≤ e₃`): `(C3) + (Eu-full)` gives `(P.p : ℝ) ^ P.α < K (1 / 240) ^ 149`. -/
private theorem alpha_ge9_omega3_e3_ge2_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (he3 : 2 ≤ P.m.factorization q₃) :
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hK : 1 < K (1 / 240) := by linarith
  have hF3 := sigma_prime_pow_supp_three_lc53 P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_123_lc53.2.1)
  have hq3_718 : (q₃ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p * q₁ * q₂ : ℕ) : ℝ) ^ 241 := by
    have h := sigma_even_abc_240_lc53 hABC hq3 (by omega)
      (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq2.pos) hF3.2.2.2.2.2.2.2.2.1
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq3.one_le)
      (show 718 ≤ 480 * P.m.factorization q₃ - 242 by omega)) h
  have hq3_236 : (q₃ : ℝ) ^ 236 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
    have hq12 : ((P.p * q₁ * q₂ : ℕ) : ℝ) < (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by
      exact_mod_cast (calc P.p * q₁ * q₂ = P.p * (q₁ * q₂) := by ring
        _ < P.p * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' (lt_trans h12 h23) h23) P.hp_prime.pos
        _ = P.p * q₃ ^ 2 := by ring)
    refine lt_of_mul_lt_mul_right (a := (q₃ : ℝ) ^ 482) ?_ (by positivity)
    calc (q₃ : ℝ) ^ 236 * (q₃ : ℝ) ^ 482 = (q₃ : ℝ) ^ 718 := by rw [← pow_add]
      _ < K (1 / 240) ^ 240 * ((P.p * q₁ * q₂ : ℕ) : ℝ) ^ 241 := hq3_718
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq12 (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  have hs_lt : (P.s : ℝ) < (q₃ : ℝ) ^ 3 := by
    have hs_le := s_le_triple_prod_lc53 P h12 h23 hd_pf
    exact_mod_cast (calc P.s ≤ q₁ * q₂ * q₃ := hs_le
      _ < q₃ * q₃ * q₃ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' (lt_trans h12 h23) h23) hq3.pos
      _ = q₃ ^ 3 := by ring)
  have hEu : (P.p : ℝ) ^ (239 * P.α - 484) < K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by
    calc (P.p : ℝ) ^ (239 * P.α - 484) < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 :=
          euler_abc_240_s_bound_lc53 hABC P (by omega)
      _ < K (1 / 240) ^ 480 * ((q₃ : ℝ) ^ 3) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by rw [← pow_mul]
  have hp_bd : (P.p : ℝ) ^ ((239 * P.α - 484) * 236 - 241 * 723) < K (1 / 240) ^ 286800 := by
    have h := elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hq3.pos)
      (by norm_num) (by norm_num) (by omega) hEu hq3_236
    rwa [← pow_mul, ← pow_mul, ← pow_add, show 480 * 236 + 240 * 723 = 286800 by norm_num] at h
  exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 (by exact_mod_cast P.hp_prime.one_le) hK
    (C := 24352) (D := 12) hp_bd (by omega) (by omega)) (pow_lt_pow_right₀ hK (by norm_num))

/-- Branch 2 (`sB ≠ 1, ω(P.s) = 2, q₁ ∣ P.s`): `(Eu-sA)`/`(Eu-sB)` + U1 + `k ^ 10 ≤ 5000 * 5 ^ k`. -/
private theorem alpha_ge9_omega3_omega_s_two_q1_dvd_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα9 : 9 ≤ P.α) (hq1 : q₁.Prime) (h12 : q₁ < q₂) (h23 : q₂ < q₃)
    (hd_pf : P.index.primeFactors = {q₁, q₂, q₃}) (hωs2 : omega P.s = 2) (hq1_s : q₁ ∣ P.s)
    {sA sB x y : ℕ} (hsA_pos : 0 < sA) (hsB_pos : 0 < sB) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB) (hcop_s : Nat.Coprime sA sB)
    (hs_eq : P.s = sA * sB) (hA_eq : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_eq : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) (hsA3 : 3 ≤ sA) (hsB_ne1 : sB ≠ 1) :
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 := by
  set k := (P.α + 1) / 2
  have hk5 : 5 ≤ k := by have := P.hα4; omega
  have h2k : 2 * k = P.α + 1 := by have := P.hα4; omega
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hK : 1 < K (1 / 240) := by linarith
  have hω_sum : omega sA + omega sB = 2 := by
    rw [← hωs2]; unfold omega
    rw [hs_eq, Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint hcop_s.disjoint_primeFactors]
  have hωA1 : 1 ≤ omega sA := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hωB1 : 1 ≤ omega sB := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hprime_of_sf : ∀ t : ℕ, 0 < t → Squarefree t → omega t = 1 → t.Prime := fun t ht hsf hω ↦ by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hω
    have hr_mem : r ∈ t.primeFactors := by rw [hr]; exact Finset.mem_singleton_self r
    have hr_p := Nat.prime_of_mem_primeFactors hr_mem
    have hteq : t = r := by rw [← Nat.prod_primeFactors_of_squarefree hsf, hr, Finset.prod_singleton]
    exact hteq ▸ hr_p
  have hsA_p := hprime_of_sf sA hsA_pos hsA_sf (by omega)
  have hsB_p := hprime_of_sf sB hsB_pos hsB_sf (by omega)
  have hp_q1 : (P.p : ℝ) ^ (239 * k - 723) < K (1 / 240) ^ 541 * (q₁ : ℝ) ^ 241 := by
    have hq1_rpos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
    rw [hs_eq] at hq1_s
    rcases hq1.dvd_mul.mp hq1_s with h1 | h2
    · have heq : q₁ = sA := (Nat.prime_dvd_prime_iff_eq hq1 hsA_p).mp h1
      have hA := euler_abc_240_sA_bound_lc53 hABC P.hp_prime (by omega) hsA_pos hx_pos hA_eq
      rw [← heq] at hA
      exact lt_trans hA (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hK (by norm_num)) (pow_pos hq1_rpos 241))
    · have heq : q₁ = sB := (Nat.prime_dvd_prime_iff_eq hq1 hsB_p).mp h2
      have hB := euler_abc_240_sB_bound_lc53 hABC P.hp_prime (by omega) hsB_pos hy_pos hB_eq
      rw [← heq] at hB
      have h2K := two_pow_241_lt_K240_pow_61_lc53 hABC
      calc (P.p : ℝ) ^ (239 * k - 723) ≤ (P.p : ℝ) ^ (239 * k - 482) :=
            pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) (by omega)
        _ < 2 ^ 241 * K (1 / 240) ^ 480 * (q₁ : ℝ) ^ 241 := hB
        _ < K (1 / 240) ^ 61 * K (1 / 240) ^ 480 * (q₁ : ℝ) ^ 241 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2K (by positivity)) (pow_pos hq1_rpos 241)
        _ = K (1 / 240) ^ 541 * (q₁ : ℝ) ^ 241 := by rw [← pow_add]
  have hq1_10 := (u1_q1_bounds_lc53 hABC hodd hperf P (by omega) h12 h23 hd_pf).1
  have hp_bd : (P.p : ℝ) ^ ((239 * k - 723) * 10 - (k + 10) * 241) < K (1 / 240) ^ 6856 := by
    have h := elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hq1.pos)
      (by norm_num) (by norm_num) (by omega) hp_q1 hq1_10
    rwa [← pow_mul, ← pow_mul, ← pow_add, show 541 * 10 + 6 * 241 = 6856 by norm_num] at h
  exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 (by exact_mod_cast P.hp_prime.one_le) hK
    (C := 122) (D := 57) hp_bd (by omega) (by omega)) (pow_lt_pow_right₀ hK (by norm_num))

/-- Branch 4A (`e₃ = 1, 2 ≤ e₂, q₃ ∣ P.s`): closes `k ≥ 7` and `k = 5` (split on `P.p ∣ σ(q₃²)`). -/
private theorem alpha_ge9_omega3_e3_one_e2_ge2_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα9 : 9 ≤ P.α) (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq3_s : q₃ ∣ P.s) (he2 : 2 ≤ P.m.factorization q₂) (he3 : P.m.factorization q₃ = 1) :
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 := by
  set k := (P.α + 1) / 2
  have hk5 : 5 ≤ k := by have := P.hα4; omega
  have h2k : 2 * k = P.α + 1 := by have := P.hα4; omega
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ P.p := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < P.p := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < q₁ := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq2.pos
  have hq3_pos : (0 : ℝ) < q₃ := by exact_mod_cast hq3.pos
  have hF2 := sigma_prime_pow_supp_three_lc53 P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_123_lc53.1)
  have hF3 := sigma_prime_pow_supp_three_lc53 P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_123_lc53.2.1)
  have hC2 : (q₂ : ℝ) ^ 718 < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₃ : ℝ) ^ 241 := by
    have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega)
      (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos) hF2.2.2.2.2.2.2.2.2.1
    have h := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le)
      (show 718 ≤ 480 * P.m.factorization q₂ - 242 by omega)) h0
    simpa only [Nat.cast_mul, mul_pow, mul_assoc] using h
  have hEu_s : (P.p : ℝ) ^ (478 * k - 723) < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := by
    have h := euler_abc_240_s_bound_lc53 hABC P (by omega)
    rw [show 239 * P.α - 484 = 478 * k - 723 by omega] at h
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast s_le_triple_prod_lc53 P h12 h23 hd_pf) 241) (by positivity))
  have hU1 := u1_q1_bounds_lc53 hABC hodd hperf P (by omega) h12 h23 hd_pf
  rcases (by have := P.hα4; omega : 7 ≤ k ∨ k = 5) with hk7 | hk5_eq
  · have hC3 : (q₃ : ℝ) ^ 238 < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₂ : ℝ) ^ 241 := by
      have h := sigma_even_abc_240_lc53 hABC hq3 (by omega)
        (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq2.pos) hF3.2.2.2.2.2.2.2.2.1
      rw [he3, show 480 * 1 - 242 = 238 by norm_num] at h
      simpa only [Nat.cast_mul, mul_pow, mul_assoc] using h
    have hq2_bd : (q₂ : ℝ) ^ 112803 < K (1 / 240) ^ 114960 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 115439 :=
      lt_of_lt_of_eq (elim_pow_lc53 hq2_pos hq3_pos (by norm_num) (by norm_num) (by norm_num) hC2 hC3) (by ring)
    have hq3_bd : (q₃ : ℝ) ^ 112803 < K (1 / 240) ^ 230160 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 231119 :=
      lt_of_lt_of_eq (elim_pow_lc53 hq3_pos hq2_pos (by norm_num) (by norm_num) (by norm_num) hC3 hC2) (by ring)
    have hs_bd : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 112803 <
        (K (1 / 240) ^ 345120 * (P.p : ℝ) ^ 346558) * (q₁ : ℝ) ^ 459361 := by
      have hprod := mul_lt_mul'' hq2_bd hq3_bd (by positivity) (by positivity)
      have hmul := mul_lt_mul_of_pos_left hprod (pow_pos hq1_pos 112803)
      refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hmul (by ring))
    have hp_q1 : (P.p : ℝ) ^ ((478 * k - 723) * 112803 - 346558 * 241) <
        K (1 / 240) ^ 137319360 * (q₁ : ℝ) ^ 110706001 := by
      have hstep := elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
        (by norm_num) (by norm_num) (by omega) hEu_s
        (lt_of_lt_of_eq hs_bd (by ring : (K (1 / 240) ^ 345120 * (P.p : ℝ) ^ 346558) * (q₁ : ℝ) ^ 459361 =
          (K (1 / 240) ^ 345120 * (q₁ : ℝ) ^ 459361) * (P.p : ℝ) ^ 346558))
      refine lt_of_lt_of_eq hstep (by ring)
    have hp_bd : (P.p : ℝ) ^ (((478 * k - 723) * 112803 - 346558 * 241) * 10 - (k + 10) * 110706001) <
        K (1 / 240) ^ 2037429606 := by
      have h := elim_pow_lc53 hp_pos hq1_pos (by norm_num) (by norm_num) (by omega) hp_q1 hU1.1
      rwa [← pow_mul, ← pow_mul, ← pow_add, show 137319360 * 10 + 6 * 110706001 = 2037429606 by norm_num] at h
    exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 18585837) (D := 110) hp_bd (by omega) (by omega))
      (pow_lt_pow_right₀ hK (by norm_num))
  · have hq1_Kp : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) := hU1.2 hk5_eq
    have hEu_5 : (P.p : ℝ) ^ 1667 < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := by
      simpa only [hk5_eq, show 478 * 5 - 723 = 1667 by norm_num] using hEu_s
    have hC2' : (q₂ : ℝ) ^ 718 < (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482) * (q₃ : ℝ) ^ 241 := by
      calc (q₂ : ℝ) ^ 718 < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₃ : ℝ) ^ 241 := hC2
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241) * (q₃ : ℝ) ^ 241 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀
              (mul_lt_mul_of_pos_left hq1_Kp hp_pos) (by positivity) (by norm_num)) (by positivity)) (by positivity)
        _ = (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482) * (q₃ : ℝ) ^ 241 := by ring
    by_cases hp_dvd : P.p ∣ σ 1 (q₃ ^ 2)
    · have hq3_ge3 : 3 ≤ q₃ := by have := hq3.two_le; have := Nat.odd_iff.mp hq3_odd; omega
      have hq3_sq : (q₃ : ℝ) ^ 2 < K (1 / 240) * (P.p : ℝ) ^ 7 :=
        u2b_q3_bound_k5_lc53 hABC P hk5_eq hq3 hq3_odd hq3_ge3 hq3_s hp_dvd
      have hq2_1436 : (q₂ : ℝ) ^ 1436 < K (1 / 240) ^ 1203 * (P.p : ℝ) ^ 2651 := by
        have hsq := pow_lt_pow_left₀ hC2' (by positivity) (by norm_num : 2 ≠ 0)
        calc (q₂ : ℝ) ^ 1436 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_mul]
          _ < ((K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482) * (q₃ : ℝ) ^ 241) ^ 2 := hsq
          _ = (K (1 / 240) ^ 962 * (P.p : ℝ) ^ 964) * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
          _ < (K (1 / 240) ^ 962 * (P.p : ℝ) ^ 964) * (K (1 / 240) * (P.p : ℝ) ^ 7) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_sq (by positivity) (by norm_num)) (by positivity)
          _ = K (1 / 240) ^ 1203 * (P.p : ℝ) ^ 2651 := by ring
      have hs_1436 : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 1436 < K (1 / 240) ^ 3357 * (P.p : ℝ) ^ 9113 := by
        have h1 := pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num : 1436 ≠ 0)
        have h3 := pow_lt_pow_left₀ hq3_sq (by positivity) (by norm_num : 718 ≠ 0)
        have hm := mul_lt_mul'' (mul_lt_mul'' h1 hq2_1436 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
        refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hm (by ring))
      have hp_bd : (P.p : ℝ) ^ 197579 < K (1 / 240) ^ 1498317 := by
        have h := elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
          (by norm_num) (by norm_num) (by norm_num) hEu_5 hs_1436
        rwa [show 1667 * 1436 - 9113 * 241 = 197579 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
          show 480 * 1436 + 3357 * 241 = 1498317 by norm_num] at h
      exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 21953) (D := 69) hp_bd (by omega) (by omega))
        (pow_lt_pow_right₀ hK (by norm_num))
    · have hC3_np : (q₃ : ℝ) ^ 238 < (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by
        have h := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos hq1.pos hq2.pos)
          (hF3.2.2.2.2.2.2.2.2.2.1 (by rwa [he3, mul_one]))
        rw [he3, show 480 * 1 - 242 = 238 by norm_num] at h
        calc (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ * q₂ : ℕ) : ℝ) ^ 241 := h
          _ = K (1 / 240) ^ 240 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := by push_cast; rw [mul_pow]; ring
          _ < K (1 / 240) ^ 240 * (K (1 / 240) * (P.p : ℝ)) ^ 241 * (q₂ : ℝ) ^ 241 :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                (pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num)) (by positivity)) (by positivity)
          _ = (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by ring
      have hq2_bd : (q₂ : ℝ) ^ 112803 < K (1 / 240) ^ 230399 * (P.p : ℝ) ^ 172797 :=
        lt_of_lt_of_eq (elim_pow_lc53 hq2_pos hq3_pos (by norm_num) (by norm_num) (by norm_num) hC2' hC3_np) (by ring)
      have hq3_bd : (q₃ : ℝ) ^ 112803 < K (1 / 240) ^ 461279 * (P.p : ℝ) ^ 289200 :=
        lt_of_lt_of_eq (elim_pow_lc53 hq3_pos hq2_pos (by norm_num) (by norm_num) (by norm_num) hC3_np hC2') (by ring)
      have hs_bd : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 112803 < K (1 / 240) ^ 804481 * (P.p : ℝ) ^ 574800 := by
        have h1 := pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num : 112803 ≠ 0)
        have hm := mul_lt_mul'' (mul_lt_mul'' h1 hq2_bd (by positivity) (by positivity)) hq3_bd (by positivity) (by positivity)
        refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hm (by ring))
      have hp_bd : (P.p : ℝ) ^ 49515801 < K (1 / 240) ^ 248025361 := by
        have h := elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
          (by norm_num) (by norm_num) (by norm_num) hEu_5 hs_bd
        rwa [show 1667 * 112803 - 574800 * 241 = 49515801 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
          show 480 * 112803 + 804481 * 241 = 248025361 by norm_num] at h
      exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 5501755) (D := 46) hp_bd (by omega) (by omega))
        (pow_lt_pow_right₀ hK (by norm_num))

/-- Branches 4B & 4C (`e₂ = e₃ = 1, q₃ ∣ P.s`, with `b₃₂ = 0 ∨ b₂₃ = 0`, Prober Fix #3). -/
private theorem alpha_ge9_omega3_e2_e3_one_zero_cross_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα9 : 9 ≤ P.α) (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq3_s : q₃ ∣ P.s) (he2 : P.m.factorization q₂ = 1) (he3 : P.m.factorization q₃ = 1)
    (hzero : ¬ q₂ ∣ σ 1 (q₃ ^ 2) ∨ ¬ q₃ ∣ σ 1 (q₂ ^ 2)) :
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 := by
  set k := (P.α + 1) / 2
  have hk5 : 5 ≤ k := by have := P.hα4; omega
  have h2k : 2 * k = P.α + 1 := by have := P.hα4; omega
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ P.p := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < P.p := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < q₁ := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq2.pos
  have hq3_pos : (0 : ℝ) < q₃ := by exact_mod_cast hq3.pos
  have hEu_s : (P.p : ℝ) ^ (478 * k - 723) < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := by
    have h := euler_abc_240_s_bound_lc53 hABC P (by omega)
    rw [show 239 * P.α - 484 = 478 * k - 723 by omega] at h
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast s_le_triple_prod_lc53 P h12 h23 hd_pf) 241) (by positivity))
  have hU1 := u1_q1_bounds_lc53 hABC hodd hperf P (by omega) h12 h23 hd_pf
  have hF3 := sigma_prime_pow_supp_three_lc53 P hq3 hq2 hq1 h23.ne' (lt_trans h12 h23).ne' h12.ne'
    (hd_pf.trans triple_perm_123_lc53.2.2.2)
  rcases hzero with hnb32 | hnb23
  · -- Branch 4B (`b₃₂ = 0`): all `k ≥ 5` in one shot!
    have hC3_nq2 : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := by
      have h := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos P.hp_prime.pos hq1.pos)
        (hF3.2.2.2.2.2.2.2.2.2.2 (by rwa [he3, mul_one]))
      rw [he3, show 480 * 1 - 242 = 238 by norm_num] at h
      simpa only [Nat.cast_mul] using h
    have hEu_q13 : (P.p : ℝ) ^ (478 * k - 723) < (K (1 / 240) ^ 480 * (q₁ : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by
      have h13 : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) < (q₁ : ℝ) * (q₃ : ℝ) ^ 2 := by
        have : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
        nlinarith [mul_pos hq1_pos hq3_pos]
      calc (P.p : ℝ) ^ (478 * k - 723) < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := hEu_s
        _ < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h13 (by positivity) (by norm_num)) (by positivity)
        _ = (K (1 / 240) ^ 480 * (q₁ : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by ring
    have hp_q1 : (P.p : ℝ) ^ ((478 * k - 723) * 238 - 241 * 482) <
        K (1 / 240) ^ 229920 * (q₁ : ℝ) ^ 173520 := by
      have hstep := elim_pow_lc53 hp_pos hq3_pos (by norm_num) (by norm_num) (by omega) hEu_q13
        (lt_of_lt_of_eq hC3_nq2 (by ring : K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 =
          (K (1 / 240) ^ 240 * (q₁ : ℝ) ^ 241) * (P.p : ℝ) ^ 241))
      refine lt_of_lt_of_eq hstep (by ring)
    have hp_bd : (P.p : ℝ) ^ (((478 * k - 723) * 238 - 241 * 482) * 10 - (k + 10) * 173520) <
        K (1 / 240) ^ 3340320 := by
      have h := elim_pow_lc53 hp_pos hq1_pos (by norm_num) (by norm_num) (by omega) hp_q1 hU1.1
      rwa [← pow_mul, ← pow_mul, ← pow_add, show 229920 * 10 + 6 * 173520 = 3340320 by norm_num] at h
    exact p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 22560) (D := 149) hp_bd (by omega) (by omega)
  · -- Branch 4C (`b₂₃ = 0`): `k ≥ 7` vs `k = 5` split on `P.p ∣ σ(q₃²)`!
    have hF2 := sigma_prime_pow_supp_three_lc53 P hq2 hq3 hq1 h23.ne h12.ne' (lt_trans h12 h23).ne'
      (hd_pf.trans triple_perm_123_lc53.2.2.1)
    have hC2_nq3 : (q₂ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := by
      have h := sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos P.hp_prime.pos hq1.pos)
        (hF2.2.2.2.2.2.2.2.2.2.2 (by rwa [he2, mul_one]))
      rw [he2, show 480 * 1 - 242 = 238 by norm_num] at h
      simpa only [Nat.cast_mul] using h
    rcases (by have := P.hα4; omega : 7 ≤ k ∨ k = 5) with hk7 | hk5_eq
    · have hC3 : (q₃ : ℝ) ^ 238 < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₂ : ℝ) ^ 241 := by
        have h := sigma_even_abc_240_lc53 hABC hq3 (by omega)
          (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq2.pos) hq1.pos) hF3.2.2.2.2.2.2.2.2.1
        rw [he3, show 480 * 1 - 242 = 238 by norm_num] at h
        calc (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((P.p * q₂ * q₁ : ℕ) : ℝ) ^ 241 := h
          _ = (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₂ : ℝ) ^ 241 := by push_cast; ring
      have hq3_bd : (q₃ : ℝ) ^ 56644 < K (1 / 240) ^ 114960 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 115439 := by
        have h1 := pow_lt_pow_left₀ hC3 (by positivity) (by norm_num : 238 ≠ 0)
        have h2 := pow_lt_pow_left₀ hC2_nq3 (by positivity) (by norm_num : 241 ≠ 0)
        calc (q₃ : ℝ) ^ 56644 = ((q₃ : ℝ) ^ 238) ^ 238 := by rw [← pow_mul, show 238 * 238 = 56644 by norm_num]
          _ < ((K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) * (q₂ : ℝ) ^ 241) ^ 238 := h1
          _ = (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) ^ 238 * ((q₂ : ℝ) ^ 238) ^ 241 := by ring
          _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) ^ 238 *
              (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241) ^ 241 :=
              mul_lt_mul_of_pos_left h2 (by positivity)
          _ = K (1 / 240) ^ 114960 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 115439 := by ring
      have hs_bd : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 56644 <
          (K (1 / 240) ^ 172080 * (q₁ : ℝ) ^ 229441) * (P.p : ℝ) ^ 172797 := by
        have h2' := pow_lt_pow_left₀ hC2_nq3 (by positivity) (by norm_num : 238 ≠ 0)
        have hprod := mul_lt_mul'' h2' hq3_bd (by positivity) (by positivity)
        have hmul := mul_lt_mul_of_pos_left hprod (pow_pos hq1_pos 56644)
        refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hmul (by ring))
      have hp_q1 : (P.p : ℝ) ^ ((478 * k - 723) * 56644 - 172797 * 241) <
          K (1 / 240) ^ 68660400 * (q₁ : ℝ) ^ 55295281 := by
        refine lt_of_lt_of_eq (elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
          (by norm_num) (by norm_num) (by omega) hEu_s hs_bd) (by ring)
      have hp_bd : (P.p : ℝ) ^ (((478 * k - 723) * 56644 - 172797 * 241) * 10 - (k + 10) * 55295281) <
          K (1 / 240) ^ 1018375686 := by
        have h := elim_pow_lc53 hp_pos hq1_pos (by norm_num) (by norm_num) (by omega) hp_q1 hU1.1
        rwa [← pow_mul, ← pow_mul, ← pow_add, show 68660400 * 10 + 6 * 55295281 = 1018375686 by norm_num] at h
      exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 9947044) (D := 103) hp_bd (by omega) (by omega))
        (pow_lt_pow_right₀ hK (by norm_num))
    · have hq1_Kp : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) := hU1.2 hk5_eq
      have hEu_5 : (P.p : ℝ) ^ 1667 < K (1 / 240) ^ 480 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := by
        simpa only [hk5_eq, show 478 * 5 - 723 = 1667 by norm_num] using hEu_s
      have hq2_238 : (q₂ : ℝ) ^ 238 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
        calc (q₂ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := hC2_nq3
          _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq1_Kp hp_pos)
                (by positivity) (by norm_num)) (by positivity)
          _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
      by_cases hp_dvd : P.p ∣ σ 1 (q₃ ^ 2)
      · have hq3_ge3 : 3 ≤ q₃ := by have := hq3.two_le; have := Nat.odd_iff.mp hq3_odd; omega
        have hq3_sq : (q₃ : ℝ) ^ 2 < K (1 / 240) * (P.p : ℝ) ^ 7 :=
          u2b_q3_bound_k5_lc53 hABC P hk5_eq hq3 hq3_odd hq3_ge3 hq3_s hp_dvd
        have hs_238 : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 238 < K (1 / 240) ^ 838 * (P.p : ℝ) ^ 1553 := by
          have h1 := pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num : 238 ≠ 0)
          have h3 := pow_lt_pow_left₀ hq3_sq (by positivity) (by norm_num : 119 ≠ 0)
          have hm := mul_lt_mul'' (mul_lt_mul'' h1 hq2_238 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hm (by ring))
        have hp_bd : (P.p : ℝ) ^ 22473 < K (1 / 240) ^ 316198 := by
          have h := elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
            (by norm_num) (by norm_num) (by norm_num) hEu_5 hs_238
          rwa [show 1667 * 238 - 1553 * 241 = 22473 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
            show 480 * 238 + 838 * 241 = 316198 by norm_num] at h
        exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 2497) (D := 127) hp_bd (by omega) (by omega))
          (pow_lt_pow_right₀ hK (by norm_num))
      · have hC3_np : (q₃ : ℝ) ^ 238 < (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by
          have h := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos hq2.pos hq1.pos)
            (hF3.2.2.2.2.2.2.2.2.2.1 (by rwa [he3, mul_one]))
          rw [he3, show 480 * 1 - 242 = 238 by norm_num] at h
          calc (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₂ * q₁ : ℕ) : ℝ) ^ 241 := h
            _ = K (1 / 240) ^ 240 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := by push_cast; rw [mul_pow]; ring
            _ < K (1 / 240) ^ 240 * (K (1 / 240) * (P.p : ℝ)) ^ 241 * (q₂ : ℝ) ^ 241 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                  (pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num)) (by positivity)) (by positivity)
            _ = (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by ring
        have hq3_bd : (q₃ : ℝ) ^ 56644 < K (1 / 240) ^ 230399 * (P.p : ℝ) ^ 173520 := by
          have h1 := pow_lt_pow_left₀ hC3_np (by positivity) (by norm_num : 238 ≠ 0)
          have h2 := pow_lt_pow_left₀ hq2_238 (by positivity) (by norm_num : 241 ≠ 0)
          calc (q₃ : ℝ) ^ 56644 = ((q₃ : ℝ) ^ 238) ^ 238 := by rw [← pow_mul, show 238 * 238 = 56644 by norm_num]
            _ < ((K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 238 := h1
            _ = (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) ^ 238 * ((q₂ : ℝ) ^ 238) ^ 241 := by ring
            _ < (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241) ^ 238 * (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482) ^ 241 :=
                mul_lt_mul_of_pos_left h2 (by positivity)
            _ = K (1 / 240) ^ 230399 * (P.p : ℝ) ^ 173520 := by ring
        have hs_bd : ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 56644 < K (1 / 240) ^ 401521 * (P.p : ℝ) ^ 344880 := by
          have h1 := pow_lt_pow_left₀ hq1_Kp (by positivity) (by norm_num : 56644 ≠ 0)
          have h2 := pow_lt_pow_left₀ hq2_238 (by positivity) (by norm_num : 238 ≠ 0)
          have hm := mul_lt_mul'' (mul_lt_mul'' h1 h2 (by positivity) (by positivity)) hq3_bd (by positivity) (by positivity)
          refine lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq hm (by ring))
        have hp_bd : (P.p : ℝ) ^ 11309468 < K (1 / 240) ^ 123955681 := by
          have h := elim_pow_lc53 hp_pos (mul_pos (mul_pos hq1_pos hq2_pos) hq3_pos)
            (by norm_num) (by norm_num) (by norm_num) hEu_5 hs_bd
          rwa [show 1667 * 56644 - 344880 * 241 = 11309468 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
            show 480 * 56644 + 401521 * 241 = 123955681 by norm_num] at h
        exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 hp1 hK (C := 1256607) (D := 99) hp_bd (by omega) (by omega))
          (pow_lt_pow_right₀ hK (by norm_num))

/-- Pure-`ℕ` Vieta helper for Branch 4D: from `q₂²+q₂+1 = p^c₂ q₁^b₂₁ q₃` and
`q₃²+q₃+1 = p^c₃ q₁^b₃₁ q₂` (`p % 4 = 1` prime, `b₂₁, b₃₁ ≤ 2 * e₁`), proves `c₂ = 0 ∨ c₃ = 0`
and hence `q₂ < 5 * q₁ ^ (2 * e₁) ∧ q₃ < 25 * q₁ ^ (2 * e₁)`. -/
private theorem vieta_q23_bound_by_q1_pow_lc53 {p q₁ q₂ q₃ e₁ c₂ b₂₁ c₃ b₃₁ : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h23 : q₂ < q₃) (hb21 : b₂₁ ≤ 2 * e₁) (hb31 : b₃₁ ≤ 2 * e₁)
    (hEq2 : q₂ ^ 2 + q₂ + 1 = p ^ c₂ * q₁ ^ b₂₁ * q₃)
    (hEq3 : q₃ ^ 2 + q₃ + 1 = p ^ c₃ * q₁ ^ b₃₁ * q₂) :
    q₂ < 5 * q₁ ^ (2 * e₁) ∧ q₃ < 25 * q₁ ^ (2 * e₁) := by
  have hV := (reciprocal_phi3_vieta_jumping_pure_nat hq2.pos hq3.pos ((Nat.coprime_primes hq2 hq3).mpr h23.ne)
    ⟨p ^ c₃ * q₁ ^ b₃₁, by linarith⟩).1 ⟨p ^ c₂ * q₁ ^ b₂₁, by linarith⟩
  have hq3_lt_5q2 : q₃ < 5 * q₂ := hV.2.1 hq2.two_le
  set A := p ^ c₂ * q₁ ^ b₂₁; set B := p ^ c₃ * q₁ ^ b₃₁
  have hlin2 : A + q₃ + 1 = 5 * q₂ := Nat.eq_of_mul_eq_mul_left hq3.pos (by nlinarith [hV.1, hEq2])
  have hlin3 : B + q₂ + 1 = 5 * q₃ := Nat.eq_of_mul_eq_mul_left hq2.pos (by nlinarith [hV.1, hEq3])
  have hc2_or_c3 : c₂ = 0 ∨ c₃ = 0 := by
    by_contra hboth
    push Not at hboth
    have hp_A : (p : ℤ) ∣ (A : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self p hboth.1) _)
    have hp_B : (p : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (dvd_pow_self p hboth.2) _)
    have h1Z : (A : ℤ) + q₃ + 1 = 5 * q₂ := by exact_mod_cast hlin2
    have h2Z : (B : ℤ) + q₂ + 1 = 5 * q₃ := by exact_mod_cast hlin3
    have hcop_p6 : IsCoprime (p : ℤ) 6 := Int.isCoprime_iff_nat_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h6 ↦ by
      have := Nat.le_of_dvd (by decide) h6; have := hp.two_le
      have h5 : p = 5 := by omega
      rw [h5] at h6; revert h6; decide)
    have hp_diff : (p : ℤ) ∣ (q₂ : ℤ) - q₃ := hcop_p6.dvd_of_dvd_mul_left
      (by rw [show 6 * ((q₂ : ℤ) - q₃) = (A : ℤ) - (B : ℤ) by linarith]; exact dvd_sub hp_A hp_B)
    have hp_4q2 : (p : ℤ) ∣ 4 * (q₂ : ℤ) - 1 := by
      rw [show 4 * (q₂ : ℤ) - 1 = (B : ℤ) + 5 * ((q₂ : ℤ) - q₃) by linarith]
      exact dvd_add hp_B (dvd_mul_of_dvd_right hp_diff 5)
    have hp_21 : p ∣ 21 := Int.natCast_dvd_natCast.mp (by
      have hp_phi : (p : ℤ) ∣ (q₂ : ℤ) ^ 2 + q₂ + 1 := by
        rw [show (q₂ : ℤ) ^ 2 + q₂ + 1 = (A : ℤ) * q₃ by exact_mod_cast hEq2]; exact dvd_mul_of_dvd_left hp_A _
      rw [show ((21 : ℕ) : ℤ) = 16 * ((q₂ : ℤ) ^ 2 + q₂ + 1) - (4 * (q₂ : ℤ) - 1) * (4 * (q₂ : ℤ) + 5) by push_cast; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hp_phi 16) (dvd_mul_of_dvd_left hp_4q2 _))
    rcases hp.dvd_mul.mp (show p ∣ 3 * 7 from hp_21) with h3 | h7
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7; omega
  rcases hc2_or_c3 with hc20 | hc30
  · have hA_le : A ≤ q₁ ^ (2 * e₁) := by
      dsimp only [A]; rw [hc20, pow_zero, one_mul]; exact Nat.pow_le_pow_right hq1.pos hb21
    have hq2_lt : q₂ < 5 * A := Nat.lt_of_mul_lt_mul_right (a := q₂) (by
      calc q₂ * q₂ < q₂ ^ 2 + q₂ + 1 := by nlinarith
        _ = A * q₃ := hEq2
        _ < A * (5 * q₂) := Nat.mul_lt_mul_of_pos_left hq3_lt_5q2 (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq1.pos _))
        _ = (5 * A) * q₂ := by ring)
    exact ⟨lt_of_lt_of_le hq2_lt (Nat.mul_le_mul_left 5 hA_le), by omega⟩
  · have hB_le : B ≤ q₁ ^ (2 * e₁) := by
      dsimp only [B]; rw [hc30, pow_zero, one_mul]; exact Nat.pow_le_pow_right hq1.pos hb31
    have hq3_lt : q₃ < B := Nat.lt_of_mul_lt_mul_right (a := q₃) (by
      calc q₃ * q₃ < q₃ ^ 2 + q₃ + 1 := by nlinarith
        _ = B * q₂ := hEq3
        _ < B * q₃ := Nat.mul_lt_mul_of_pos_left h23 (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq1.pos _)))
    exact ⟨by omega, by omega⟩

private theorem sigma_even_eq_prime_pow_ge2_abc240_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q p e c : ℕ} (hq : q.Prime) (hp : p.Prime) (he : 1 ≤ e) (hc : 2 ≤ c)
    (hEq : σ 1 (q ^ (2 * e)) = p ^ c) : (q : ℝ) ^ (2 * e) < K (1 / 240) ^ 541 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | he2
  · have hσ1_phi : q ^ 2 + q + 1 = p ^ c := by
      rw [← hEq, mul_one, sigma_one_prime_pow hq 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    have hc3 : 3 ≤ c := by
      by_contra hlt; have hc2 : c = 2 := by omega
      rw [hc2] at hσ1_phi
      have hq_pos := hq.pos
      have h1 : q < p := by nlinarith
      have h2 : p < q + 1 := by nlinarith
      omega
    have hq4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq hp hc3 hσ1_phi
    rw [mul_one]
    calc (q : ℝ) ^ 2 < (K (1 / 240) ^ 4) ^ 2 := pow_lt_pow_left₀ hq4 (by positivity) (by norm_num)
      _ = K (1 / 240) ^ 8 := by rw [← pow_mul]
      _ < K (1 / 240) ^ 541 := pow_lt_pow_right₀ hK (by norm_num)
  · have hR : ∀ r ∈ (σ 1 (q ^ (2 * e))).primeFactors, r ∣ p := fun r hr ↦ by
      rw [hEq] at hr; exact (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
    have h1 := sigma_even_abc_240_lc53 hABC hq he hp.pos hR
    have h2 : (p : ℝ) ^ 2 < (2 : ℝ) * (q : ℝ) ^ (2 * e) := by
      have hσ_lt : σ 1 (q ^ (2 * e)) < 2 * q ^ (2 * e) := by
        have hg := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
        have hq2' := hq.two_le
        refine Nat.lt_of_mul_lt_mul_left (a := q - 1) ?_
        calc (q - 1) * σ 1 (q ^ (2 * e)) < q ^ (2 * e + 1) := by omega
          _ = q * q ^ (2 * e) := pow_succ' q _
          _ ≤ ((q - 1) * 2) * q ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
          _ = (q - 1) * (2 * q ^ (2 * e)) := by ring
      exact_mod_cast lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos hc) (hEq ▸ hσ_lt)
    have hnet := elim_pow_lc53 (by exact_mod_cast hq.pos) (by exact_mod_cast hp.pos)
      (by norm_num) (by norm_num) (by omega) h1 h2
    have h2K := two_pow_241_lt_K240_pow_61_lc53 hABC
    calc (q : ℝ) ^ (2 * e) ≤ (q : ℝ) ^ ((480 * e - 242) * 2 - 2 * e * 241) :=
          pow_le_pow_right₀ (by exact_mod_cast hq.one_le) (by omega)
      _ < (K (1 / 240) ^ 240) ^ 2 * (2 : ℝ) ^ 241 := hnet
      _ < K (1 / 240) ^ 480 * K (1 / 240) ^ 61 := by
          rw [← pow_mul, show 240 * 2 = 480 by norm_num]; exact mul_lt_mul_of_pos_left h2K (by positivity)
      _ = K (1 / 240) ^ 541 := by rw [← pow_add, show 480 + 61 = 541 by norm_num]

/-- Branch 4D (`e₂ = e₃ = 1, q₂ ∣ P.s, q₃ ∣ P.s, q₂ ∣ σ(q₃²), q₃ ∣ σ(q₂²)`):
exhaustion forces `σ 1 (q₁ ^ (2 * e₁)) = P.p ^ c₁` while Vieta jumping on `(q₂, q₃)` forces
`q₂ < 5 * q₁ ^ (2 * e₁) ∧ q₃ < 25 * q₁ ^ (2 * e₁)`, closing both `c₁ = 1` and `2 ≤ c₁`. -/
private theorem alpha_ge9_omega3_e2_e3_one_vieta_lc53 {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he2 : P.m.factorization q₂ = 1) (he3 : P.m.factorization q₃ = 1)
    (hb32 : q₂ ∣ σ 1 (q₃ ^ 2)) (hb23 : q₃ ∣ σ 1 (q₂ ^ 2)) :
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 ∨ (radical P.index : ℝ) < K (1 / 240) ^ 1625 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hF1 := sigma_prime_pow_supp_three_lc53 P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_prime_pow_supp_three_lc53 P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_123_lc53.1)
  have hF3 := sigma_prime_pow_supp_three_lc53 P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_123_lc53.2.1)
  set e₁ := P.m.factorization q₁
  have he1 : 1 ≤ e₁ := hF1.1
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hσ_pos : ∀ q : ℕ, q.Prime → ∀ e : ℕ, 0 < σ 1 (q ^ (2 * e)) := fun q hq e ↦ by
    rw [sigma_one_prime_pow hq]; exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hS1_pos := hσ_pos q₁ hq1 e₁
  have hS2_pos : 0 < σ 1 (q₂ ^ 2) := by simpa only [mul_one] using hσ_pos q₂ hq2 1
  have hS3_pos : 0 < σ 1 (q₃ ^ 2) := by simpa only [mul_one] using hσ_pos q₃ hq3 1
  have hprod_dvd : σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ 2) * σ 1 (q₃ ^ 2) ∣ P.p ^ P.α * P.index := by
    have h := sigma_triple_prod_dvd_lc53 P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne
    rwa [he2, he3, mul_one] at h
  have hd_f2 : P.index.factorization q₂ = 1 := hF2.2.2.2.2.2.2.1 hq2_s he2
  have hd_f3 : P.index.factorization q₃ = 1 := hF3.2.2.2.2.2.2.1 hq3_s he3
  have hRHS_f2 : (P.p ^ P.α * P.index).factorization q₂ = 1 := by
    rw [Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) hd_pos.ne', add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hF1.2.2.1.symm, zero_add, hd_f2]
  have hRHS_f3 : (P.p ^ P.α * P.index).factorization q₃ = 1 := by
    rw [Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) hd_pos.ne', add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hF1.2.2.2.1.symm, zero_add, hd_f3]
  have hle_fac := (Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos hS1_pos hS2_pos) hS3_pos).ne'
    (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) hd_pos).ne').mpr hprod_dvd
  have hle2 := hle_fac q₂
  have hle3 := hle_fac q₃
  rw [Nat.factorization_mul (Nat.mul_pos hS1_pos hS2_pos).ne' hS3_pos.ne', add_apply,
    Nat.factorization_mul hS1_pos.ne' hS2_pos.ne', add_apply, hRHS_f2] at hle2
  rw [Nat.factorization_mul (Nat.mul_pos hS1_pos hS2_pos).ne' hS3_pos.ne', add_apply,
    Nat.factorization_mul hS1_pos.ne' hS2_pos.ne', add_apply, hRHS_f3] at hle3
  have h32_ge1 : 1 ≤ (σ 1 (q₃ ^ 2)).factorization q₂ := (hq2.dvd_iff_one_le_factorization hS3_pos.ne').mp hb32
  have h23_ge1 : 1 ≤ (σ 1 (q₂ ^ 2)).factorization q₃ := (hq3.dvd_iff_one_le_factorization hS2_pos.ne').mp hb23
  have hf1_2 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₂ = 0 := by omega
  have hf1_3 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₃ = 0 := by omega
  have hf3_2 : (σ 1 (q₃ ^ 2)).factorization q₂ = 1 := by omega
  have hf2_3 : (σ 1 (q₂ ^ 2)).factorization q₃ = 1 := by omega
  obtain ⟨c₁, hc1_def⟩ : ∃ c₁ : ℕ, c₁ = (σ 1 (q₁ ^ (2 * e₁))).factorization P.p := ⟨_, rfl⟩
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = P.p ^ c₁ := by
    have h := hF1.2.2.2.2.2.2.2.1
    rw [hf1_2, hf1_3, pow_zero, pow_zero, mul_one, mul_one, ← hc1_def] at h; exact h
  have hc1_pos : 1 ≤ c₁ := by
    by_contra hc0
    have h1 : σ 1 (q₁ ^ (2 * e₁)) = 1 := by rw [hσ1_eq, show c₁ = 0 by omega, pow_zero]
    have hgt : q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) := by
      rw [sigma_one_prime_pow hq1, Finset.sum_range_succ]
      have : 0 < ∑ i ∈ Finset.range (2 * e₁), q₁ ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos hq1.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    have : 1 ≤ q₁ ^ (2 * e₁) := pow_pos hq1.pos _
    omega
  have hσ2_phi : σ 1 (q₂ ^ 2) = q₂ ^ 2 + q₂ + 1 := by
    rw [sigma_one_prime_pow hq2 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hσ3_phi : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := by
    rw [sigma_one_prime_pow hq3 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hEq2 : q₂ ^ 2 + q₂ + 1 = P.p ^ (σ 1 (q₂ ^ 2)).factorization P.p * q₁ ^ (σ 1 (q₂ ^ 2)).factorization q₁ * q₃ := by
    have h := hF2.2.2.2.2.2.2.2.1; rw [he2, mul_one] at h
    rw [← hσ2_phi]; conv_lhs => rw [h, hf2_3, pow_one]
  have hEq3 : q₃ ^ 2 + q₃ + 1 = P.p ^ (σ 1 (q₃ ^ 2)).factorization P.p * q₁ ^ (σ 1 (q₃ ^ 2)).factorization q₁ * q₂ := by
    have h := hF3.2.2.2.2.2.2.2.1; rw [he3, mul_one] at h
    rw [← hσ3_phi]; conv_lhs => rw [h, hf3_2, pow_one]
  have hd_f1_le : P.index.factorization q₁ ≤ 2 * e₁ := hF1.2.2.2.2.2.1
  have hS2_dvd : σ 1 (q₂ ^ 2) ∣ P.p ^ P.α * P.index := by
    have h := hF2.2.2.2.2.1; rwa [he2, mul_one] at h
  have hS3_dvd : σ 1 (q₃ ^ 2) ∣ P.p ^ P.α * P.index := by
    have h := hF3.2.2.2.2.1; rwa [he3, mul_one] at h
  have hcop_q1p : Nat.Coprime (q₁ ^ (σ 1 (q₂ ^ 2)).factorization q₁) (P.p ^ P.α) :=
    ((Nat.coprime_primes hq1 P.hp_prime).mpr hF1.2.1.symm).pow _ _
  have hcop_q1p' : Nat.Coprime (q₁ ^ (σ 1 (q₃ ^ 2)).factorization q₁) (P.p ^ P.α) :=
    ((Nat.coprime_primes hq1 P.hp_prime).mpr hF1.2.1.symm).pow _ _
  have hb21_le : (σ 1 (q₂ ^ 2)).factorization q₁ ≤ 2 * e₁ :=
    le_trans ((hq1.pow_dvd_iff_le_factorization hd_pos.ne').mp
      (hcop_q1p.dvd_of_dvd_mul_left (dvd_trans (Nat.ordProj_dvd _ q₁) hS2_dvd))) hd_f1_le
  have hb31_le : (σ 1 (q₃ ^ 2)).factorization q₁ ≤ 2 * e₁ :=
    le_trans ((hq1.pow_dvd_iff_le_factorization hd_pos.ne').mp
      (hcop_q1p'.dvd_of_dvd_mul_left (dvd_trans (Nat.ordProj_dvd _ q₁) hS3_dvd))) hd_f1_le
  have hq23_lt := vieta_q23_bound_by_q1_pow_lc53 P.hp_prime P.hp4 hq1 hq2 hq3 h23 hb21_le hb31_le hEq2 hEq3
  rcases (by omega : c₁ = 1 ∨ 2 ≤ c₁) with hc1_1 | hc1_2
  · left
    have hq1_pow_lt : q₁ ^ (2 * e₁) < P.p := by
      have hgt : q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) := by
        rw [sigma_one_prime_pow hq1, Finset.sum_range_succ]
        have : 0 < ∑ i ∈ Finset.range (2 * e₁), q₁ ^ i :=
          Finset.sum_pos (fun i _ ↦ pow_pos hq1.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
        omega
      rwa [hσ1_eq, hc1_1, pow_one] at hgt
    have hs_lt : P.s < 125 * P.p ^ 3 := by
      have h1 : q₁ < P.p := lt_of_le_of_lt (by simpa only [pow_one] using Nat.pow_le_pow_right hq1.pos (by omega : 1 ≤ 2 * e₁)) hq1_pow_lt
      have h2 : q₂ < 5 * P.p := lt_trans hq23_lt.1 (Nat.mul_lt_mul_of_pos_left hq1_pow_lt (by norm_num))
      have h3 : q₃ < 25 * P.p := lt_trans hq23_lt.2 (Nat.mul_lt_mul_of_pos_left hq1_pow_lt (by norm_num))
      calc P.s ≤ q₁ * q₂ * q₃ := s_le_triple_prod_lc53 P h12 h23 hd_pf
        _ < P.p * (5 * P.p) * (25 * P.p) := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2) h3
        _ = 125 * P.p ^ 3 := by ring
    have hs_r : (P.s : ℝ) < K (1 / 240) ^ 2 * (P.p : ℝ) ^ 3 :=
      lt_trans (by exact_mod_cast hs_lt) (mul_lt_mul_of_pos_right
        (lt_trans (by norm_num : (125 : ℝ) < (19 : ℝ) ^ 2) (pow_lt_pow_left₀ h19 (by norm_num) (by norm_num)))
        (pow_pos (by exact_mod_cast P.hp_prime.pos) 3))
    have hEu := euler_abc_240_s_bound_lc53 hABC P (by omega)
    have hcomb : (P.p : ℝ) ^ (239 * P.α - 1207) * (P.p : ℝ) ^ 723 < K (1 / 240) ^ 962 * (P.p : ℝ) ^ 723 := by
      rw [← pow_add, show 239 * P.α - 1207 + 723 = 239 * P.α - 484 by omega]
      calc (P.p : ℝ) ^ (239 * P.α - 484) < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := hEu
        _ < K (1 / 240) ^ 480 * (K (1 / 240) ^ 2 * (P.p : ℝ) ^ 3) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_r (by positivity) (by norm_num)) (by positivity)
        _ = K (1 / 240) ^ 962 * (P.p : ℝ) ^ 723 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
              show 480 + 2 * 241 = 962 by norm_num, show 3 * 241 = 723 by norm_num]
    exact lt_trans (p_pow_alpha_lt_of_scaled_lc53 (by exact_mod_cast P.hp_prime.one_le) hK
      (C := 104) (D := 10) (lt_of_mul_lt_mul_right hcomb (by positivity))
      (by omega) (by norm_num)) (pow_lt_pow_right₀ hK (by norm_num))
  · right
    have hq1_2e1 : (q₁ : ℝ) ^ (2 * e₁) < K (1 / 240) ^ 541 :=
      sigma_even_eq_prime_pow_ge2_abc240_lc53 hABC hq1 P.hp_prime he1 hc1_2 hσ1_eq
    have hrad_eq : radical P.index = q₁ * q₂ * q₃ := by
      unfold radical
      rw [hd_pf, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, mul_assoc]
    have hrad_lt : radical P.index < 125 * (q₁ ^ (2 * e₁)) ^ 3 := by
      have h1 : q₁ ≤ q₁ ^ (2 * e₁) := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq1.pos (by omega : 1 ≤ 2 * e₁)
      have hq1_2e1_pos : 0 < q₁ ^ (2 * e₁) := pow_pos hq1.pos _
      rw [hrad_eq]
      calc q₁ * q₂ * q₃ < q₁ ^ (2 * e₁) * (5 * q₁ ^ (2 * e₁)) * (25 * q₁ ^ (2 * e₁)) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt h1 hq23_lt.1 hq1_2e1_pos)
              hq23_lt.2.le (by positivity)
        _ = 125 * (q₁ ^ (2 * e₁)) ^ 3 := by ring
    calc (radical P.index : ℝ) < (125 : ℝ) * ((q₁ : ℝ) ^ (2 * e₁)) ^ 3 := by exact_mod_cast hrad_lt
      _ < K (1 / 240) ^ 2 * (K (1 / 240) ^ 541) ^ 3 :=
          mul_lt_mul'' (lt_trans (by norm_num : (125 : ℝ) < (19 : ℝ) ^ 2)
            (pow_lt_pow_left₀ h19 (by norm_num) (by norm_num)))
            (pow_lt_pow_left₀ hq1_2e1 (by positivity) (by norm_num)) (by positivity) (by positivity)
      _ = K (1 / 240) ^ 1625 := by rw [← pow_mul, ← pow_add, show 2 + 541 * 3 = 1625 by norm_num]

private theorem alpha_ge9_omega3_bound_dichotomy_lc53
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα9 : 9 ≤ P.α) (hω3 : omega P.index = 3) :
    (P.p : ℝ) ^ P.α < 2187 * K (1 / 6) ^ 12 ∨
    (P.p : ℝ) ^ P.α < K (1 / 240) ^ 149 ∨
    (radical P.index : ℝ) < K (1 / 240) ^ 1625 := by
  obtain ⟨_, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, _, _, hcop_s, _,
    hs_eq, _, hA_eq, hB_eq, hsA3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P (by omega)
  by_cases hsB1 : sB = 1
  · left
    obtain ⟨_, sB', _, y', _, hsB'_sf, _, _, _, _, hB'_eq, _, hsB1_imp, _⟩ :=
      opn_alpha_ge_five_sB_effective_abc_bound K hABC P (by omega)
    have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_pow (by norm_num), mul_zero] at hB'_eq; omega
    have hsB'_1 : sB' = 1 := by
      have hfac : sB'.factorization = sB.factorization := by
        ext r
        by_cases hr : r.Prime
        · have h1 : sB'.factorization r ≤ 1 := by
            by_contra h; exact hr.not_isUnit (hsB'_sf r (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization hsB'_sf.ne_zero).mpr (by omega)))
          have h2 : sB.factorization r ≤ 1 := by
            by_contra h; exact hr.not_isUnit (hsB_sf r (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization hsB_pos.ne').mpr (by omega)))
          have heq : sB' * y' ^ 2 = sB * y ^ 2 := Nat.mul_left_cancel (by decide : 0 < 2) (by linarith)
          have hEq := congrArg (fun t ↦ t.factorization r) heq
          rw [Nat.factorization_mul hsB'_sf.ne_zero (pow_ne_zero 2 hy'_pos.ne'), add_apply,
            Nat.factorization_mul hsB_pos.ne' (pow_ne_zero 2 hy_pos.ne'), add_apply,
            Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hEq
          omega
        · rw [Nat.factorization_eq_zero_of_not_prime sB' hr, Nat.factorization_eq_zero_of_not_prime sB hr]
      rw [← Nat.prod_factorization_pow_eq_self hsB'_sf.ne_zero, hfac, Nat.prod_factorization_pow_eq_self hsB_pos.ne', hsB1]
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) (by have := P.hα4; omega))
      (hsB1_imp hsB'_1).1
  · right
    obtain ⟨q₁, q₂, q₃, hq1, hq2, hq3, _, _, hq3_odd, _, h12, h23, hd_pf⟩ :=
      omega_three_sorted_primes_lc53 hodd P hω3
    have hF3 := sigma_prime_pow_supp_three_lc53 P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
      (hd_pf.trans triple_perm_123_lc53.2.1)
    have hF2 := sigma_prime_pow_supp_three_lc53 P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
      (hd_pf.trans triple_perm_123_lc53.1)
    rcases (by have := hF3.1; omega : 2 ≤ P.m.factorization q₃ ∨ P.m.factorization q₃ = 1) with he3_2 | he3_1
    · exact Or.inl (alpha_ge9_omega3_e3_ge2_lc53 hABC P hα9 hq1 hq2 hq3 h12 h23 hd_pf he3_2)
    · have hsub_s : P.s.primeFactors ⊆ {q₁, q₂, q₃} :=
        hd_pf ▸ Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'
      have hωs_ge2 : 2 ≤ omega P.s := by
        have h1 : 1 ≤ omega sA := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        have h2 : 1 ≤ omega sB := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        unfold omega at h1 h2 ⊢
        rw [hs_eq, Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne',
          Finset.card_union_of_disjoint hcop_s.disjoint_primeFactors]; omega
      have hωs_le3 : omega P.s ≤ 3 := by
        have := Finset.card_le_card hsub_s
        have hcard3 : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
        unfold omega; omega
      by_cases hbranch2 : omega P.s = 2 ∧ q₁ ∣ P.s
      · exact Or.inl (alpha_ge9_omega3_omega_s_two_q1_dvd_lc53 hABC hodd hperf P hα9 hq1 h12 h23 hd_pf
          hbranch2.1 hbranch2.2 hsA_pos hsB_pos hx_pos hy_pos hsA_sf hsB_sf hcop_s hs_eq hA_eq hB_eq hsA3 hsB1)
      · have hq23_s : q₂ ∣ P.s ∧ q₃ ∣ P.s := by
          rcases (by omega : omega P.s = 3 ∨ omega P.s = 2) with h3 | h2
          · have hpf_s : P.s.primeFactors = {q₁, q₂, q₃} :=
              Finset.eq_of_subset_of_card_le hsub_s (by
                have hc : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
                    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
                unfold omega at h3; omega)
            exact ⟨Nat.dvd_of_mem_primeFactors (by rw [hpf_s]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]),
              Nat.dvd_of_mem_primeFactors (by rw [hpf_s]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])⟩
          · have hnq1 : ¬ q₁ ∣ P.s := fun h ↦ hbranch2 ⟨h2, h⟩
            have hsub23 : P.s.primeFactors ⊆ {q₂, q₃} := fun r hr ↦ by
              have hm := hsub_s hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnq1
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hpf_s : P.s.primeFactors = {q₂, q₃} :=
              Finset.eq_of_subset_of_card_le hsub23 (by
                have hc : ({q₂, q₃} : Finset ℕ).card = 2 := by
                  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
                unfold omega at h2; omega)
            exact ⟨Nat.dvd_of_mem_primeFactors (by rw [hpf_s]; simp only [Finset.mem_insert, true_or]),
              Nat.dvd_of_mem_primeFactors (by rw [hpf_s]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])⟩
        rcases (by have := hF2.1; omega : 2 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 1) with he2_2 | he2_1
        · exact Or.inl (alpha_ge9_omega3_e3_one_e2_ge2_lc53 hABC hodd hperf P hα9 hq1 hq2 hq3 hq3_odd h12 h23 hd_pf
            hq23_s.2 he2_2 he3_1)
        · by_cases hzero : ¬ q₂ ∣ σ 1 (q₃ ^ 2) ∨ ¬ q₃ ∣ σ 1 (q₂ ^ 2)
          · exact Or.inl (alpha_ge9_omega3_e2_e3_one_zero_cross_lc53 hABC hodd hperf P hα9 hq1 hq2 hq3 hq3_odd
              h12 h23 hd_pf hq23_s.2 he2_1 he3_1 hzero)
          · push Not at hzero
            exact alpha_ge9_omega3_e2_e3_one_vieta_lc53 hABC P hα9 hq1 hq2 hq3 h12 h23 hd_pf
              hq23_s.1 hq23_s.2 he2_1 he3_1 hzero.1 hzero.2

/-- **[Block 2 — Master Closure of `9 ≤ P.α ∧ P.p ^ P.α < P.m ∧ ω(P.index) = 3` under `EffectiveABC` Alone]**
(0 `Poly`, 0 `JRB`, 0 `hTV`, anti-`IMP-12`):
Every odd perfect number with `9 ≤ P.α`, `P.p ^ P.α < P.m`, and `omega P.index = 3` is effectively
bounded `n < B(K)` under `EffectiveABCConjectureStmt K` alone. -/
theorem lock_c_alpha_ge_nine_omega_three_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → P.p ^ P.α < P.m → omega P.index = 3 → n < B := by
  set X : ℕ := max (Nat.ceil (2187 * K (1 / 6) ^ 12)) (Nat.ceil (K (1 / 240) ^ 149))
  set R : ℕ := Nat.ceil (K (1 / 240) ^ 1625)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  refine ⟨max (2 ^ (4 ^ (1 + 3 + Nat.log 9 X))) B_rad, fun n hodd hperf P hα9 _hp_lt hω3 ↦ ?_⟩
  have hω_le : omega P.index ≤ 3 := le_of_eq hω3
  rcases alpha_ge9_omega3_bound_dichotomy_lc53 K hABC hodd hperf P hα9 hω3 with h1 | h2 | h3
  · have hX : P.p ^ P.α < X := by
      have hr : ((P.p ^ P.α : ℕ) : ℝ) < (X : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_of_lt_of_le h1 (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _))
      exact_mod_cast hr
    exact lt_of_lt_of_le
      ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 3 X hω_le hX).2
      (le_max_left _ _)
  · have hX : P.p ^ P.α < X := by
      have hr : ((P.p ^ P.α : ℕ) : ℝ) < (X : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_of_lt_of_le h2 (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _))
      exact_mod_cast hr
    exact lt_of_lt_of_le
      ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 3 X hω_le hX).2
      (le_max_left _ _)
  · have hR_le : radical P.index ≤ R := by
      have hr : (radical P.index : ℝ) ≤ (R : ℝ) := le_trans h3.le (Nat.le_ceil _)
      exact_mod_cast hr
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hR_le) (le_max_right _ _)

/-! ### Block 3 — General-`k` (`ω(d) ≤ k`, `5 ≤ P.α`, Large `e_max`) Closure & Anti-Spoof Filter -/

private theorem general_k_arith_exponents_lc53 {k α m : ℕ} (hk : 1 ≤ k) (hα5 : 5 ≤ α) (hm : 1 ≤ m)
    (hmargin : k < (α - 2) * m) :
    let H := (k + 6) * (k + 1)
    let N := 2 * (k + 6) * (k + 1)
    let a := (N - 1) * α - (2 * N + 4)
    let b := k * (N + 1)
    let c := N * m - (k + 1)
    let d := N + 1
    k + 1 < N ∧ (α + 4) * (N + 1) ≤ 2 * N * (α + 1) ∧
    a = 2 * N * (α + 1) - (α + 4) * (N + 1) ∧
    d * b ≤ a * c ∧
    6 * H ^ 2 * α * m ≤ 5 * (k + 1) * (a * c - d * b) ∧
    5 * (k + 1) * (2 * N * c + N * b) < 6 * H ^ 2 * m * (4 * (k + 1) * (k + 2)) := by
  intro H N a b c d
  have hN_2H : N = 2 * H := by dsimp only [N, H]; ring
  have hH_ge : 14 ≤ H := by dsimp only [H]; nlinarith
  have hN_ge : 28 ≤ N := by omega
  have hk1_lt_N : k + 1 < N := by dsimp only [N]; nlinarith
  have h2N4_le : 2 * N + 4 ≤ (N - 1) * α := by
    zify [(by omega : 1 ≤ N)]; nlinarith
  have hsub1 : (α + 4) * (N + 1) ≤ 2 * N * (α + 1) := by nlinarith
  have heq_a : a = 2 * N * (α + 1) - (α + 4) * (N + 1) := by
    dsimp only [a]; zify [h2N4_le, hsub1, (by omega : 1 ≤ N)]; ring
  have hkm : k + 1 ≤ N * m := le_trans hk1_lt_N.le (Nat.le_mul_of_pos_right N hm)
  set G : ℕ := (α - 2) * m - k
  have hG1 : 1 ≤ G := by omega
  have hαm_ge : (k : ℤ) + 1 ≤ ((α : ℤ) - 2) * (m : ℤ) := by
    have : k + 1 ≤ (α - 2) * m := by omega
    zify [(by omega : 2 ≤ α)] at this; exact this
  have hZ_ac : (a : ℤ) * (c : ℤ) - (d : ℤ) * (b : ℤ) ≥ 2 * (H : ℤ) ^ 2 * (G : ℤ) := by
    have haZ : (a : ℤ) = (N : ℤ) * ((α : ℤ) - 2) - ((α : ℤ) + 4) := by
      dsimp only [a]; zify [h2N4_le, (by omega : 1 ≤ N)]; ring
    have hcZ : (c : ℤ) = (N : ℤ) * (m : ℤ) - ((k : ℤ) + 1) := by
      dsimp only [c]; zify [hkm]
    have hGZ : (G : ℤ) = ((α : ℤ) - 2) * (m : ℤ) - (k : ℤ) := by
      dsimp only [G]; zify [hmargin.le, (by omega : 2 ≤ α)]
    have hN_eq : (N : ℤ) = 2 * (H : ℤ) := by exact_mod_cast hN_2H
    have hH_eq : (H : ℤ) = ((k : ℤ) + 6) * ((k : ℤ) + 1) := by dsimp only [H]; push_cast; ring
    have h1 : ((α : ℤ) - 2) * (m : ℤ) ≤ ((k : ℤ) + 1) * (G : ℤ) := by
      nlinarith [hGZ, hαm_ge]
    have h2 : ((α : ℤ) - 2) * ((k : ℤ) + 1) + ((α : ℤ) + 4) * (m : ℤ) + 2 * (k : ℤ) ≤
        ((k : ℤ) + 6) * (((α : ℤ) - 2) * (m : ℤ)) := by
      have hα_m1 : ((α : ℤ) - 2) * ((k : ℤ) + 1) ≤ ((k : ℤ) + 1) * (((α : ℤ) - 2) * (m : ℤ)) := by
        nlinarith [show (1 : ℤ) ≤ m by exact_mod_cast hm, show (0 : ℤ) ≤ (α : ℤ) - 2 by omega]
      have hα_m2 : ((α : ℤ) + 4) * (m : ℤ) ≤ 3 * (((α : ℤ) - 2) * (m : ℤ)) := by
        nlinarith [show (5 : ℤ) ≤ α by exact_mod_cast hα5, show (0 : ℤ) ≤ m by omega]
      linarith
    have h3 : ((α : ℤ) - 2) * ((k : ℤ) + 1) + ((α : ℤ) + 4) * (m : ℤ) + 2 * (k : ℤ) ≤ (H : ℤ) * (G : ℤ) := by
      rw [hH_eq]
      calc ((α : ℤ) - 2) * ((k : ℤ) + 1) + ((α : ℤ) + 4) * (m : ℤ) + 2 * (k : ℤ)
          ≤ ((k : ℤ) + 6) * (((α : ℤ) - 2) * (m : ℤ)) := h2
        _ ≤ ((k : ℤ) + 6) * (((k : ℤ) + 1) * (G : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((k : ℤ) + 6) * ((k : ℤ) + 1) * (G : ℤ) := by ring
    have h4 : (0 : ℤ) ≤ ((α : ℤ) + 4) * ((k : ℤ) + 1) - (k : ℤ) := by nlinarith
    have hid : (a : ℤ) * (c : ℤ) - (d : ℤ) * (b : ℤ) =
        (N : ℤ) ^ 2 * (G : ℤ) -
          (N : ℤ) * (((α : ℤ) - 2) * ((k : ℤ) + 1) + ((α : ℤ) + 4) * (m : ℤ) + 2 * (k : ℤ)) +
          (((α : ℤ) + 4) * ((k : ℤ) + 1) - (k : ℤ)) := by
      rw [haZ, hcZ, hGZ]; dsimp only [b, d]; push_cast; ring
    rw [hid]
    have hmul3 : (N : ℤ) * (((α : ℤ) - 2) * ((k : ℤ) + 1) + ((α : ℤ) + 4) * (m : ℤ) + 2 * (k : ℤ)) ≤
        (N : ℤ) * ((H : ℤ) * (G : ℤ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hN2 : (N : ℤ) ^ 2 * (G : ℤ) - (N : ℤ) * ((H : ℤ) * (G : ℤ)) = 2 * (H : ℤ) ^ 2 * (G : ℤ) := by
      rw [hN_eq]; ring
    linarith
  have hdb_le : d * b ≤ a * c := by
    have : (0 : ℤ) ≤ (a : ℤ) * (c : ℤ) - (d : ℤ) * (b : ℤ) := le_trans (by positivity) hZ_ac
    omega
  have h5_le : 6 * H ^ 2 * α * m ≤ 5 * (k + 1) * (a * c - d * b) := by
    have h1 : 3 * α ≤ 5 * (α - 2) := by omega
    have h2 : (α - 2) * m ≤ (k + 1) * G := by
      have hZ : (((α - 2) * m : ℕ) : ℤ) ≤ (((k + 1) * G : ℕ) : ℤ) := by
        dsimp only [G]; zify [hmargin.le, (by omega : 2 ≤ α)]; nlinarith [hαm_ge]
      exact_mod_cast hZ
    have h3 : 2 * H ^ 2 * G ≤ a * c - d * b := by
      have hZ' : (2 * H ^ 2 * G : ℤ) ≤ ((a * c - d * b : ℕ) : ℤ) := by
        rw [Nat.cast_sub hdb_le]; push_cast at hZ_ac ⊢; exact hZ_ac
      exact_mod_cast hZ'
    calc 6 * H ^ 2 * α * m = 2 * H ^ 2 * ((3 * α) * m) := by ring
      _ ≤ 2 * H ^ 2 * ((5 * (α - 2)) * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m h1)
      _ = 5 * (2 * H ^ 2 * ((α - 2) * m)) := by ring
      _ ≤ 5 * (2 * H ^ 2 * ((k + 1) * G)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ h2)
      _ = 5 * (k + 1) * (2 * H ^ 2 * G) := by ring
      _ ≤ 5 * (k + 1) * (a * c - d * b) := Nat.mul_le_mul_left _ h3
  have hB_lt : 5 * (k + 1) * (2 * N * c + N * b) < 6 * H ^ 2 * m * (4 * (k + 1) * (k + 2)) := by
    have hB_strict : 2 * N * c + N * b < (k + 2) * N ^ 2 * m := by
      have hZ : ((2 * N * c + N * b : ℕ) : ℤ) < (((k + 2) * N ^ 2 * m : ℕ) : ℤ) := by
        have hcZ : (c : ℤ) = (N : ℤ) * (m : ℤ) - ((k : ℤ) + 1) := by dsimp only [c]; zify [hkm]
        have hbZ : (b : ℤ) = (k : ℤ) * ((N : ℤ) + 1) := by dsimp only [b]; push_cast; ring
        have hkm_le : (k : ℤ) * (N : ℤ) ^ 2 ≤ (k : ℤ) * (N : ℤ) ^ 2 * (m : ℤ) :=
          le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
        have hNk2 : (0 : ℤ) < (N : ℤ) * ((k : ℤ) + 2) := by positivity
        have hidL : ((2 * N * c + N * b : ℕ) : ℤ) =
            2 * (N : ℤ) ^ 2 * (m : ℤ) + (k : ℤ) * (N : ℤ) ^ 2 - (N : ℤ) * ((k : ℤ) + 2) := by
          push_cast; rw [hcZ, hbZ]; ring
        have hidR : (((k + 2) * N ^ 2 * m : ℕ) : ℤ) =
            2 * (N : ℤ) ^ 2 * (m : ℤ) + (k : ℤ) * (N : ℤ) ^ 2 * (m : ℤ) := by
          push_cast; ring
        rw [hidL, hidR]; linarith
      exact_mod_cast hZ
    have h4H2 : (k + 2) * N ^ 2 * m = 4 * H ^ 2 * m * (k + 2) := by rw [hN_2H]; ring
    calc 5 * (k + 1) * (2 * N * c + N * b)
        < 5 * (k + 1) * ((k + 2) * N ^ 2 * m) := Nat.mul_lt_mul_of_pos_left hB_strict (by positivity)
      _ = 20 * H ^ 2 * m * (k + 1) * (k + 2) := by rw [h4H2]; ring
      _ < 24 * H ^ 2 * m * (k + 1) * (k + 2) := by
          have : 0 < H ^ 2 * m * (k + 1) * (k + 2) := by positivity
          linarith
      _ = 6 * H ^ 2 * m * (4 * (k + 1) * (k + 2)) := by ring
  exact ⟨hk1_lt_N, hsub1, heq_a, hdb_le, h5_le, hB_lt⟩

private theorem general_k_large_emax_p_pow_bound_lc53
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) (hk : 1 ≤ k)
    {n : ℕ} (P : OddPerfectParams n) (q_max : ℕ)
    (hα5 : 5 ≤ P.α) (hω : omega P.index ≤ k)
    (hq_mem : q_max ∈ P.index.primeFactors)
    (hq_max : ∀ q ∈ P.index.primeFactors, q ≤ q_max)
    (he_lo : k + 1 ≤ 2 * P.m.factorization q_max)
    (hmargin : k < (P.α - 2) * (2 * P.m.factorization q_max - k)) :
    let N : ℕ := 2 * (k + 6) * (k + 1)
    let M : ℝ := max (K (1 / (N : ℝ))) 2
    (P.p : ℝ) ^ P.α < M ^ (4 * (k + 1) * (k + 2)) := by
  intro N M
  set H : ℕ := (k + 6) * (k + 1)
  have hN_eq : N = 2 * H := by dsimp only [N, H]; ring
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  have hN_pos : 0 < N := by rw [hN_eq]; omega
  have hM_gt1 : (1 : ℝ) < M := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
  have hKM : K (1 / (N : ℝ)) ≤ M := le_max_left _ _
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hN_pos))).1
  set e : ℕ := P.m.factorization q_max
  set m : ℕ := 2 * e - k
  have hm1 : 1 ≤ m := by omega
  have he1 : 1 ≤ e := by omega
  have hq_pr : q_max.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hexp := general_k_arith_exponents_lc53 hk hα5 hm1 hmargin
  dsimp only at hexp
  -- Step 1: Per-component *abc*(1/N) on `q_max`
  have hq_abc : (q_max : ℝ) ^ (N * m - (k + 1)) < M ^ N * (P.p : ℝ) ^ (N + 1) := by
    have hσ_pos : 0 < σ 1 (q_max ^ (2 * e)) := by
      rw [sigma_one_prime_pow hq_pr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hσ_dvd : σ 1 (q_max ^ (2 * e)) ∣ P.p ^ P.α * P.index := by
      have hm2 : q_max ^ (2 * e) * (ordCompl[q_max] P.m) ^ 2 = P.m ^ 2 := by
        rw [← mul_comm e 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
      rw [← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
        simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
        ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq_pr hm_pos.ne').pow _ _)]
      exact dvd_mul_right _ _
    set E := P.index.primeFactors.erase q_max
    set Rq := P.p * ∏ r ∈ E, r
    have hRq_pos : 0 < Rq :=
      Nat.mul_pos P.hp_prime.pos (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos)
    have hcop_qσ : Nat.Coprime q_max (σ 1 (q_max ^ (2 * e))) := coprime_prime_sigma_one_prime_pow hq_pr (2 * e)
    have hRq_le : Rq ≤ P.p * q_max ^ (k - 1) := by
      have hcard : E.card ≤ k - 1 := by
        dsimp only [E]; rw [Finset.card_erase_of_mem hq_mem]; unfold omega at hω; omega
      have hprod_le : ∏ r ∈ E, r ≤ q_max ^ (k - 1) := by
        calc ∏ r ∈ E, r ≤ ∏ _r ∈ E, q_max := Finset.prod_le_prod fun r hr ↦ hq_max r (Finset.mem_of_mem_erase hr)
          _ = q_max ^ E.card := Finset.prod_const q_max
          _ ≤ q_max ^ (k - 1) := Nat.pow_le_pow_right hq_pr.pos hcard
      exact Nat.mul_le_mul_left P.p hprod_le
    have hrad_q : radical (1 * ((q_max - 1) * σ 1 (q_max ^ (2 * e))) * q_max ^ (2 * e + 1)) ≤
        P.p * q_max ^ (k + 1) := by
      have hstep1 : radical (1 * ((q_max - 1) * σ 1 (q_max ^ (2 * e))) * q_max ^ (2 * e + 1)) ≤
          (q_max - 1) * q_max * Rq := by
        refine radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos (by have := hq_pr.two_le; omega) hq_pr.pos) hRq_pos) fun r hr ↦ ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd : r ∣ ((q_max - 1) * σ 1 (q_max ^ (2 * e))) * q_max ^ (2 * e + 1) := by
          simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
        rcases hrp.dvd_mul.mp hrd with h1 | hpow
        · rcases hrp.dvd_mul.mp h1 with hqm1 | hσ
          · exact dvd_trans hqm1 ⟨q_max * Rq, by ring⟩
          · have hr_ne : r ≠ q_max := fun h ↦ hq_pr.not_dvd_one (hcop_qσ.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hσ))
            have hr_Rq : r ∣ Rq := by
              rcases hrp.dvd_mul.mp (dvd_trans hσ hσ_dvd) with hrp' | hrd'
              · exact dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrp') _
              · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr
                  ⟨hr_ne, Nat.mem_primeFactors.mpr ⟨hrp, hrd', hd_pos.ne'⟩⟩)) _
            exact dvd_trans hr_Rq ⟨(q_max - 1) * q_max, by ring⟩
        · exact dvd_trans (hrp.dvd_of_dvd_pow hpow) ⟨(q_max - 1) * Rq, by ring⟩
      calc radical (1 * ((q_max - 1) * σ 1 (q_max ^ (2 * e))) * q_max ^ (2 * e + 1))
          ≤ (q_max - 1) * q_max * Rq := hstep1
        _ ≤ q_max * q_max * (P.p * q_max ^ (k - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right q_max (Nat.sub_le q_max 1)) hRq_le
        _ = P.p * (q_max ^ 2 * q_max ^ (k - 1)) := by ring
        _ = P.p * q_max ^ (k + 1) := by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]
    have habc_q := abc_nat_pow_of_rad_le_lc53 hABC hN_pos Nat.zero_lt_one
      (Nat.mul_pos (by have := hq_pr.two_le; omega) hσ_pos)
      (one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e)) (Nat.coprime_one_left _) hrad_q
    have hK_le : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
    have hexp_q : N * m - (k + 1) + (k + 1) * (N + 1) = (2 * e + 1) * N := by
      have hkm : k + 1 ≤ N * m := le_trans hexp.1.le (Nat.le_mul_of_pos_right N hm1)
      have hm_eq : m + k = 2 * e := by dsimp only [m]; omega
      zify [hkm]; have hmZ : (m : ℤ) + (k : ℤ) = 2 * (e : ℤ) := by exact_mod_cast hm_eq
      linear_combination (N : ℤ) * hmZ
    refine lt_of_mul_lt_mul_right (a := (q_max : ℝ) ^ ((k + 1) * (N + 1))) ?_ (by positivity)
    calc (q_max : ℝ) ^ (N * m - (k + 1)) * (q_max : ℝ) ^ ((k + 1) * (N + 1))
        = ((q_max ^ (2 * e + 1) : ℕ) : ℝ) ^ N := by rw [← pow_add, hexp_q, Nat.cast_pow, ← pow_mul]
      _ < K (1 / (N : ℝ)) ^ N * ((P.p * q_max ^ (k + 1) : ℕ) : ℝ) ^ (N + 1) := habc_q
      _ ≤ M ^ N * ((P.p * q_max ^ (k + 1) : ℕ) : ℝ) ^ (N + 1) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (M ^ N * (P.p : ℝ) ^ (N + 1)) * (q_max : ℝ) ^ ((k + 1) * (N + 1)) := by
          push_cast; rw [mul_pow, ← pow_mul]; ring
  -- Step 2: Euler-*abc*(1/N) on `P.p ^ (P.α + 1)` with `P.s ≤ q_max ^ k`
  have hp_abc : (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4)) < M ^ (2 * N) * (q_max : ℝ) ^ (k * (N + 1)) := by
    have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
      rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have hR_pos : 0 < (P.p - 1) * P.s * P.v * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) P.hs_pos) P.hv_pos) P.hp_prime.pos
    have hrad_e : radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) ≤
        (P.p - 1) * P.s * P.v * P.p := by
      refine rad_le_of_dvd_pow_lc53 (k := P.α + 1) hR_pos ?_
      have h2 : 2 * (P.p - 1) ∣ (P.p - 1) ^ (P.α + 1) := dvd_trans
        (by rw [sq]; exact Nat.mul_dvd_mul_right (by have := P.hp4; omega : 2 ∣ P.p - 1) (P.p - 1))
        (pow_dvd_pow _ (by omega))
      rw [mul_pow, mul_pow, mul_pow,
        show 1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) =
          (2 * (P.p - 1)) * P.s * P.v ^ 2 * P.p ^ (P.α + 1) by ring]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h2 (dvd_pow_self P.s (by omega)))
        (pow_dvd_pow P.v (by omega))) dvd_rfl
    have h1 : (P.p : ℝ) ^ (N * (P.α + 1)) < M ^ N * (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ (N + 1) := by
      have habc := abc_nat_pow_of_rad_le_lc53 hABC hN_pos Nat.zero_lt_one
        (Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2)))
        heq (Nat.coprime_one_left _) hrad_e
      have hK_le : K (1 / (N : ℝ)) ^ N ≤ M ^ N := pow_le_pow_left₀ hK_pos.le hKM N
      calc (P.p : ℝ) ^ (N * (P.α + 1)) = ((P.p ^ (P.α + 1) : ℕ) : ℝ) ^ N := by rw [Nat.cast_pow, ← pow_mul, mul_comm]
        _ < K (1 / (N : ℝ)) ^ N * (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ (N + 1) := habc
        _ ≤ M ^ N * (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ (N + 1) := mul_le_mul_of_nonneg_right hK_le (by positivity)
    have h2 : (((P.p - 1) * P.s * P.v * P.p : ℕ) : ℝ) ^ 2 < (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4) := by
      have hpsv : (P.p - 1) * P.s * P.v ^ 2 < P.p ^ (P.α + 1) := by
        have : 2 * ((P.p - 1) * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by linarith
        omega
      exact_mod_cast (calc ((P.p - 1) * P.s * P.v * P.p) ^ 2
          = ((P.p - 1) * P.s * P.v ^ 2 * (P.p - 1)) * (P.s * P.p ^ 2) := by ring
        _ < (P.p ^ (P.α + 1) * P.p) * (P.s * P.p ^ 2) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hpsv (by omega))
              (Nat.mul_pos P.hs_pos (pow_pos P.hp_prime.pos 2))
        _ = P.s * P.p ^ (P.α + 4) := by rw [show P.α + 4 = (P.α + 1) + 1 + 2 by omega, pow_add, pow_add, pow_one]; ring)
    have hp_s : (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4)) < M ^ (2 * N) * (P.s : ℝ) ^ (N + 1) := by
      have helim := elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hR_pos)
        (Nat.succ_pos N) (by decide) (by rw [show N * (P.α + 1) * 2 = 2 * N * (P.α + 1) by ring]; exact hexp.2.1) h1 h2
      rw [show N * (P.α + 1) * 2 = 2 * N * (P.α + 1) by ring, ← hexp.2.2.1, ← pow_mul, mul_comm N 2] at helim
      exact helim
    have hs_le_qk : P.s ≤ q_max ^ k := by
      have hsub : P.s.primeFactors ⊆ P.index.primeFactors := Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ hd_pos.ne'
      have hcard : P.s.primeFactors.card ≤ k := le_trans (Finset.card_le_card hsub) hω
      calc P.s = ∏ q ∈ P.s.primeFactors, q := (Nat.prod_primeFactors_of_squarefree P.hs_squarefree).symm
        _ ≤ ∏ _q ∈ P.s.primeFactors, q_max := Finset.prod_le_prod fun q hq ↦ hq_max q (hsub hq)
        _ = q_max ^ P.s.primeFactors.card := Finset.prod_const q_max
        _ ≤ q_max ^ k := Nat.pow_le_pow_right hq_pr.pos hcard
    calc (P.p : ℝ) ^ ((N - 1) * P.α - (2 * N + 4)) < M ^ (2 * N) * (P.s : ℝ) ^ (N + 1) := hp_s
      _ ≤ M ^ (2 * N) * ((q_max : ℝ) ^ k) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs_le_qk) _) (by positivity)
      _ = M ^ (2 * N) * (q_max : ℝ) ^ (k * (N + 1)) := by rw [← pow_mul]
  -- Step 3: Eliminate `q_max` and extract `p ^ α < M ^ (4 * (k + 1) * (k + 2))`
  set a := (N - 1) * P.α - (2 * N + 4)
  set b := k * (N + 1)
  set c := N * m - (k + 1)
  set d := N + 1
  have hc_pos : 0 < c := by
    have : k + 1 < N * m := lt_of_lt_of_le hexp.1 (Nat.le_mul_of_pos_right N hm1)
    omega
  have helim : (P.p : ℝ) ^ (a * c - d * b) < M ^ (2 * N * c + N * b) := by
    have h := elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hq_pr.pos)
      (by positivity) hc_pos hexp.2.2.2.1 hp_abc hq_abc
    rwa [← pow_mul, ← pow_mul, ← pow_add] at h
  have hpow5 := pow_lt_pow_left₀ helim (by positivity) (show 5 * (k + 1) ≠ 0 by omega)
  rw [← pow_mul, ← pow_mul, mul_comm (a * c - d * b), mul_comm (2 * N * c + N * b)] at hpow5
  refine lt_of_pow_lt_pow_left₀ (6 * H ^ 2 * m) (by positivity) ?_
  calc ((P.p : ℝ) ^ P.α) ^ (6 * H ^ 2 * m)
      = (P.p : ℝ) ^ (6 * H ^ 2 * P.α * m) := by rw [← pow_mul]; congr 1; ring
    _ ≤ (P.p : ℝ) ^ (5 * (k + 1) * (a * c - d * b)) :=
        pow_le_pow_right₀ (by exact_mod_cast P.hp_prime.one_le) hexp.2.2.2.2.1
    _ < M ^ (5 * (k + 1) * (2 * N * c + N * b)) := hpow5
    _ < M ^ (6 * H ^ 2 * m * (4 * (k + 1) * (k + 2))) := pow_lt_pow_right₀ hM_gt1 hexp.2.2.2.2.2
    _ = (M ^ (4 * (k + 1) * (k + 2))) ^ (6 * H ^ 2 * m) := by rw [← pow_mul, mul_comm]

/-- **[Block 3 — General-`k` (`ω(d) ≤ k`, `5 ≤ P.α`, Large `e_max`) Closure under `EffectiveABC` Alone]**
(0 `Poly`, 0 `JRB`, 0 `hTV`, anti-`IMP-12`):
For every `k ≥ 1`, odd perfect numbers with `5 ≤ P.α`, `P.p ^ P.α < P.m`, `omega P.index ≤ k`,
and largest index prime `q_max` satisfying `k + 1 ≤ 2 * v_{q_max}(m)` and
`k < (P.α - 2) * (2 * v_{q_max}(m) - k)` are effectively bounded `n < B(K, k)`. -/
theorem lock_c_alpha_ge_five_general_k_large_emax_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q_max : ℕ),
      5 ≤ P.α → P.p ^ P.α < P.m → omega P.index ≤ k →
      q_max ∈ P.index.primeFactors →
      (∀ q ∈ P.index.primeFactors, q ≤ q_max) →
      k + 1 ≤ 2 * P.m.factorization q_max →
      k < (P.α - 2) * (2 * P.m.factorization q_max - k) →
      n < B := by
  set N : ℕ := 2 * (k + 6) * (k + 1)
  set M : ℝ := max (K (1 / (N : ℝ))) 2
  set X : ℕ := Nat.ceil (M ^ (4 * (k + 1) * (k + 2)))
  refine ⟨2 ^ (4 ^ (1 + k + Nat.log 9 X)),
    fun n hodd hperf P q_max hα5 _hp_lt hω hq_mem hq_max he_lo hmargin ↦ ?_⟩
  have hbd := general_k_large_emax_p_pow_bound_lc53 K hABC k hk P q_max hα5 hω hq_mem hq_max he_lo hmargin
  have hX : P.p ^ P.α < X := by
    have hr : ((P.p ^ P.α : ℕ) : ℝ) < (X : ℝ) := by
      rw [Nat.cast_pow]; exact lt_of_lt_of_le hbd (Nat.le_ceil _)
    exact_mod_cast hr
  exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 k X hω hX).2

/-- **[Block 3 — Certified Anti-Spoof & Margin Filter (`100% ℕ/ℤ`)]**:
Certifies Descartes' spoof (`198585576189`, `¬ Nat.Prime 22021`, `¬ Nat.Perfect`), Voight's spoof
(`-127 + 1 < 0`), Ljunggren witness `8721 = 27 * 17 * 19`, U2d mod-4 witness `31 % 4 = 3`,
polynomial-vs-exponential domination `6 ^ 10 ≤ 5000 * 5 ^ 6`, and key positive margins for
`N = 96` (`8740 * 9 - 46259 = 32401`, `83 * 5 - 388 = 27`) and `N = 240`. -/
theorem descartes_and_voight_alpha_ge5_omega3_engine_filter :
    let N := (spoofValue descartesSpoof).natAbs
    IsSpoofPerfect descartesSpoof ∧
    N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    8721 = 27 * 17 * 19 ∧ 31 % 4 = 3 ∧ 6 ^ 10 ≤ 5000 * 5 ^ 6 ∧
    8740 * 9 - 46259 = 32401 ∧ 83 * 5 - 388 = 27 ∧
    56404 * 9 - 288467 = 219169 ∧ 2149 * 5 - 9640 = 1105 ∧
    1667 * 238 - 241 * 1553 = 22473 := by
  have hD := descartes_voight_alpha_mod16_filter
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  refine ⟨hD.1, hval, hD.2.2.2.1, hval ▸ hD.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
    by norm_num, by norm_num, k_pow_ten_le_lc53 6,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Strategy.Proofs
