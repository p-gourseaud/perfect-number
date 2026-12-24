module

public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.ResidualLocksTight

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCMinimalExceptionDim3
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCOmegaThreeEoFourComplete
import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
import Strategy.Proofs.LockCOmegaTwoDeep
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`P.α = 1`, `ω(d) = 3`, `e₀ = 3`, `q₀ = q_max`) — Tight Reductions & Unconditional Closures

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance` [`IMP-06`], zero warnings):

1. **`e0_three_q2_dvd_g_cyclotomic_gcd_obstruction`** & **`e0_three_q2_dvd_g_prime_exp_kills_a2`**
   (pure `ℕ`, zero `abc`): whenever `q₂ ∣ g` and `q₂ ∣ σ(q₁^(2e₁))`, `q₂ % 7 = 1`, `1 ≤ b₁`, and
   `1 < gcd(2 e₁ + 1, 7 b₁)`, forcing `a₂ = 0` whenever `(2 e₁ + 1).Prime ∧ 2 e₁ + 1 ≠ 7`.
2. **`e0_three_q2_dvd_g_e2_three_closed`** (`EffectiveABC` alone): complete Mod-7 closure of
   `e₂ = 3 ∧ q₂ ∣ g`.
3. **`e0_three_a0_add_b0_ne_two_closed`** (`EffectiveABC` alone): complete closure of
   `a₀ ≠ 1 ∨ b₀ ≠ 1` (covering `a₀ + b₀ ≠ 2`, `(2, 0)`, `(0, 2)`) for ALL `g ≥ 1`.
4. **`lock_c_omega_three_e0_three_qmax_q2_ndvd_g_unconditional_closed`** (`EffectiveABC` alone):
   100% unconditional closure of `¬ (q₂ ∣ g)` with zero side conditions.
5. **`e0_three_q2_dvd_g_e2_four_closed`** (`EffectiveABC` alone): complete closure of
   `e₂ = 4 ∧ q₂ ∣ g` via `ZMod q₂` order-7 forcing (`e₁ = 3`), LTE (`q₁ = 7`), and swapped
   `e0_three_q2_not_dvd_g_sharp_abc` at `N = 192`.
6. **`lock_c_omega_three_e0_three_qmax_master_reduction_abc`**: master reduction leaving only
   `q₂ ∣ g ∧ q₂ % 7 = 1 ∧ e₂ ∈ {1, 2} ∧ a₀ = 1 ∧ b₀ = 1 ∧ 1 ≤ b₁ ∧ (1 ≤ a₂ → 1 < gcd(2e₁ + 1, 7b₁))`.
7. **`descartesSpoof_lockC_e0_three_qmax_filter`**: pure `ℕ` anti-*spoof* filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_qmt`) -/

private theorem m_pos_qmt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_qmt {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_qmt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_qmt {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
  exact odd_of_dvd_odd_qmt hodd hd_dvd_n

private theorem prime_ge3_of_mem_index_qmt {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqo : Odd q := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq)
  rcases hqo with ⟨k, hk⟩
  have := hqp.two_le
  omega

private theorem prime_mem_m_of_mem_index_qmt {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_qmt P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_qmt P).ne').mp hqm⟩

private theorem radical_pos_qmt (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem radical_le_of_prime_dvd_qmt {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    exact Nat.prod_primeFactors_dvd M
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem abc_nat_pow_qmt (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_qmt (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow := pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']; push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem pow_lt_sigma_qmt {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_lt_two_mul_pow_qmt {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h1 := geom_sum_lt_two_mul_pow (t := q) hq.two_le k
  rwa [← sigma_one_prime_pow hq] at h1

private theorem sigma_prime_pow_mod_self_qmt {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) % q = 1 := by
  have h1 : σ 1 (q ^ k) = 1 + q * ∑ i ∈ Finset.range k, q ^ i := by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ pow_succ' q i
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]

private theorem geom_sum_mul_split_qmt (x a b : ℕ) :
    ∑ s ∈ Finset.range (a * b), x ^ s =
      (∑ j ∈ Finset.range b, (x ^ a) ^ j) * ∑ r ∈ Finset.range a, x ^ r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, add_mul, ih]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add, ← pow_mul]

private theorem rad_eq_prod_qmt {n q₁ q₂ q₀ : ℕ} (P : OddPerfectParams n)
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀) (hpf_d : P.index.primeFactors = {q₁, q₂, q₀}) :
    radical P.index = q₁ * q₂ * q₀ := by
  unfold radical
  rw [hpf_d,
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.prod_singleton, mul_assoc]

private theorem rad_lt_q0_cube_qmt {n q₁ q₂ q₀ : ℕ} (P : OddPerfectParams n)
    (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀) (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀_pos : 0 < q₀) :
    radical P.index < q₀ ^ 3 := by
  rw [rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d]
  have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
  calc q₁ * q₂ * q₀ < q₀ * q₀ * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_pos
    _ = q₀ ^ 3 := by ring

private theorem e0_three_elim_g_pow_qmt
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (N : ℕ) (hN21 : 21 ≤ N) :
    (q₀ : ℝ) ^ (N - 20) <
      (max (K (1 / (N : ℝ))) 1) ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
  set M : ℝ := max (K (1 / (N : ℝ))) 1
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hR'_eq : radical P.index / q₀ = q₁ * q₂ := by
    rw [rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d, Nat.mul_div_cancel _ hq₀_p.pos]
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd
    (1 / (N : ℝ)) hε_pos
  dsimp only at hu
  rw [hR'_eq, he3] at hu
  have huM : (q₀ : ℝ) ^ 14 <
      M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
    have hu1 : (q₀ : ℝ) ^ 14 <
        K (1 / (N : ℝ)) ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
          (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) := by
      simpa only [show 4 * 3 + 2 = 14 by decide, show 2 * 3 + 7 = 13 by decide,
        show 4 * 3 + 8 = 20 by decide, Nat.cast_ofNat] using hu
    exact lt_of_lt_of_le hu1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le (le_max_left _ _) 3) (by positivity))
      (by positivity))
  have hpowN := pow_lt_pow_left₀ huM (by positivity) hN_pos.ne'
  have hL : ((q₀ : ℝ) ^ 14) ^ N = (q₀ : ℝ) ^ (N - 20) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
  have hq12_rpow : (((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ)))) ^ N =
      ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1)) := by
    rw [← Real.rpow_natCast (((q₁ * q₂ : ℕ) : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (3 + 3 * (1 / (N : ℝ))) * (N : ℝ) = ((3 * (N + 1) : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hq0_rpow : ((q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le]
    have hexp : ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ))) * (N : ℝ) = ((13 * N + 20 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hR : (M ^ 3 * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 + 3 * (1 / (N : ℝ))) *
        (q₀ : ℝ) ^ ((13 : ℝ) + (20 : ℝ) * (1 / (N : ℝ)))) ^ N =
      (M ^ (3 * N) * ((q₁ * q₂ : ℕ) : ℝ) ^ (3 * (N + 1))) * (q₀ : ℝ) ^ (13 * N + 20) := by
    rw [mul_pow, mul_pow, ← pow_mul, hq12_rpow, hq0_rpow]
  rw [hL, hR] at hpowN
  exact lt_of_mul_lt_mul_right hpowN (by positivity)

private theorem e0_three_rad_bound_of_q12_le_qmt
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} {C : ℝ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hC : ((q₁ * q₂ : ℕ) : ℝ) ≤ C) :
    (radical P.index : ℝ) < ((max (K (1 / 21)) 1) ^ 63 * C ^ 66) ^ 3 := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have h21 := e0_three_elim_g_pow_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 21
    (by decide)
  rw [show ((21 : ℕ) : ℝ) = 21 by norm_num, show 21 - 20 = 1 by decide, pow_one] at h21
  have hq0_lt : (q₀ : ℝ) < (max (K (1 / 21)) 1) ^ 63 * C ^ 66 :=
    lt_of_lt_of_le h21 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hC 66) (by positivity))
  have hrad_lt : radical P.index < q₀ ^ 3 := rad_lt_q0_cube_qmt P hq₁₂ hq₂₀ hpf_d hq₀_p.pos
  calc (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt
    _ < ((max (K (1 / 21)) 1) ^ 63 * C ^ 66) ^ 3 :=
        pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg _) (by decide)

private theorem q2_dvd_g_mod7_order7_and_b1_pos_qmt
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀) :
    (q₂ = 7 ∨ q₂ % 7 = 1) ∧
    (q₂ ≠ 7 → q₂ % 7 = 1 ∧
      orderOf (q₀ : ZMod q₂) = 7 ∧
      1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁) := by
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have : Fact q₂.Prime := ⟨hq₂_p⟩
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hq2_dvd_σ0 : q₂ ∣ σ 1 (q₀ ^ 6) := by
    have h := dvd_trans hq2_dvd_g hstruct.2.2.2.2.2.2.1
    rwa [he3] at h
  have hq0_pow7 : (q₀ : ZMod q₂) ^ 7 = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
    have hcast := congrArg (Nat.cast (R := ZMod q₂)) hgeom
    push_cast at hcast
    have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq2_dvd_σ0
    rw [hz, mul_zero, add_zero] at hcast
    exact hcast.symm
  have hne7_imp : q₂ ≠ 7 → q₂ % 7 = 1 ∧ orderOf (q₀ : ZMod q₂) = 7 ∧
      1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ := by
    intro hne7
    have hq0_ne1 : (q₀ : ZMod q₂) ≠ 1 := by
      intro h1
      have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₂) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq2_dvd_σ0
      rw [sigma_one_prime_pow hq₀_p, Nat.cast_sum] at hz
      simp only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at hz
      have hd7 : q₂ ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q₂).mp hz
      exact hne7 ((Nat.prime_dvd_prime_iff_eq hq₂_p (by decide : Nat.Prime 7)).mp hd7)
    have hord7 : orderOf (q₀ : ZMod q₂) = 7 := by
      have hd := orderOf_dvd_of_pow_eq_one hq0_pow7
      have hne1 : orderOf (q₀ : ZMod q₂) ≠ 1 := fun h1 ↦
        hq0_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₀ : ZMod q₂))
      exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hd).resolve_left hne1
    have hq0_ne0 : (q₀ : ZMod q₂) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 7 ≠ 0)] at hq0_pow7
      exact zero_ne_one hq0_pow7
    have h7_dvd_sub : 7 ∣ q₂ - 1 := hord7 ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq0_ne0)
    have hmod7 : q₂ % 7 = 1 := by
      rcases h7_dvd_sub with ⟨k, hk⟩
      have hq2_ge2 : 2 ≤ q₂ := hq₂_p.two_le
      have h1 : q₂ = 7 * k + 1 := by omega
      rw [h1, Nat.mul_add_mod]
    have hb1_pos : 1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ := by
      have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
        hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
      dsimp only at hmir
      set e₂ := P.m.factorization q₂
      set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
      set b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
      by_contra h0
      have hb1_0 : b₁ = 0 := by omega
      have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₀ ^ b₀ := by
        have h := hmir.2.2.1; rw [hb1_0, pow_zero, one_mul] at h; exact h
      have he₂_pos : 1 ≤ e₂ := (prime_mem_m_of_mem_index_qmt P hq₂_d).2
      have hb0_pos : 1 ≤ b₀ := by
        by_contra hb0z
        have hb0_0 : b₀ = 0 := by omega
        rw [hb0_0, pow_zero] at hσ2_eq
        have hlt := pow_lt_sigma_qmt hq₂_p (by omega : 1 ≤ 2 * e₂)
        have h1 := Nat.one_le_pow (2 * e₂) q₂ hq₂_p.pos
        omega
      have hb0_le6 : b₀ ≤ 6 := by
        have hσ2_dvd_d : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := by
          obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
          have heq : q₀ = q₀' := hrest.1 q₀ hq₀ hp_dvd
          rw [← heq] at hrest
          exact hrest.2.2.2.1 q₂ (prime_mem_m_of_mem_index_qmt P hq₂_d).1 hq₂₀.ne
        have hσ2_dvd_m2 : σ 1 (q₂ ^ (2 * e₂)) ∣ P.m ^ 2 :=
          dvd_trans hσ2_dvd_d ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
        have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) :=
          lt_trans (pow_pos hq₂_p.pos _) (pow_lt_sigma_qmt hq₂_p (by omega))
        have hle := (Nat.factorization_le_iff_dvd hσ2_pos.ne' (pow_ne_zero 2 (m_pos_qmt P).ne')).mpr
          hσ2_dvd_m2 q₀
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he3] at hle
        exact hle
      have hq0_pow_b0 : (q₀ : ZMod q₂) ^ b₀ = 1 := by
        have h1 : q₀ ^ b₀ % q₂ = 1 % q₂ := by
          rw [← hσ2_eq, sigma_prime_pow_mod_self_qmt hq₂_p, Nat.mod_eq_of_lt hq₂_p.one_lt]
        have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₂).mpr h1
        simpa only [Nat.cast_pow, Nat.cast_one] using h2
      have h7_dvd_b0 : 7 ∣ b₀ := hord7 ▸ orderOf_dvd_of_pow_eq_one hq0_pow_b0
      have := Nat.le_of_dvd hb0_pos h7_dvd_b0
      omega
    exact ⟨hmod7, hord7, hb1_pos⟩
  refine ⟨?_, hne7_imp⟩
  by_cases h7 : q₂ = 7
  · exact Or.inl h7
  · exact Or.inr (hne7_imp h7).1

/-! ### Block 1 — Cyclotomic GCD Obstruction (`100% ℕ`, zero `abc`) -/

/-- **[Block 1 — Thm 1: Pure-`ℕ` Cyclotomic GCD Obstruction (`q₂ ∣ g ∧ q₂ ∣ σ(q₁^(2e₁))`)]**:
When `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `e₀ = 3`, `P.p ∣ σ(q₀^6)`,
`q₂ ∣ eulerGeneratorCofactor P q₀`, and `q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))`:
- `q₂ = 7 ∨ q₂ % 7 = 1` (in fact `q₂ % 7 = 1`, since `3^3 ≡ 5^3 ≡ -1 [MOD 7]` prevents `q₂ = 7`);
- `1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁`;
- `1 < Nat.gcd (2 * P.m.factorization q₁ + 1) (7 * (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁)`. -/
theorem e0_three_q2_dvd_g_cyclotomic_gcd_obstruction
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀)
    (hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))) :
    (q₂ = 7 ∨ q₂ % 7 = 1) ∧
    q₂ % 7 = 1 ∧
    1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
    1 < Nat.gcd (2 * P.m.factorization q₁ + 1)
      (7 * (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁) := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_qmt hodd P hq₁_d
  have hq₁_odd : Odd q₁ := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
  have : Fact q₂.Prime := ⟨hq₂_p⟩
  -- First show `(q₁ : ZMod q₂) ^ (2 * e₁ + 1) = 1`.
  have hq1_pow_e1 : (q₁ : ZMod q₂) ^ (2 * e₁ + 1) = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
    have hcast := congrArg (Nat.cast (R := ZMod q₂)) hgeom
    push_cast at hcast
    have hz : ((σ 1 (q₁ ^ (2 * e₁)) : ℕ) : ZMod q₂) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hq2_dvd_σ1
    rw [hz, mul_zero, add_zero] at hcast
    exact hcast.symm
  -- Show `q₂ ≠ 7`: if `q₂ = 7`, then `q₁ ∈ {3, 5}`, so `q₁ ^ 3 = -1` in `ZMod 7`,
  -- contradicting `(q₁ ^ (2 * e₁ + 1)) ^ 3 = 1`.
  have hq2_ne7 : q₂ ≠ 7 := by
    have h7facts : ((3 : ℕ) : ZMod 7) ^ 3 = -1 ∧ ((5 : ℕ) : ZMod 7) ^ 3 = -1 ∧
        (1 : ZMod 7) ≠ -1 := ⟨by decide, by decide, by decide⟩
    intro h7
    subst h7
    have hq1_35 : q₁ = 3 ∨ q₁ = 5 := by
      rcases hq₁_odd with ⟨k, hk⟩
      omega
    have hcube : (q₁ : ZMod 7) ^ 3 = -1 := by
      rcases hq1_35 with rfl | rfl
      · exact h7facts.1
      · exact h7facts.2.1
    have hpow3 : ((q₁ : ZMod 7) ^ (2 * e₁ + 1)) ^ 3 = 1 := by rw [hq1_pow_e1, one_pow]
    have hneg : ((q₁ : ZMod 7) ^ (2 * e₁ + 1)) ^ 3 = -1 := by
      rw [← pow_mul, mul_comm (2 * e₁ + 1) 3, pow_mul, hcube]
      exact Odd.neg_one_pow ⟨e₁, rfl⟩
    rw [hpow3] at hneg
    exact h7facts.2.2 hneg
  obtain ⟨hmod_or, hne7_spec⟩ :=
    q2_dvd_g_mod7_order7_and_b1_pos_qmt hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g
  obtain ⟨hmod7, hord7, hb1_pos⟩ := hne7_spec hq2_ne7
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
  dsimp only at hmir
  have hq0_pow7 : (q₀ : ZMod q₂) ^ 7 = 1 := by
    rw [← hord7]; exact pow_orderOf_eq_one _
  have hσ2_mod1 : (q₁ : ZMod q₂) ^ b₁ * (q₀ : ZMod q₂) ^ b₀ = 1 := by
    have h1 : q₁ ^ b₁ * q₀ ^ b₀ % q₂ = 1 % q₂ := by
      rw [← hmir.2.2.1, sigma_prime_pow_mod_self_qmt hq₂_p, Nat.mod_eq_of_lt hq₂_p.one_lt]
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₂).mpr h1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using h2
  have hq1_pow_7b1 : (q₁ : ZMod q₂) ^ (7 * b₁) = 1 := by
    have h7 := congrArg (· ^ 7) hσ2_mod1
    rw [mul_pow, ← pow_mul (q₁ : ZMod q₂), ← pow_mul (q₀ : ZMod q₂), mul_comm b₀ 7,
      pow_mul (q₀ : ZMod q₂), hq0_pow7, one_pow, mul_one, one_pow, mul_comm b₁ 7] at h7
    exact h7
  have hq1_ne1 : (q₁ : ZMod q₂) ≠ 1 := by
    intro h1
    have hmod := (ZMod.natCast_eq_natCast_iff' q₁ 1 q₂).mp (by simpa only [Nat.cast_one] using h1)
    rw [Nat.mod_eq_of_lt hq₁₂, Nat.mod_eq_of_lt hq₂_p.one_lt] at hmod
    omega
  have hord_dvd1 : orderOf (q₁ : ZMod q₂) ∣ 2 * e₁ + 1 := orderOf_dvd_of_pow_eq_one hq1_pow_e1
  have hord_dvd2 : orderOf (q₁ : ZMod q₂) ∣ 7 * b₁ := orderOf_dvd_of_pow_eq_one hq1_pow_7b1
  have hord_dvd_gcd : orderOf (q₁ : ZMod q₂) ∣ Nat.gcd (2 * e₁ + 1) (7 * b₁) :=
    Nat.dvd_gcd hord_dvd1 hord_dvd2
  have hord_pos : 0 < orderOf (q₁ : ZMod q₂) :=
    Nat.pos_of_dvd_of_pos hord_dvd1 (by omega)
  have hord_ne1 : orderOf (q₁ : ZMod q₂) ≠ 1 := fun h1 ↦
    hq1_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₁ : ZMod q₂))
  have hgcd_pos : 0 < Nat.gcd (2 * e₁ + 1) (7 * b₁) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  have hord_le : orderOf (q₁ : ZMod q₂) ≤ Nat.gcd (2 * e₁ + 1) (7 * b₁) :=
    Nat.le_of_dvd hgcd_pos hord_dvd_gcd
  exact ⟨hmod_or, hmod7, hb1_pos, by omega⟩

/-- **[Block 1 — Cor: Prime Exponent `2 * e₁ + 1 ≠ 7` Unconditionally Kills `a₂` (`100% ℕ`)]**:
Whenever `q₂ ∣ eulerGeneratorCofactor P q₀`, `(2 * e₁ + 1).Prime`, and `2 * e₁ + 1 ≠ 7`
(in particular `e₁ ∈ {1, 2, 5, 6, 8, ...}`), we unconditionally have
`(σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0`. -/
theorem e0_three_q2_dvd_g_prime_exp_kills_a2
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀)
    (hprime : (2 * P.m.factorization q₁ + 1).Prime)
    (hne7 : 2 * P.m.factorization q₁ + 1 ≠ 7) :
    (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  by_contra ha2_ne0
  have he₁_pos : 1 ≤ e₁ := (prime_mem_m_of_mem_index_qmt P hq₁_d).2
  have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) :=
    lt_trans (pow_pos hq₁_p.pos _) (pow_lt_sigma_qmt hq₁_p (by omega))
  have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) :=
    (hq₂_p.dvd_iff_one_le_factorization hσ1_pos.ne').mpr (by omega)
  obtain ⟨_, _, hb1_pos, hgcd_gt1⟩ :=
    e0_three_q2_dvd_g_cyclotomic_gcd_obstruction hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3
      hq2_dvd_g hq2_dvd_σ1
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
  dsimp only at hmir
  have hb1_le : b₁ ≤ 2 * e₁ := by
    have h := hmir.2.2.2.1
    change (eulerGeneratorCofactor P q₀).factorization q₁ + b₁ ≤ 2 * e₁ at h
    omega
  have hb1_pos' : 1 ≤ b₁ := hb1_pos
  have hgcd_gt1' : 1 < Nat.gcd (2 * e₁ + 1) (7 * b₁) := hgcd_gt1
  have hgcd_eq : Nat.gcd (2 * e₁ + 1) (7 * b₁) = 2 * e₁ + 1 :=
    (hprime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ _)).resolve_left (by omega)
  have hdvd_7b1 : 2 * e₁ + 1 ∣ 7 * b₁ := hgcd_eq ▸ Nat.gcd_dvd_right _ _
  have hcop7 : Nat.Coprime (2 * e₁ + 1) 7 :=
    (Nat.coprime_primes hprime (by decide : Nat.Prime 7)).mpr hne7
  have hdvd_b1 : 2 * e₁ + 1 ∣ b₁ := hcop7.dvd_of_dvd_mul_left hdvd_7b1
  have := Nat.le_of_dvd hb1_pos' hdvd_b1
  omega

/-! ### Block 2 — Mod-7 Nuclear Closure of `e₂ = 3 ∧ q₂ ∣ g` (`EffectiveABC` Alone) -/

private theorem e0_three_q2_dvd_g_e2_three_rad_qmt
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : P.m.factorization q₀ = 3)
    (hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀)
    (he2_3 : P.m.factorization q₂ = 3) :
    (radical P.index : ℝ) <
      max (((max (K (1 / 21)) 1) ^ 63 * (35 : ℝ) ^ 66) ^ 3)
        (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29)
          ((max (K (1 / 48)) 1) ^ 864 * (7 : ℝ) ^ 1029)) := by
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₂_ge3 : 3 ≤ q₂ := prime_ge3_of_mem_index_qmt hodd P hq₂_d
  by_cases hq2_7 : q₂ = 7
  · have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 35 := by
      have hq1_le5 : q₁ ≤ 5 := by
        have hodd1 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
        rcases hodd1 with ⟨k, hk⟩; omega
      have hnat : q₁ * q₂ ≤ 35 := by rw [hq2_7]; omega
      exact_mod_cast hnat
    exact lt_of_lt_of_le
      (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
      (le_max_left _ _)
  · obtain ⟨_, hne7_spec⟩ :=
      q2_dvd_g_mod7_order7_and_b1_pos_qmt hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g
    obtain ⟨hmod7, _, _⟩ := hne7_spec hq2_7
    have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
      hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
    dsimp only at hmir
    set b₁ := (σ 1 (q₂ ^ 6)).factorization q₁
    set b₀ := (σ 1 (q₂ ^ 6)).factorization q₀
    have hσ2_eq : σ 1 (q₂ ^ 6) = q₁ ^ b₁ * q₀ ^ b₀ := by
      have h := hmir.2.2.1; rwa [he2_3] at h
    have h7_dvd_σ2 : 7 ∣ σ 1 (q₂ ^ 6) := by
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
      have hq2_z : (q₂ : ZMod 7) = 1 := by
        have h1 : q₂ % 7 = 1 % 7 := by rw [hmod7]
        exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₂ 1 7).mpr h1
      rw [sigma_one_prime_pow hq₂_p, Nat.cast_sum]
      simp only [Nat.cast_pow, hq2_z, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ZMod.natCast_self]
    have h7_lt_q2 : 7 < q₂ := by
      have hq2_ge2 : 2 ≤ q₂ := hq₂_p.two_le
      omega
    have hq1_eq7 : q₁ = 7 := by
      rw [hσ2_eq] at h7_dvd_σ2
      rcases (by decide : Nat.Prime 7).dvd_mul.mp h7_dvd_σ2 with h1 | h0
      · exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq₁_p).mp
          ((by decide : Nat.Prime 7).dvd_of_dvd_pow h1)).symm
      · exfalso
        have h0eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq₀_p).mp
          ((by decide : Nat.Prime 7).dvd_of_dvd_pow h0)
        omega
    have hb1_eq1 : b₁ = 1 := by
      have hσ2_pos : 0 < σ 1 (q₂ ^ 6) :=
        lt_trans (pow_pos hq₂_p.pos 6) (pow_lt_sigma_qmt hq₂_p (by decide))
      have hge1 : 1 ≤ b₁ := by
        dsimp only [b₁]; rw [hq1_eq7]
        exact ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization hσ2_pos.ne').mp h7_dvd_σ2
      have hlt2 : b₁ < 2 := by
        by_contra h2
        have h49 : 49 ∣ σ 1 (q₂ ^ 6) := by
          rw [hσ2_eq, hq1_eq7]
          exact dvd_mul_of_dvd_left (dvd_trans (by decide : 49 ∣ 7 ^ 2)
            (Nat.pow_dvd_pow 7 (by omega))) _
        rw [sigma_one_prime_pow hq₂_p] at h49
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h49
        exact not_49_dvd_phi7_pure_nat q₂ (by convert h49 using 1; ring)
      omega
    by_cases hb0_2 : 2 ≤ b₀
    · have hm := master_sigma_max_val_ge_two_abc K hABC hq₂_p hq₁_p hq₀_p hq₂_ge3 hq₂₀
        (lt_trans hq₁₂ hq₂₀) (by decide : 1 ≤ 3) hb0_2 hσ2_eq
      have hrad_eq : radical P.index = q₂ * q₁ * q₀ := by
        rw [rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d]; ring
      rw [hrad_eq]
      exact lt_of_lt_of_le hm.1 (le_max_of_le_right (le_max_left _ _))
    · have hb0_eq1 : b₀ = 1 := by
        by_contra hne
        have hb0_0 : b₀ = 0 := by omega
        rw [hb1_eq1, hb0_0, hq1_eq7, pow_one, pow_zero, mul_one] at hσ2_eq
        have hlt := pow_lt_sigma_qmt hq₂_p (by decide : 1 ≤ 6)
        have hge : 7 ^ 6 ≤ q₂ ^ 6 := Nat.pow_le_pow_left h7_lt_q2.le 6
        omega
      rw [hb1_eq1, hb0_eq1, hq1_eq7, pow_one, pow_one] at hσ2_eq
      have hq2_6_lt : q₂ ^ 6 < 7 * q₀ := hσ2_eq ▸ pow_lt_sigma_qmt hq₂_p (by decide)
      set M₄₈ : ℝ := max (K (1 / 48)) 1
      have h48 := e0_three_elim_g_pow_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 48
        (by decide)
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hq1_eq7] at h48
      have hpow6 := pow_lt_pow_left₀ h48 (by positivity) (by decide : 6 ≠ 0)
      have hq2_6r : (q₂ : ℝ) ^ 6 < 7 * (q₀ : ℝ) := by exact_mod_cast hq2_6_lt
      have hq0_21 : (q₀ : ℝ) ^ 21 < M₄₈ ^ 864 * (7 : ℝ) ^ 1029 := by
        have hcomb : (q₀ : ℝ) ^ 21 * (q₀ : ℝ) ^ 147 <
            (M₄₈ ^ 864 * (7 : ℝ) ^ 1029) * (q₀ : ℝ) ^ 147 := by
          calc (q₀ : ℝ) ^ 21 * (q₀ : ℝ) ^ 147 = ((q₀ : ℝ) ^ (48 - 20)) ^ 6 := by
                rw [← pow_add, ← pow_mul]
            _ < (M₄₈ ^ (3 * 48) * ((7 * q₂ : ℕ) : ℝ) ^ (3 * (48 + 1))) ^ 6 := hpow6
            _ = M₄₈ ^ 864 * (7 : ℝ) ^ 882 * ((q₂ : ℝ) ^ 6) ^ 147 := by
                rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
                  ← pow_mul, ← pow_mul, show 3 * 48 * 6 = 864 by decide,
                  show 3 * (48 + 1) * 6 = 882 by decide, ← mul_assoc]
            _ < M₄₈ ^ 864 * (7 : ℝ) ^ 882 * (7 * (q₀ : ℝ)) ^ 147 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_6r (by positivity) (by decide))
                  (by positivity)
            _ = (M₄₈ ^ 864 * (7 : ℝ) ^ 1029) * (q₀ : ℝ) ^ 147 := by
                rw [mul_pow, ← mul_assoc, mul_assoc (M₄₈ ^ 864), ← pow_add]
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hrad_lt : radical P.index < q₀ ^ 3 := rad_lt_q0_cube_qmt P hq₁₂ hq₂₀ hpf_d hq₀_p.pos
      have hq0_3 : (q₀ : ℝ) ^ 3 < M₄₈ ^ 864 * (7 : ℝ) ^ 1029 :=
        lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)) hq0_21
      exact lt_of_lt_of_le (lt_trans (by exact_mod_cast hrad_lt) hq0_3)
        (le_max_of_le_right (le_max_right _ _))

/-- **[Block 2 — Thm 2: Complete Mod-7 Closure of `e₀ = 3, e₂ = 3, q₂ ∣ g` (`EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone, every odd perfect number with `P.α = 1`,
`P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `e₀ = 3`, `P.p ∣ σ(q₀^6)`,
`q₂ ∣ eulerGeneratorCofactor P q₀`, and `P.m.factorization q₂ = 3` is explicitly bounded (`n < B`). -/
theorem e0_three_q2_dvd_g_e2_three_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        q₂ ∣ eulerGeneratorCofactor P q₀ →
        P.m.factorization q₂ = 3 →
        n < B := by
  let B_rad : ℝ :=
    max (((max (K (1 / 21)) 1) ^ 63 * (35 : ℝ) ^ 66) ^ 3)
      (max ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29)
        ((max (K (1 / 48)) 1) ^ 864 * (7 : ℝ) ^ 1029))
  obtain ⟨R, hR⟩ := exists_nat_gt B_rad
  obtain ⟨B, hB⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  refine ⟨B, fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g he2_3 ↦ ?_⟩
  have hrad := e0_three_q2_dvd_g_e2_three_rad_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
    hq₀ hp_dvd he3 hq2_dvd_g he2_3
  exact hB n hodd hperf P (Nat.cast_lt.mp (lt_trans hrad hR)).le

/-! ### Block 3 — Complete Closure of `a₀ ≠ 1 ∨ b₀ ≠ 1` (All `g ≥ 1`, `EffectiveABC` Alone) -/

/-- **[Block 3 — Thm 3: Complete Closure of `a₀ ≠ 1 ∨ b₀ ≠ 1` (`a₀ + b₀ ≠ 2`, ALL `g ≥ 1`)]**:
Under `EffectiveABCConjectureStmt K` alone, closes every odd perfect number with `P.α = 1`,
`P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `e₀ = 3`, `P.p ∣ σ(q₀^6)`, and
`(σ 1 (q₁ ^ (2 * e₁))).factorization q₀ ≠ 1 ∨ (σ 1 (q₂ ^ (2 * e₂))).factorization q₀ ≠ 1`
(covering `b₀ = 0`, `(a₀, b₀) = (0, 1)`, `2 ≤ a₀`, and `2 ≤ b₀` uniformly for all `g ≥ 1`). -/
theorem e0_three_a0_add_b0_ne_two_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        ((σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ ≠ 1 ∨
         (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ ≠ 1) →
        n < B := by
  set M₂₁ : ℝ := max (K (1 / 21)) 1
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  let B_rad : ℝ :=
    max ((9 ^ 21 : ℝ) * M₂₄ ^ 29)
      (max (M₄₈₀ ^ 56)
        (max ((M₂₁ ^ 63 * (M₂₄ ^ 9) ^ 66) ^ 3)
          ((M₂₁ ^ 63 * (960799 : ℝ) ^ 66) ^ 3)))
  obtain ⟨R, hR⟩ := exists_nat_gt B_rad
  obtain ⟨B_rad_n, hB_rad_n⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  obtain ⟨B_ndvd, hB_ndvd⟩ := lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed K hABC
  refine ⟨max B_rad_n B_ndvd,
    fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hne ↦ ?_⟩
  have hfrom_rad : (radical P.index : ℝ) < B_rad → n < max B_rad_n B_ndvd := fun hr ↦
    lt_of_lt_of_le (hB_rad_n n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR)).le) (le_max_left _ _)
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_index_qmt hodd P hq₁_d
  have hq₂_ge3 : 3 ≤ q₂ := prime_ge3_of_mem_index_qmt hodd P hq₂_d
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_qmt P hq₁_d).2
  have he₂_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_qmt P hq₂_d).2
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
  set b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
  set a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
  dsimp only at hmir
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ := hmir.2.1
  have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ := hmir.2.2.1
  have ha0b0_pos : 1 ≤ a₀ + b₀ := hmir.2.2.2.2.2.1
  by_cases ha0_2 : 2 ≤ a₀
  · have hm := master_sigma_max_val_ge_two_abc K hABC hq₁_p hq₂_p hq₀_p hq₁_ge3
      (lt_trans hq₁₂ hq₂₀) hq₂₀ he₁_pos ha0_2 hσ1_eq
    rw [← rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d] at hm
    exact hfrom_rad (lt_of_lt_of_le hm.1 (le_max_left _ _))
  · by_cases hb0_2 : 2 ≤ b₀
    · have hm := master_sigma_max_val_ge_two_abc K hABC hq₂_p hq₁_p hq₀_p hq₂_ge3
        hq₂₀ (lt_trans hq₁₂ hq₂₀) he₂_pos hb0_2 hσ2_eq
      have hrad_eq : radical P.index = q₂ * q₁ * q₀ := by
        rw [rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d]; ring
      rw [← hrad_eq] at hm
      exact hfrom_rad (lt_of_lt_of_le hm.1 (le_max_left _ _))
    · have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
      by_cases hb0_0 : b₀ = 0
      · -- Subcase `b₀ = 0`: `σ(q₂^(2e₂)) = q₁^b₁` with `3 ≤ b₁` ⇒ Nagell–Ljunggren *abc*!
        rw [hb0_0, pow_zero, mul_one] at hσ2_eq
        have hb1_ge3 : 3 ≤ b₁ := by
          by_contra hlt
          have h1 : q₁ ^ b₁ ≤ q₁ ^ 2 := Nat.pow_le_pow_right hq₁_p.pos (by omega)
          have h2 : q₁ ^ 2 < q₂ ^ 2 := Nat.pow_lt_pow_left hq₁₂ (by decide)
          have h3 : q₂ ^ 2 ≤ q₂ ^ (2 * e₂) := Nat.pow_le_pow_right hq₂_p.pos (by omega)
          have h4 : q₂ ^ (2 * e₂) < σ 1 (q₂ ^ (2 * e₂)) := pow_lt_sigma_qmt hq₂_p (by omega)
          omega
        have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hq₂_p hq₂_ge3 hq₁_p hq₁_ge3
          he₂_pos hb1_ge3 hσ2_eq).2
        have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ M₂₄ ^ 9 := by
          rw [mul_comm q₁ q₂]
          exact le_trans hnl.le (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 9)
        exact hfrom_rad (lt_of_lt_of_le
          (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      · -- Remaining subcase: `a₀ = 0 ∧ b₀ = 1`!
        have ha0_0 : a₀ = 0 := by omega
        have hb0_1 : b₀ = 1 := by omega
        rw [ha0_0, pow_zero, mul_one] at hσ1_eq
        rw [hb0_1, pow_one] at hσ2_eq
        by_cases he2_5 : 5 ≤ e₂
        · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
            hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).1 he2_5
          exact hfrom_rad (lt_of_lt_of_le href.2 (le_max_of_le_right (le_max_left _ _)))
        · have he2_le4 : e₂ ≤ 4 := by omega
          by_cases ha2_ge3 : 3 ≤ a₂
          · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hq₁_p hq₁_ge3 hq₂_p hq₂_ge3
              he₁_pos ha2_ge3 hσ1_eq).2
            have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ M₂₄ ^ 9 :=
              le_trans hnl.le (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 9)
            exact hfrom_rad (lt_of_lt_of_le
              (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
              (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          · by_cases ha2_2 : a₂ = 2
            · -- `σ(q₁^(2e₁)) = q₂^2`: Ljunggren forces `q₁ = 3, q₂ = 11`!
              rw [ha2_2] at hσ1_eq
              have hq1_3 : q₁ = 3 := by
                by_contra hne3
                have hq1_ge5 : 5 ≤ q₁ := by
                  have hodd1 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
                  rcases hodd1 with ⟨k, hk⟩; omega
                exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq₁_p hq1_ge5 ⟨e₁, rfl⟩
                  (by omega) (by simpa only [Nat.add_sub_cancel] using hσ1_eq)
              rw [hq1_3] at hσ1_eq
              rcases sq_sigma_three_pow_even_iff.mp hσ1_eq with ⟨h0, _⟩ | ⟨_, hq2_11⟩
              · omega
              · have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 960799 := by
                  have : q₁ * q₂ ≤ 960799 := by rw [hq1_3, hq2_11]; decide
                  exact_mod_cast this
                exact hfrom_rad (lt_of_lt_of_le
                  (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
                  (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
            · -- `a₂ = 1`: `σ(q₁^(2e₁)) = q₂` ⇒ `q₂ ≡ 1 [MOD q₁]` ⇒ pure-`ℕ` LTE `q₁ ^ b₁ ∣ 2 * e₂ + 1 ≤ 9`!
              have ha2_1 : a₂ = 1 := by
                by_contra hne1
                have ha2_0 : a₂ = 0 := by omega
                rw [ha2_0, pow_zero] at hσ1_eq
                have hlt := pow_lt_sigma_qmt hq₁_p (by omega : 1 ≤ 2 * e₁)
                have h1 := Nat.one_le_pow (2 * e₁) q₁ hq₁_p.pos
                omega
              rw [ha2_1, pow_one] at hσ1_eq
              have hq2_mod1 : q₂ ≡ 1 [MOD q₁] := by
                rw [Nat.ModEq, ← hσ1_eq, sigma_prime_pow_mod_self_qmt hq₁_p,
                  Nat.mod_eq_of_lt hq₁_p.one_lt]
              have hlte := (odd_prime_geom_sum_factorization_eq_of_mod_eq_one hq₁_p hq₁_ge3
                hq2_mod1 (by omega : 1 ≤ 2 * e₂ + 1)).2
              rw [← sigma_one_prime_pow hq₂_p] at hlte
              have hq1_b1_dvd : q₁ ^ b₁ ∣ 2 * e₂ + 1 := hlte
              have hq1_b1_le9 : q₁ ^ b₁ ≤ 9 :=
                le_trans (Nat.le_of_dvd (by omega) hq1_b1_dvd) (by omega)
              by_cases hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀
              · -- `q₂ ∣ g`: Theorem 1 forces `1 ≤ b₁` and `1 < gcd(2e₁ + 1, 7 b₁)` ⇒ `7 ∣ 2e₁ + 1` ⇒ `q₂ ≤ 137257`!
                have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) := hσ1_eq ▸ dvd_rfl
                obtain ⟨_, _, hb1_pos, hgcd_gt1⟩ :=
                  e0_three_q2_dvd_g_cyclotomic_gcd_obstruction hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                    hq₀ hp_dvd he3 hq2_dvd_g hq2_dvd_σ1
                have hb1_pos' : 1 ≤ b₁ := hb1_pos
                have hgcd_gt1' : 1 < Nat.gcd (2 * e₁ + 1) (7 * b₁) := hgcd_gt1
                have hb1_le2 : b₁ ≤ 2 := by
                  by_contra h3
                  have h1 : 27 ≤ q₁ ^ b₁ :=
                    le_trans (by decide : 27 ≤ 3 ^ 3)
                      (le_trans (Nat.pow_le_pow_left hq₁_ge3 3)
                        (Nat.pow_le_pow_right hq₁_p.pos (by omega)))
                  omega
                have hq1_le7 : q₁ ≤ 7 := by
                  have h1 : q₁ ≤ q₁ ^ b₁ := Nat.le_self_pow (by omega) q₁
                  have hodd1 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
                  have hne9 : q₁ ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hq₁_p)
                  rcases hodd1 with ⟨k, hk⟩; omega
                have h7_dvd_e1 : 7 ∣ 2 * e₁ + 1 := by
                  set d := Nat.gcd (2 * e₁ + 1) (7 * b₁)
                  have hd_odd : Odd d := odd_of_dvd_odd_qmt ⟨e₁, rfl⟩ (Nat.gcd_dvd_left _ _)
                  have hd_dvd_7b : d ∣ 7 * b₁ := Nat.gcd_dvd_right _ _
                  have hd_dvd_7 : d ∣ 7 := by
                    rcases (by omega : b₁ = 1 ∨ b₁ = 2) with hb1 | hb1
                    · simpa only [hb1, mul_one] using hd_dvd_7b
                    · rw [hb1, mul_comm] at hd_dvd_7b
                      have hcop2 : Nat.Coprime d 2 := by
                        rcases hd_odd with ⟨t, ht⟩
                        exact (Nat.coprime_two_right.mpr ⟨t, ht⟩)
                      exact hcop2.dvd_of_dvd_mul_left hd_dvd_7b
                  have hd_eq7 : d = 7 :=
                    ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd d hd_dvd_7).resolve_left (by omega)
                  exact hd_eq7 ▸ Nat.gcd_dvd_left _ _
                rcases h7_dvd_e1 with ⟨k, hk⟩
                have hphi7_dvd : ∑ r ∈ Finset.range 7, q₁ ^ r ∣ q₂ := by
                  rw [← hσ1_eq, sigma_one_prime_pow hq₁_p, hk, geom_sum_mul_split_qmt q₁ 7 k]
                  exact dvd_mul_left _ _
                have hphi7_gt1 : 1 < ∑ r ∈ Finset.range 7, q₁ ^ r := by
                  have hle : 1 + q₁ ≤ ∑ r ∈ Finset.range 7, q₁ ^ r := by
                    rw [show ∑ r ∈ Finset.range 7, q₁ ^ r =
                        1 + q₁ + q₁ ^ 2 + q₁ ^ 3 + q₁ ^ 4 + q₁ ^ 5 + q₁ ^ 6 by
                      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring]
                    omega
                  omega
                have hq2_eq_phi7 : q₂ = ∑ r ∈ Finset.range 7, q₁ ^ r :=
                  ((hq₂_p.eq_one_or_self_of_dvd _ hphi7_dvd).resolve_left (by omega)).symm
                have hq2_le : q₂ ≤ 137257 := by
                  rw [hq2_eq_phi7]
                  have hsum_le : ∑ r ∈ Finset.range 7, q₁ ^ r ≤ ∑ r ∈ Finset.range 7, 7 ^ r :=
                    Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left hq1_le7 r
                  have hval : ∑ r ∈ Finset.range 7, 7 ^ r = 137257 := by decide
                  omega
                have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 960799 := by
                  have hnat : q₁ * q₂ ≤ 960799 := by
                    calc q₁ * q₂ ≤ 7 * 137257 := Nat.mul_le_mul hq1_le7 hq2_le
                      _ = 960799 := by decide
                  exact_mod_cast hnat
                exact hfrom_rad (lt_of_lt_of_le
                  (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
                  (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
              · -- `¬ q₂ ∣ g`: discharge immediately via `lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed`!
                have hcond : q₂ ^ 2 < 2 * q₀ ∨ (e₂ = 1 ∧ (σ 1 (q₂ ^ 2)).factorization q₁ ≤ 2) := by
                  by_cases he2_1 : e₂ = 1
                  · right
                    refine ⟨he2_1, ?_⟩
                    rw [he2_1] at hq1_b1_dvd
                    have hle3 : q₁ ^ b₁ ≤ 3 := Nat.le_of_dvd (by decide) hq1_b1_dvd
                    have hb1_le1 : b₁ ≤ 1 := by
                      by_contra h2
                      have : 9 ≤ q₁ ^ b₁ :=
                        le_trans (by decide : 9 ≤ 3 ^ 2)
                          (le_trans (Nat.pow_le_pow_left hq₁_ge3 2)
                            (Nat.pow_le_pow_right hq₁_p.pos (by omega)))
                      omega
                    dsimp only [b₁] at hb1_le1
                    rw [he2_1, mul_one] at hb1_le1
                    omega
                  · left
                    have he2_ge2 : 2 ≤ e₂ := by omega
                    have hq2_ge5 : 5 ≤ q₂ := by
                      have hodd2 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₂_d)
                      rcases hodd2 with ⟨k, hk⟩; omega
                    have hq2_4_lt : q₂ ^ 4 < 9 * q₀ := by
                      have h1 : q₂ ^ 4 ≤ q₂ ^ (2 * e₂) := Nat.pow_le_pow_right hq₂_p.pos (by omega)
                      have h2 : q₂ ^ (2 * e₂) < q₁ ^ b₁ * q₀ := hσ2_eq ▸ pow_lt_sigma_qmt hq₂_p (by omega)
                      have h3 : q₁ ^ b₁ * q₀ ≤ 9 * q₀ := Nat.mul_le_mul_right q₀ hq1_b1_le9
                      omega
                    have hmul : 9 * q₂ ^ 2 < 9 * (2 * q₀) := by
                      have h25 : 25 ≤ q₂ ^ 2 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hq2_ge5 2)
                      calc 9 * q₂ ^ 2 < 50 * q₂ ^ 2 := by nlinarith
                        _ = 2 * (25 * q₂ ^ 2) := by ring
                        _ ≤ 2 * (q₂ ^ 2 * q₂ ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h25)
                        _ = 2 * q₂ ^ 4 := by ring
                        _ < 2 * (9 * q₀) := Nat.mul_lt_mul_of_pos_left hq2_4_lt (by decide)
                        _ = 9 * (2 * q₀) := by ring
                    exact Nat.lt_of_mul_lt_mul_left hmul
                exact lt_of_lt_of_le
                  (hB_ndvd n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g hcond)
                  (le_max_right _ _)

/-! ### Block 4 — Unconditional Closure of `¬ q₂ ∣ g` (`EffectiveABC` Alone, Zero Side Conditions) -/

/-- **[Block 4 — Thm 4: 100% Unconditional Closure of `e₀ = 3, q₀ = q_max, ¬ q₂ ∣ g`]**
Removes the side condition `q₂ ^ 2 < 2 * q₀ ∨ (e₂ = 1 ∧ b₁ ≤ 2)` from
`lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed` under `EffectiveABCConjectureStmt K` alone. -/
theorem lock_c_omega_three_e0_three_qmax_q2_ndvd_g_unconditional_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        ¬ q₂ ∣ eulerGeneratorCofactor P q₀ →
        n < B := by
  set M₂₁ : ℝ := max (K (1 / 21)) 1
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₉₆ : ℝ := max (K (1 / 96)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  let B_rad : ℝ :=
    max (M₉₆ ^ 36)
      (max (M₉₆ ^ 13)
        (max (M₄₈₀ ^ 56)
          ((M₂₁ ^ 63 * (M₂₄ ^ 2) ^ 66) ^ 3)))
  obtain ⟨R, hR⟩ := exists_nat_gt B_rad
  obtain ⟨B_rad_n, hB_rad_n⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  obtain ⟨B_ndvd, hB_ndvd⟩ := lock_c_omega_three_e0_three_qmax_q2_ndvd_g_closed K hABC
  obtain ⟨B_a0b0, hB_a0b0⟩ := e0_three_a0_add_b0_ne_two_closed K hABC
  refine ⟨max B_rad_n (max B_ndvd B_a0b0),
    fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g ↦ ?_⟩
  have hfrom_rad : (radical P.index : ℝ) < B_rad → n < max B_rad_n (max B_ndvd B_a0b0) := fun hr ↦
    lt_of_lt_of_le (hB_rad_n n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR)).le) (le_max_left _ _)
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₂_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_qmt P hq₂_d).2
  set g := eulerGeneratorCofactor P q₀
  set e₁ := P.m.factorization q₁
  set e₂ := P.m.factorization q₂
  set a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
  set b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
  set b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hg_dvd_σ0 : g ∣ σ 1 (q₀ ^ 6) := by have h := hstruct.2.2.2.2.2.2.1; rwa [he3] at h
  by_cases hg1 : g = 1
  · exact hfrom_rad (lt_of_lt_of_le
      (alpha_one_omega_three_e0_three_g1_complete_abc K hABC n hodd hperf P hα1
        q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg1).2 (le_max_left _ _))
  · have hq1_dvd_g : q₁ ∣ g := by
      obtain ⟨r, hr_p, hr_g⟩ := Nat.exists_prime_and_dvd hg1
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_qmt P).ne'⟩
      rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
      rcases hr_d with rfl | rfl | rfl
      · exact hr_g
      · exact absurd hr_g hndvd_g
      · exact absurd (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g dvd_rfl) hq₀_p.not_dvd_one
    by_cases hq1_7 : q₁ = 7
    · have hg7 : g = 7 := by
        have hpf_g : g.primeFactors = {7} := by
          ext r; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
          constructor
          · rintro ⟨hr_p, hr_g, _⟩
            have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hg_dvd_d, (index_pos_qmt P).ne'⟩
            rw [hpf_d] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
            rcases hr_d with rfl | rfl | rfl
            · exact hq1_7
            · exact absurd hr_g hndvd_g
            · exact absurd (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_g dvd_rfl) hq₀_p.not_dvd_one
          · rintro rfl; exact ⟨by decide, hq1_7 ▸ hq1_dvd_g, hg_pos.ne'⟩
        have hg_self : g = 7 ^ g.factorization 7 := by
          have h := Nat.prod_factorization_pow_eq_self hg_pos.ne'
          rw [Finsupp.prod, Nat.support_factorization, hpf_g, Finset.prod_singleton] at h
          exact h.symm
        have hndvd49 : ¬ 49 ∣ g := fun h49 ↦ by
          have h49_σ : 49 ∣ σ 1 (q₀ ^ 6) := dvd_trans h49 hg_dvd_σ0
          rw [sigma_one_prime_pow hq₀_p] at h49_σ
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h49_σ
          exact not_49_dvd_phi7_pure_nat q₀ (by convert h49_σ using 1; ring)
        have hge1 : 1 ≤ g.factorization 7 :=
          ((by decide : Nat.Prime 7).dvd_iff_one_le_factorization hg_pos.ne').mp (hq1_7 ▸ hq1_dvd_g)
        have hlt2 : g.factorization 7 < 2 := by
          by_contra h2
          apply hndvd49
          rw [hg_self]
          exact dvd_trans (by decide : 49 ∣ 7 ^ 2) (Nat.pow_dvd_pow 7 (by omega))
        rw [hg_self, show g.factorization 7 = 1 by omega, pow_one]
      exact hfrom_rad (lt_of_lt_of_le
        (alpha_one_omega_three_e0_three_g7_complete_abc K hABC n hodd hperf P hα1
          q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hg7).2 (le_max_of_le_right (le_max_left _ _)))
    · by_cases ha0b0_ne : a₀ ≠ 1 ∨ b₀ ≠ 1
      · exact lt_of_lt_of_le
          (hB_a0b0 n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 ha0b0_ne)
          (le_max_of_le_right (le_max_right _ _))
      · have ha0_1 : a₀ = 1 := by omega
        have hb0_1 : b₀ = 1 := by omega
        have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
          hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
        dsimp only at hmir
        have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ := by
          have h := hmir.2.1
          change σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ at h
          rw [ha0_1, pow_one] at h; exact h
        have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ := by
          have h := hmir.2.2.1
          change σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ at h
          rw [hb0_1, pow_one] at h; exact h
        by_cases he2_5 : 5 ≤ e₂
        · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
            hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).1 he2_5
          exact hfrom_rad (lt_of_lt_of_le href.2
            (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
        · by_cases he2_3 : e₂ = 3
          · by_cases hq2_sq : q₂ ^ 2 < 2 * q₀
            · exact lt_of_lt_of_le
                (hB_ndvd n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (Or.inl hq2_sq))
                (le_max_of_le_right (le_max_left _ _))
            · -- `e₂ = 3` and `2 * q₀ ≤ q₂ ^ 2` ⇒ `q₀ < q₂ ^ 2` ⇒ *abc* on `σ(q₂^6)` at `N = 24` gives `q₂ < M₂₄`!
              have hq0_lt_q22 : q₀ < q₂ ^ 2 := by have := hq₀_p.pos; omega
              rw [he2_3] at hσ2_eq
              have hσ2_pos : 0 < σ 1 (q₂ ^ 6) :=
                lt_trans (pow_pos hq₂_p.pos 6) (pow_lt_sigma_qmt hq₂_p (by decide))
              have hrad_q2 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 6)) * q₂ ^ 7) ≤ q₂ ^ 5 := by
                have hM_pos : 0 < (q₂ - 1) * q₂ * q₁ * q₀ :=
                  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₂_p.two_le; omega) hq₂_p.pos) hq₁_p.pos) hq₀_p.pos
                have h1 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 6)) * q₂ ^ 7) ≤ (q₂ - 1) * q₂ * q₁ * q₀ := by
                  refine radical_le_of_prime_dvd_qmt hM_pos fun r hr hd ↦ ?_
                  rw [one_mul] at hd
                  rcases hr.dvd_mul.mp hd with h1 | hq7
                  · rcases hr.dvd_mul.mp h1 with hqm1 | hrσ
                    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 q₂) q₁) q₀
                    · rw [hσ2_eq] at hrσ
                      rcases hr.dvd_mul.mp hrσ with h1' | h0'
                      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h1') _) q₀
                      · exact dvd_mul_of_dvd_right h0' _
                  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq7) _) q₁) q₀
                have h2 : (q₂ - 1) * q₂ * q₁ * q₀ ≤ q₂ ^ 5 := by
                  calc (q₂ - 1) * q₂ * q₁ * q₀ ≤ q₂ * q₂ * q₂ * q₂ ^ 2 :=
                        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right q₂ (Nat.sub_le q₂ 1)) hq₁₂.le) hq0_lt_q22.le
                    _ = q₂ ^ 5 := by ring
                exact le_trans h1 h2
              have habc := abc_nat_pow_qmt K hABC 24 Nat.one_pos
                (Nat.mul_pos (by have := hq₂_p.two_le; omega) hσ2_pos)
                (one_add_pred_mul_sigma_one_prime_pow hq₂_p 6) (Nat.coprime_one_left _) hrad_q2 (by decide)
              rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
              have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
              have hq2_43 : (q₂ : ℝ) ^ 43 < M₂₄ ^ 43 := by
                have hcomb : (q₂ : ℝ) ^ 43 * (q₂ : ℝ) ^ 125 < M₂₄ ^ 43 * (q₂ : ℝ) ^ 125 := by
                  calc (q₂ : ℝ) ^ 43 * (q₂ : ℝ) ^ 125 = ((q₂ ^ 7 : ℕ) : ℝ) ^ 24 := by push_cast; ring
                    _ < K (1 / 24) ^ 24 * ((q₂ ^ 5 : ℕ) : ℝ) ^ 25 := habc
                    _ ≤ M₂₄ ^ 24 * (q₂ : ℝ) ^ 125 := by
                        rw [Nat.cast_pow, ← pow_mul]
                        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 24) (by positivity)
                    _ ≤ M₂₄ ^ 43 * (q₂ : ℝ) ^ 125 :=
                        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) (by decide)) (by positivity)
                exact lt_of_mul_lt_mul_right hcomb (by positivity)
              have hq2_lt : (q₂ : ℝ) < M₂₄ := lt_of_pow_lt_pow_left₀ 43 (by positivity) hq2_43
              have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ M₂₄ ^ 2 := by
                have h1 : ((q₁ * q₂ : ℕ) : ℝ) ≤ (q₂ : ℝ) ^ 2 := by
                  have : q₁ * q₂ ≤ q₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₂ hq₁₂.le
                  exact_mod_cast this
                exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hq2_lt.le 2)
              exact hfrom_rad (lt_of_lt_of_le
                (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
                (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
          · -- `e₂ ∈ {1, 2, 4}`: `Nat.Coprime (2 * e₂ + 1) 7` and `a₀ = 1` force `b₁ = 0`, hence `q₂ ^ 2 < 2 * q₀`!
            have hcop7 : Nat.Coprime (2 * e₂ + 1) 7 := by
              rcases (by omega : e₂ = 1 ∨ e₂ = 2 ∨ e₂ = 4) with h | h | h <;> (rw [h]; decide)
            have hb1_0 : b₁ = 0 := by
              by_contra hb1_ne
              have : Fact q₁.Prime := ⟨hq₁_p⟩
              have hq1_phi7 : q₁ ∣ σ 1 (q₀ ^ 6) := dvd_trans hq1_dvd_g hg_dvd_σ0
              have hq0_pow7 : (q₀ : ZMod q₁) ^ 7 = 1 := by
                have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p 6
                have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
                push_cast at hcast
                have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₁) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
                rw [hz, mul_zero, add_zero] at hcast; exact hcast.symm
              have hq0_ne1 : (q₀ : ZMod q₁) ≠ 1 := by
                intro h1
                have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₁) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hq1_phi7
                rw [sigma_one_prime_pow hq₀_p, Nat.cast_sum] at hz
                simp only [Nat.cast_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
                  nsmul_eq_mul, mul_one] at hz
                exact hq1_7 ((Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp
                  ((ZMod.natCast_eq_zero_iff 7 q₁).mp hz))
              have hord7 : orderOf (q₀ : ZMod q₁) = 7 := by
                have hd := orderOf_dvd_of_pow_eq_one hq0_pow7
                have hne1 : orderOf (q₀ : ZMod q₁) ≠ 1 := fun h1 ↦
                  hq0_ne1 (by simpa [h1] using pow_orderOf_eq_one (q₀ : ZMod q₁))
                exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hd).resolve_left hne1
              have hq2_pow : (q₂ : ZMod q₁) ^ (2 * e₂ + 1) = 1 := by
                have hq1_dvd_σ2 : q₁ ∣ σ 1 (q₂ ^ (2 * e₂)) :=
                  hσ2_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self q₁ hb1_ne) q₀
                have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₂_p (2 * e₂)
                have hcast := congrArg (Nat.cast (R := ZMod q₁)) hgeom
                push_cast at hcast
                have hz : ((σ 1 (q₂ ^ (2 * e₂)) : ℕ) : ZMod q₁) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_σ2
                rw [hz, mul_zero, add_zero] at hcast; exact hcast.symm
              have hmod1 : (q₂ : ZMod q₁) ^ a₂ * (q₀ : ZMod q₁) = 1 := by
                have h1 : q₂ ^ a₂ * q₀ % q₁ = 1 % q₁ := by
                  rw [← hσ1_eq, sigma_prime_pow_mod_self_qmt hq₁_p, Nat.mod_eq_of_lt hq₁_p.one_lt]
                have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₁).mpr h1
                simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using h2
              have hq0_pow : (q₀ : ZMod q₁) ^ (2 * e₂ + 1) = 1 := by
                have hm := congrArg (· ^ (2 * e₂ + 1)) hmod1
                rw [mul_pow, ← pow_mul (q₂ : ZMod q₁), mul_comm a₂ (2 * e₂ + 1),
                  pow_mul (q₂ : ZMod q₁), hq2_pow, one_pow, one_mul, one_pow] at hm
                exact hm
              have h7_dvd : 7 ∣ 2 * e₂ + 1 := hord7 ▸ orderOf_dvd_of_pow_eq_one hq0_pow
              exact (by decide : ¬ 7 ∣ 1) (hcop7.gcd_eq_one ▸ Nat.dvd_gcd h7_dvd dvd_rfl)
            rw [hb1_0, pow_zero, one_mul] at hσ2_eq
            have hq2_sq : q₂ ^ 2 < 2 * q₀ := by
              have h1 : q₂ ^ 2 ≤ q₂ ^ (2 * e₂) := Nat.pow_le_pow_right hq₂_p.pos (by omega)
              have h2 : q₂ ^ (2 * e₂) < q₀ := hσ2_eq ▸ pow_lt_sigma_qmt hq₂_p (by omega)
              omega
            exact lt_of_lt_of_le
              (hB_ndvd n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hndvd_g (Or.inl hq2_sq))
              (le_max_of_le_right (le_max_left _ _))

/-! ### Block 5 — Complete Closure of `e₂ = 4 ∧ q₂ ∣ g` (`EffectiveABC` Alone) -/

/-- **[Block 5 — Thm 5: Complete Closure of `e₀ = 3, e₂ = 4, q₂ ∣ g` (`EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone, closes every odd perfect number with `P.α = 1`,
`P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), `e₀ = 3`, `P.p ∣ σ(q₀^6)`,
`q₂ ∣ eulerGeneratorCofactor P q₀`, and `P.m.factorization q₂ = 4`. -/
theorem e0_three_q2_dvd_g_e2_four_closed
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        q₂ ∣ eulerGeneratorCofactor P q₀ →
        P.m.factorization q₂ = 4 →
        n < B := by
  set M₂₁ : ℝ := max (K (1 / 21)) 1
  set M₂₄ : ℝ := max (K (1 / 24)) 1
  set M₁₉₂ : ℝ := max (K (1 / 192)) 1
  set M₄₈₀ : ℝ := max (K (1 / 480)) 1
  let B_rad : ℝ :=
    max (M₄₈₀ ^ 141)
      (max (((M₂₁ ^ 63 * (35 : ℝ) ^ 66) ^ 3))
        (max (2 * (4 * M₂₄ ^ 2) ^ 7)
          ((4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836)))
  obtain ⟨R, hR⟩ := exists_nat_gt B_rad
  obtain ⟨B_rad_n, hB_rad_n⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  obtain ⟨B_a0b0, hB_a0b0⟩ := e0_three_a0_add_b0_ne_two_closed K hABC
  refine ⟨max B_rad_n B_a0b0,
    fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g he2_4 ↦ ?_⟩
  have hfrom_rad : (radical P.index : ℝ) < B_rad → n < max B_rad_n B_a0b0 := fun hr ↦
    lt_of_lt_of_le (hB_rad_n n hodd hperf P (Nat.cast_lt.mp (lt_trans hr hR)).le) (le_max_left _ _)
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_qmt P hq₁_d).2
  set e₁ := P.m.factorization q₁
  set a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
  set a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
  set b₁ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁
  set b₀ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀
  by_cases he1_out : e₁ = 1 ∨ 5 ≤ e₁
  · have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
      hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).2.1 ⟨he2_4, he1_out⟩
    exact hfrom_rad (lt_of_lt_of_le href (le_max_left _ _))
  · by_cases ha0b0_ne : a₀ ≠ 1 ∨ b₀ ≠ 1
    · exact lt_of_lt_of_le
        (hB_a0b0 n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 ha0b0_ne)
        (le_max_right _ _)
    · by_cases hq2_7 : q₂ = 7
      · have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 35 := by
          have hodd1 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
          rcases hodd1 with ⟨k, hk⟩
          have : q₁ * q₂ ≤ 35 := by rw [hq2_7]; omega
          exact_mod_cast this
        exact hfrom_rad (lt_of_lt_of_le
          (e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq12_le)
          (le_max_of_le_right (le_max_left _ _)))
      · have ha0_1 : a₀ = 1 := by omega
        have hb0_1 : b₀ = 1 := by omega
        have he1_range : 2 ≤ e₁ ∧ e₁ ≤ 4 := by omega
        obtain ⟨_, hne7_spec⟩ :=
          q2_dvd_g_mod7_order7_and_b1_pos_qmt hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g
        obtain ⟨hmod7, hord7, hb1_pos⟩ := hne7_spec hq2_7
        have hb1_pos' : 1 ≤ b₁ := hb1_pos
        have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
          hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
        dsimp only at hmir
        have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ := by
          have h := hmir.2.1
          change σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ at h
          rw [ha0_1, pow_one] at h; exact h
        have hσ2_eq : σ 1 (q₂ ^ 8) = q₁ ^ b₁ * q₀ := by
          have h := hmir.2.2.1; change σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b₁ * q₀ ^ b₀ at h
          rw [hb0_1, pow_one, he2_4] at h; exact h
        have hσ2_pos : 0 < σ 1 (q₂ ^ 8) :=
          lt_trans (pow_pos hq₂_p.pos 8) (pow_lt_sigma_qmt hq₂_p (by decide))
        have hrad_q2_base : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 8)) * q₂ ^ 9) ≤ (q₂ - 1) * q₂ * q₁ * q₀ := by
          have hM_pos : 0 < (q₂ - 1) * q₂ * q₁ * q₀ :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hq₂_p.two_le; omega) hq₂_p.pos) hq₁_p.pos) hq₀_p.pos
          refine radical_le_of_prime_dvd_qmt hM_pos fun r hr hd ↦ ?_
          rw [one_mul] at hd
          rcases hr.dvd_mul.mp hd with h1 | hq9
          · rcases hr.dvd_mul.mp h1 with hqm1 | hrσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 q₂) q₁) q₀
            · rw [hσ2_eq] at hrσ
              rcases hr.dvd_mul.mp hrσ with h1' | h0'
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h1') _) q₀
              · exact dvd_mul_of_dvd_right h0' _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hq9) _) q₁) q₀
        by_cases ha2_pos : 1 ≤ a₂
        · -- Subcase `1 ≤ a₂`: in `ZMod q₂`, `q₁^(2e₁+1) = 1` and `q₁^b₁ * q₀ = 1` ⇒ `q₀^(2e₁+1) = 1` ⇒ `7 ∣ 2e₁+1` ⇒ `e₁ = 3`!
          have : Fact q₂.Prime := ⟨hq₂_p⟩
          have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * e₁)) :=
            hσ1_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self q₂ (by omega)) q₀
          have hq1_pow : (q₁ : ZMod q₂) ^ (2 * e₁ + 1) = 1 := by
            have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₁_p (2 * e₁)
            have hcast := congrArg (Nat.cast (R := ZMod q₂)) hgeom
            push_cast at hcast
            have hz : ((σ 1 (q₁ ^ (2 * e₁)) : ℕ) : ZMod q₂) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr hq2_dvd_σ1
            rw [hz, mul_zero, add_zero] at hcast; exact hcast.symm
          have hmod1 : (q₁ : ZMod q₂) ^ b₁ * (q₀ : ZMod q₂) = 1 := by
            have h1 : q₁ ^ b₁ * q₀ % q₂ = 1 % q₂ := by
              rw [← hσ2_eq, sigma_prime_pow_mod_self_qmt hq₂_p, Nat.mod_eq_of_lt hq₂_p.one_lt]
            have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q₂).mpr h1
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using h2
          have hq0_pow : (q₀ : ZMod q₂) ^ (2 * e₁ + 1) = 1 := by
            have hm := congrArg (· ^ (2 * e₁ + 1)) hmod1
            rw [mul_pow, ← pow_mul (q₁ : ZMod q₂), mul_comm b₁ (2 * e₁ + 1),
              pow_mul (q₁ : ZMod q₂), hq1_pow, one_pow, one_mul, one_pow] at hm
            exact hm
          have h7_dvd : 7 ∣ 2 * e₁ + 1 := hord7 ▸ orderOf_dvd_of_pow_eq_one hq0_pow
          have he1_3 : e₁ = 3 := by rcases h7_dvd with ⟨t, ht⟩; omega
          -- `q₂ * q₀ ≤ σ(q₁^6) < 2 * q₁^6 < 2 * q₂^6` ⇒ `q₀ < 2 * q₂^5`!
          have hq0_lt : q₀ < 2 * q₂ ^ 5 := by
            have h1 : q₂ * q₀ ≤ q₂ ^ a₂ * q₀ :=
              Nat.mul_le_mul_right q₀ (Nat.le_self_pow (by omega) q₂)
            have h2 : σ 1 (q₁ ^ 6) < 2 * q₁ ^ 6 := sigma_lt_two_mul_pow_qmt hq₁_p
            have h3 : 2 * q₁ ^ 6 < 2 * q₂ ^ 6 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq₁₂ (by decide)) (by decide)
            rw [he1_3] at hσ1_eq
            have h4 : q₂ * q₀ < q₂ * (2 * q₂ ^ 5) := by
              calc q₂ * q₀ ≤ σ 1 (q₁ ^ 6) := hσ1_eq ▸ h1
                _ < 2 * q₂ ^ 6 := lt_trans h2 h3
                _ = q₂ * (2 * q₂ ^ 5) := by ring
            exact Nat.lt_of_mul_lt_mul_left h4
          have hrad_q2 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 8)) * q₂ ^ 9) ≤ 2 * q₂ ^ 8 := by
            refine le_trans hrad_q2_base ?_
            calc (q₂ - 1) * q₂ * q₁ * q₀
                ≤ q₂ * q₂ * q₂ * (2 * q₂ ^ 5) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right q₂ (Nat.sub_le q₂ 1)) hq₁₂.le) hq0_lt.le
              _ = 2 * q₂ ^ 8 := by ring
          have habc := abc_nat_pow_qmt K hABC 24 Nat.one_pos
            (Nat.mul_pos (by have := hq₂_p.two_le; omega) hσ2_pos)
            (one_add_pred_mul_sigma_one_prime_pow hq₂_p 8) (Nat.coprime_one_left _) hrad_q2 (by decide)
          rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at habc
          have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
          have hq2_16 : (q₂ : ℝ) ^ 16 < (4 * M₂₄ ^ 2) ^ 16 := by
            have hcomb : (q₂ : ℝ) ^ 16 * (q₂ : ℝ) ^ 200 < (4 * M₂₄ ^ 2) ^ 16 * (q₂ : ℝ) ^ 200 := by
              calc (q₂ : ℝ) ^ 16 * (q₂ : ℝ) ^ 200 = ((q₂ ^ 9 : ℕ) : ℝ) ^ 24 := by
                    rw [Nat.cast_pow, ← pow_mul, ← pow_add]
                _ < K (1 / 24) ^ 24 * ((2 * q₂ ^ 8 : ℕ) : ℝ) ^ 25 := habc
                _ ≤ M₂₄ ^ 24 * (2 * (q₂ : ℝ) ^ 8) ^ 25 := by
                    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
                    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 24) (by positivity)
                _ = ((2 : ℝ) ^ 25 * M₂₄ ^ 24) * (q₂ : ℝ) ^ 200 := by
                    rw [mul_pow, ← pow_mul, ← mul_assoc, mul_comm (M₂₄ ^ 24)]
                _ ≤ ((2 : ℝ) ^ 32 * M₂₄ ^ 32) * (q₂ : ℝ) ^ 200 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide))
                      (pow_le_pow_right₀ (le_max_right _ _) (by decide)) (by positivity) (by positivity))
                      (by positivity)
                _ = (4 * M₂₄ ^ 2) ^ 16 * (q₂ : ℝ) ^ 200 := by
                    rw [mul_pow, ← pow_mul, show (4 : ℝ) ^ 16 = (2 : ℝ) ^ 32 by norm_num]
            exact lt_of_mul_lt_mul_right hcomb (by positivity)
          have hq2_lt : (q₂ : ℝ) < 4 * M₂₄ ^ 2 := lt_of_pow_lt_pow_left₀ 16 (by positivity) hq2_16
          have hrad_lt : radical P.index < 2 * q₂ ^ 7 := by
            rw [rad_eq_prod_qmt P hq₁₂ hq₂₀ hpf_d]
            calc q₁ * q₂ * q₀ < q₂ * q₂ * (2 * q₂ ^ 5) :=
                  Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right hq₁₂ hq₂_p.pos) hq0_lt
              _ = 2 * q₂ ^ 7 := by ring
          have hrad_r : (radical P.index : ℝ) < 2 * (4 * M₂₄ ^ 2) ^ 7 := by
            calc (radical P.index : ℝ) < 2 * (q₂ : ℝ) ^ 7 := by exact_mod_cast hrad_lt
              _ < 2 * (4 * M₂₄ ^ 2) ^ 7 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by decide)) (by norm_num)
          exact hfrom_rad (lt_of_lt_of_le hrad_r
            (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
        · -- Subcase `a₂ = 0`: `σ(q₁^(2e₁)) = q₀`!
          have ha2_0 : a₂ = 0 := by omega
          rw [ha2_0, pow_zero, one_mul] at hσ1_eq
          by_cases hq1_dvd_g : q₁ ∣ eulerGeneratorCofactor P q₀
          · -- `q₁ ∣ g`: `q₀ ≡ 1 [MOD q₁]` ⇒ `q₁ = 7`, then LTE on `σ(q₂^8)` with `q₂ ≡ 1 [MOD 7]` gives `b₁ = 0`, contradiction!
            exfalso
            have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
            have hq1_dvd_σ0 : q₁ ∣ σ 1 (q₀ ^ 6) := by
              have h := dvd_trans hq1_dvd_g hstruct.2.2.2.2.2.2.1; rwa [he3] at h
            have hq0_mod1 : q₀ % q₁ = 1 := by rw [← hσ1_eq, sigma_prime_pow_mod_self_qmt hq₁_p]
            have hq1_eq7 : q₁ = 7 := by
              have : Fact q₁.Prime := ⟨hq₁_p⟩
              have hq0_z : (q₀ : ZMod q₁) = 1 := by
                have h1 : q₀ % q₁ = 1 % q₁ := by rw [hq0_mod1, Nat.mod_eq_of_lt hq₁_p.one_lt]
                exact_mod_cast (ZMod.natCast_eq_natCast_iff' q₀ 1 q₁).mpr h1
              have hz : ((σ 1 (q₀ ^ 6) : ℕ) : ZMod q₁) = 0 :=
                (ZMod.natCast_eq_zero_iff _ _).mpr hq1_dvd_σ0
              rw [sigma_one_prime_pow hq₀_p, Nat.cast_sum] at hz
              simp only [Nat.cast_pow, hq0_z, one_pow, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, mul_one] at hz
              exact (Nat.prime_dvd_prime_iff_eq hq₁_p (by decide : Nat.Prime 7)).mp
                ((ZMod.natCast_eq_zero_iff 7 q₁).mp hz)
            have hq2_mod7 : q₂ ≡ 1 [MOD 7] := by rw [Nat.ModEq, hmod7]
            have hlte := (odd_prime_geom_sum_factorization_eq_of_mod_eq_one
              (by decide : Nat.Prime 7) (by decide : 3 ≤ 7) hq2_mod7 (by decide : 1 ≤ 9)).1
            rw [← sigma_one_prime_pow hq₂_p] at hlte
            have h9_fac : (9 : ℕ).factorization 7 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 9)
            have hb1_0 : b₁ = 0 := by
              dsimp only [b₁]; rw [he2_4, hq1_eq7]; exact hlte.trans h9_fac
            omega
          · -- `¬ q₁ ∣ g`: swapped `e0_three_q2_not_dvd_g_sharp_abc` + `q₁^4 < q₀` + *abc* on `σ(q₂^8)` at `N = 192`!
            have hpf_swap : P.index.primeFactors = {q₂, q₁, q₀} := by
              rw [hpf_d]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl <;> simp,
                fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
            have hsharp := e0_three_q2_not_dvd_g_sharp_abc K hABC 192 (by decide) hodd hperf P hα1
              hq₁₂.ne.symm hq₂₀.ne (lt_trans hq₁₂ hq₂₀).ne hpf_swap hq₀ hp_dvd he3 hq1_dvd_g
            rw [show ((192 : ℕ) : ℝ) = 192 by norm_num] at hsharp
            have hK192_pos : 0 < K (1 / 192) := (hABC (1 / 192) (by norm_num)).1
            have hM192_1 : (1 : ℝ) ≤ M₁₉₂ := le_max_right _ _
            have hq1_4 : q₁ ^ 4 < q₀ :=
              lt_of_le_of_lt (Nat.pow_le_pow_right hq₁_p.pos (by omega : 4 ≤ 2 * e₁))
                (hσ1_eq ▸ pow_lt_sigma_qmt hq₁_p (by omega))
            have hq1_4r : (q₁ : ℝ) ^ 4 < (q₀ : ℝ) := by exact_mod_cast hq1_4
            have hrad_q2 : radical (1 * ((q₂ - 1) * σ 1 (q₂ ^ 8)) * q₂ ^ 9) ≤ q₂ ^ 2 * q₁ * q₀ := by
              refine le_trans hrad_q2_base ?_
              have hle : (q₂ - 1) * q₂ ≤ q₂ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q₂ (Nat.sub_le q₂ 1)
              exact Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right q₁ hle)
            have habc := abc_nat_pow_qmt K hABC 192 Nat.one_pos
              (Nat.mul_pos (by have := hq₂_p.two_le; omega) hσ2_pos)
              (one_add_pred_mul_sigma_one_prime_pow hq₂_p 8) (Nat.coprime_one_left _) hrad_q2 (by decide)
            rw [show ((192 : ℕ) : ℝ) = 192 by norm_num] at habc
            have hq2_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_p.pos
            have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
            have hM192_pos : 0 < M₁₉₂ := lt_of_lt_of_le zero_lt_one hM192_1
            have hq2_1342 : (q₂ : ℝ) ^ 1342 < M₁₉₂ ^ 192 * (q₁ : ℝ) ^ 193 * (q₀ : ℝ) ^ 193 := by
              have hcomb : (q₂ : ℝ) ^ 1342 * (q₂ : ℝ) ^ 386 <
                  (M₁₉₂ ^ 192 * (q₁ : ℝ) ^ 193 * (q₀ : ℝ) ^ 193) * (q₂ : ℝ) ^ 386 := by
                calc (q₂ : ℝ) ^ 1342 * (q₂ : ℝ) ^ 386 = ((q₂ ^ 9 : ℕ) : ℝ) ^ 192 := by
                      rw [Nat.cast_pow, ← pow_mul, ← pow_add]
                  _ < K (1 / 192) ^ 192 * ((q₂ ^ 2 * q₁ * q₀ : ℕ) : ℝ) ^ 193 := habc
                  _ ≤ M₁₉₂ ^ 192 * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ) * (q₀ : ℝ)) ^ 193 := by
                      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
                      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK192_pos.le (le_max_left _ _) 192)
                        (by positivity)
                  _ = (M₁₉₂ ^ 192 * (q₁ : ℝ) ^ 193 * (q₀ : ℝ) ^ 193) * (q₂ : ℝ) ^ 386 := by
                      rw [mul_pow, mul_pow, ← pow_mul, show 2 * 193 = 386 by omega,
                        mul_comm ((q₂ : ℝ) ^ 386), mul_assoc ((q₁ : ℝ) ^ 193),
                        mul_comm ((q₂ : ℝ) ^ 386), ← mul_assoc ((q₁ : ℝ) ^ 193), ← mul_assoc,
                        ← mul_assoc]
              exact lt_of_mul_lt_mul_right hcomb (by positivity)
            have hq2_5 : (q₂ : ℝ) ^ 5 < M₁₉₂ * (q₀ : ℝ) := by
              refine lt_of_pow_lt_pow_left₀ 1073 (by positivity) ?_
              have hL : ((q₂ : ℝ) ^ 5) ^ 1073 ≤ (q₂ : ℝ) ^ 5368 := by
                rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega)
              have h4 := pow_lt_pow_left₀ hq2_1342 (by positivity) (by omega : 4 ≠ 0)
              have hmid : (q₂ : ℝ) ^ 5368 < M₁₉₂ ^ 768 * (q₀ : ℝ) ^ 965 := by
                calc (q₂ : ℝ) ^ 5368 = ((q₂ : ℝ) ^ 1342) ^ 4 := by rw [← pow_mul]
                  _ < (M₁₉₂ ^ 192 * (q₁ : ℝ) ^ 193 * (q₀ : ℝ) ^ 193) ^ 4 := h4
                  _ = M₁₉₂ ^ 768 * ((q₁ : ℝ) ^ 4) ^ 193 * (q₀ : ℝ) ^ 772 := by
                      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                        show 192 * 4 = 768 by omega, show 193 * 4 = 4 * 193 by omega,
                        show 4 * 193 = 772 by omega]
                  _ < M₁₉₂ ^ 768 * (q₀ : ℝ) ^ 193 * (q₀ : ℝ) ^ 772 :=
                      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
                        (pow_lt_pow_left₀ hq1_4r (by positivity) (by omega)) (by positivity)) (by positivity)
                  _ = M₁₉₂ ^ 768 * (q₀ : ℝ) ^ 965 := by rw [mul_assoc, ← pow_add]
              have hR : M₁₉₂ ^ 768 * (q₀ : ℝ) ^ 965 ≤ (M₁₉₂ * (q₀ : ℝ)) ^ 1073 := by
                rw [mul_pow]
                exact mul_le_mul (pow_le_pow_right₀ hM192_1 (by omega))
                  (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega))
                  (by positivity) (by positivity)
              exact lt_of_le_of_lt hL (lt_of_lt_of_le hmid hR)
            have hpow20 := pow_lt_pow_left₀ hsharp (by positivity) (by omega : 20 ≠ 0)
            have hq0_159 : (q₀ : ℝ) ^ 159 < (4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836 := by
              have hcomb : (q₀ : ℝ) ^ 159 * (q₀ : ℝ) ^ 3281 <
                  ((4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836) * (q₀ : ℝ) ^ 3281 := by
                calc (q₀ : ℝ) ^ 159 * (q₀ : ℝ) ^ 3281 = ((q₀ : ℝ) ^ (192 - 20)) ^ 20 := by
                      rw [← pow_add, ← pow_mul]
                  _ < ((4 : ℝ) ^ (192 + 1) * K (1 / 192) ^ (3 * 192) * (q₂ : ℝ) ^ (3 * (192 + 1)) *
                        (q₁ : ℝ) ^ (192 + 1)) ^ 20 := hpow20
                  _ = (4 : ℝ) ^ 3860 * K (1 / 192) ^ 11520 * ((q₂ : ℝ) ^ 5) ^ 2316 *
                        ((q₁ : ℝ) ^ 4) ^ 965 := by
                      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
                        ← pow_mul, ← pow_mul]
                  _ ≤ (4 : ℝ) ^ 3860 * M₁₉₂ ^ 11520 * ((q₂ : ℝ) ^ 5) ^ 2316 * ((q₁ : ℝ) ^ 4) ^ 965 :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ hK192_pos.le (le_max_left _ _) 11520) (by positivity))
                        (by positivity)) (by positivity)
                  _ < (4 : ℝ) ^ 3860 * M₁₉₂ ^ 11520 * (M₁₉₂ * (q₀ : ℝ)) ^ 2316 * (q₀ : ℝ) ^ 965 :=
                      mul_lt_mul'' (mul_lt_mul_of_pos_left
                        (pow_lt_pow_left₀ hq2_5 (by positivity) (by omega)) (by positivity))
                        (pow_lt_pow_left₀ hq1_4r (by positivity) (by omega))
                        (by positivity) (by positivity)
                  _ = ((4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836) * (q₀ : ℝ) ^ 3281 := by
                      rw [mul_pow]
                      have hM : M₁₉₂ ^ 11520 * M₁₉₂ ^ 2316 = M₁₉₂ ^ 13836 := by rw [← pow_add]
                      have hq : (q₀ : ℝ) ^ 2316 * (q₀ : ℝ) ^ 965 = (q₀ : ℝ) ^ 3281 := by rw [← pow_add]
                      calc (4 : ℝ) ^ 3860 * M₁₉₂ ^ 11520 * (M₁₉₂ ^ 2316 * (q₀ : ℝ) ^ 2316) * (q₀ : ℝ) ^ 965
                          = ((4 : ℝ) ^ 3860 * (M₁₉₂ ^ 11520 * M₁₉₂ ^ 2316)) *
                              ((q₀ : ℝ) ^ 2316 * (q₀ : ℝ) ^ 965) := by ac_rfl
                        _ = ((4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836) * (q₀ : ℝ) ^ 3281 := by rw [hM, hq]
              exact lt_of_mul_lt_mul_right hcomb (by positivity)
            have hrad_lt : radical P.index < q₀ ^ 3 := rad_lt_q0_cube_qmt P hq₁₂ hq₂₀ hpf_d hq₀_p.pos
            have hq0_3 : (q₀ : ℝ) ^ 3 < (4 : ℝ) ^ 3860 * M₁₉₂ ^ 13836 :=
              lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)) hq0_159
            exact hfrom_rad (lt_of_lt_of_le (lt_trans (by exact_mod_cast hrad_lt) hq0_3)
              (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

/-! ### Block 6 — Master Reduction for `P.α = 1, ω(d) = 3, e₀ = 3, q₀ = q_max` -/

/-- **[Block 6 — Thm 6: Master Reduction for `e₀ = 3, q₀ = q_max` (`EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone, there exists `B : ℕ` such that every odd perfect
number `n` with `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`),
`P.m.factorization q₀ = 3`, and `P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))` satisfies either
`n < B` or the tightly constrained residual branch:
`q₂ ∣ g ∧ q₂ % 7 = 1 ∧ (e₂ = 1 ∨ e₂ = 2) ∧ a₀ = 1 ∧ b₀ = 1 ∧ 1 ≤ b₁ ∧ (1 ≤ a₂ → 1 < gcd(2e₁ + 1, 7b₁))`. -/
theorem lock_c_omega_three_e0_three_qmax_master_reduction_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
      ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 3 →
        n < B ∨
          (q₂ ∣ eulerGeneratorCofactor P q₀ ∧
           q₂ % 7 = 1 ∧
           (P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2) ∧
           (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 ∧
           (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ = 1 ∧
           1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
           (1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ →
             1 < Nat.gcd (2 * P.m.factorization q₁ + 1)
               (7 * (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁))) := by
  obtain ⟨B_ndvd, hB_ndvd⟩ := lock_c_omega_three_e0_three_qmax_q2_ndvd_g_unconditional_closed K hABC
  obtain ⟨B_a0b0, hB_a0b0⟩ := e0_three_a0_add_b0_ne_two_closed K hABC
  obtain ⟨B_e2_3, hB_e2_3⟩ := e0_three_q2_dvd_g_e2_three_closed K hABC
  obtain ⟨B_e2_4, hB_e2_4⟩ := e0_three_q2_dvd_g_e2_four_closed K hABC
  let B_rad : ℝ :=
    max ((max (K (1 / 480)) 1) ^ 56)
      (((max (K (1 / 21)) 1) ^ 63 * (35 : ℝ) ^ 66) ^ 3)
  obtain ⟨R, hR⟩ := exists_nat_gt B_rad
  obtain ⟨B_rem, hB_rem⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  set B : ℕ := max B_ndvd (max B_a0b0 (max B_e2_3 (max B_e2_4 B_rem)))
  refine ⟨B, fun n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 ↦ ?_⟩
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf_d]; simp
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have he₁_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_qmt P hq₁_d).2
  have he₂_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_qmt P hq₂_d).2
  by_cases hq2_dvd_g : q₂ ∣ eulerGeneratorCofactor P q₀
  · by_cases hq2_7 : q₂ = 7
    · left
      have hq12_le : ((q₁ * q₂ : ℕ) : ℝ) ≤ 35 := by
        have hodd1 := odd_of_dvd_odd_qmt (index_odd_qmt hodd P) (Nat.dvd_of_mem_primeFactors hq₁_d)
        rcases hodd1 with ⟨k, hk⟩
        have : q₁ * q₂ ≤ 35 := by rw [hq2_7]; omega
        exact_mod_cast this
      have hrad := e0_three_rad_bound_of_q12_le_qmt K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
        hq₀ hp_dvd he3 hq12_le
      have hn := hB_rem n hodd hperf P (Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hrad (le_max_right _ _)) hR)).le
      exact lt_of_lt_of_le hn (by omega)
    · by_cases ha0b0_ne :
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ ≠ 1 ∨
          (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀ ≠ 1
      · left
        have hn := hB_a0b0 n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 ha0b0_ne
        exact lt_of_lt_of_le hn (by omega)
      · by_cases he2_3 : P.m.factorization q₂ = 3
        · left
          have hn := hB_e2_3 n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g he2_3
          exact lt_of_lt_of_le hn (by omega)
        · by_cases he2_4 : P.m.factorization q₂ = 4
          · left
            have hn := hB_e2_4 n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g he2_4
            exact lt_of_lt_of_le hn (by omega)
          · by_cases he2_5 : 5 ≤ P.m.factorization q₂
            · left
              have href := (alpha_one_omega_three_e0_three_any_g_refined_compression_abc K hABC n hodd hperf P
                hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3).1 he2_5
              have hn := hB_rem n hodd hperf P
                (Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le href.2 (le_max_left _ _)) hR)).le
              exact lt_of_lt_of_le hn (by omega)
            · right
              obtain ⟨_, hne7_spec⟩ :=
                q2_dvd_g_mod7_order7_and_b1_pos_qmt hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g
              obtain ⟨hmod7, _, hb1_pos⟩ := hne7_spec hq2_7
              refine ⟨hq2_dvd_g, hmod7, by omega, by omega, by omega, hb1_pos, fun ha2_pos ↦ ?_⟩
              have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
                lt_trans (pow_pos hq₁_p.pos _) (pow_lt_sigma_qmt hq₁_p (by omega))
              have hq2_dvd_σ1 : q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) :=
                (hq₂_p.dvd_iff_one_le_factorization hσ1_pos.ne').mpr ha2_pos
              exact (e0_three_q2_dvd_g_cyclotomic_gcd_obstruction hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d
                hq₀ hp_dvd he3 hq2_dvd_g hq2_dvd_σ1).2.2.2
  · left
    have hn := hB_ndvd n hodd hperf P hα1 q₁ q₂ q₀ hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he3 hq2_dvd_g
    exact lt_of_lt_of_le hn (by omega)

/-! ### Block 7 — Pure-`ℕ` Anti-*spoof* Filter & Obstruction Witnesses -/

/-- **[Block 7 — Thm 7: Anti-*spoof* Filter & Pure-`ℕ` `e₀ = 3, q₀ = q_max` Witnesses]**:
Certifies `descartesSpoof` (`198585576189`, `¬ Prime 22021`, `¬ Perfect`) alongside pure-`ℕ`
witnesses of the Mod-7 and cyclotomic obstructions (`∀ e, ¬ 7 ∣ σ(3^(2e))`, `∀ e, ¬ 7 ∣ σ(5^(2e))`,
`σ(3^6) = 1093` prime with `1093 % 7 = 1`, `σ(7^2) = 3 * 19`, and `¬ 49 ∣ σ(29^6)`). -/
theorem descartesSpoof_lockC_e0_three_qmax_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (∀ e : ℕ, ¬ 7 ∣ σ 1 (3 ^ (2 * e))) ∧
    (∀ e : ℕ, ¬ 7 ∣ σ 1 (5 ^ (2 * e))) ∧
    (σ 1 (3 ^ 6) = 1093 ∧ Nat.Prime 1093 ∧ 1093 % 7 = 1 ∧
      σ 1 (7 ^ 2) = 3 * 19 ∧ ¬ 49 ∣ σ 1 (29 ^ 6)) := by
  have hno7 : ∀ (q : ℕ), q.Prime → (q : ZMod 7) ^ 3 = -1 → ∀ e : ℕ, ¬ 7 ∣ σ 1 (q ^ (2 * e)) := by
    intro q hqp hcube e hdvd
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hqp (2 * e)
    have hcast := congrArg (Nat.cast (R := ZMod 7)) hgeom
    push_cast at hcast
    have hz : ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hz, mul_zero, add_zero] at hcast
    have hpow3 : ((q : ZMod 7) ^ (2 * e + 1)) ^ 3 = 1 := by rw [← hcast, one_pow]
    have hneg : ((q : ZMod 7) ^ (2 * e + 1)) ^ 3 = -1 := by
      rw [← pow_mul, mul_comm (2 * e + 1) 3, pow_mul, hcube]
      exact Odd.neg_one_pow ⟨e, rfl⟩
    rw [hpow3] at hneg
    exact (by decide : (1 : ZMod 7) ≠ -1) hneg
  refine ⟨descartesSpoof_t26_v10_filter.1,
    hno7 3 Nat.prime_three (by decide),
    hno7 5 (by decide) (by decide),
    ⟨by rw [sigma_one_prime_pow Nat.prime_three]; decide,
      by norm_num, by decide,
      by rw [sigma_one_prime_pow (by decide : Nat.Prime 7)]; decide,
      ?_⟩⟩
  intro h49
  rw [sigma_one_prime_pow (by decide : Nat.Prime 29)] at h49
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h49
  exact not_49_dvd_phi7_pure_nat 29 (by convert h49 using 1)

end Strategy.Proofs

end
