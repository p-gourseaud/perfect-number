module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV10

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.NagellLjunggren
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.LockCEoOneOmegaThreeCompleteV10

/-!
# Verrou C (`P.α = 1`, `ω(d) = 3`, `q₀ = q_max`, `e₀ = 4`) — Clôture complète `100 %` (`T28a`)

Sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`, zéro coût sur `R` et `B` dans
`AssemblyStatusV10`) :
1. **`master_sigma_max_val_ge_two_abc`** : borne *abc* pour `σ(q^(2e)) = r^b M^c` avec `c ≥ 2`
   (`(q * r * M : ℝ) < 9^21 * max(K(1/24), 1)^29 ∧ < max(K(1/96), 1)^17`) ;
2. **`omega_three_q0_max_universal_product_miracle_pure_nat`** : miracle produit universel `100 % ℕ`
   (`1 ≤ a₀ + b₀`, `g < q₀^2` si `a₀ + b₀ ≤ 2`, et `q₀ ∣ P.v → g = q₀^2 - q₀ - 1`) ;
3. **`alpha_one_omega_three_q0_max_e0_four_complete_abc`** : clôture `100 %` de `e₀ = 4, q₀ = q_max`
   pour tout `g ≥ 1` et tout `e₁, e₂ ≥ 1` (`rad(P.index) < 9^21 * max(K(1/24), 1)^29`) ;
4. **`assembly_v10_e0_four_q0_max_bridge`** : pont exact à coût nul vers `AssemblyStatusV10`
   éliminant `e₀ = 4, q₀ = q_max` de `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10` ;
5. **`alpha_one_omega_three_q0_max_e0_four_finite_of_abc`** : finitude 4-variantes *abc* ;
6. **`descartesSpoof_and_t28a_filter`** : filtre anti-*spoof* et témoins exacts `100 % ℕ`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Auxiliaires privés (`_t28m1`) -/

private theorem m_pos_t28m1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_t28m1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_t28m1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_t28m1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_t28m1 hodd hd_dvd_n

private theorem radical_pos_t28m1 (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).pos

private theorem pow_add_eq_t28m1 {x : ℝ} {a b c : ℕ} (h : a + b = c) : x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

private theorem pow_mul_eq_t28m1 {x : ℝ} {a b c : ℕ} (h : a * b = c) : (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

private theorem abc_nat_pow_t28m1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_t28m1 (a * b * c)) hrad
  have hrad_r : (radical (a * b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad
  have hc_lt : (c : ℝ) < K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc_r (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)) hK_pos.le)
  have hpow : (c : ℝ) ^ N < (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N :=
    pow_lt_pow_left₀ hc_lt (Nat.cast_nonneg c) hN.ne'
  have hrpow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      field_simp [hN_rpos.ne']
      push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, hrpow] at hpow
  exact hpow

private theorem radical_le_of_dvd_t28m1 {a R : ℕ} (hR : 0 < R)
    (hdvd : ∀ p ∈ a.primeFactors, p ∣ R) : radical a ≤ R := by
  unfold radical
  have hsub : a.primeFactors ⊆ R.primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd p hp, hR.ne'⟩
  have h1 : ∏ p ∈ a.primeFactors, p ∣ ∏ p ∈ R.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h2 : ∏ p ∈ R.primeFactors, p ∣ R := Nat.prod_primeFactors_dvd R
  exact Nat.le_of_dvd hR (dvd_trans h1 h2)

private theorem pow_lt_sigma_t28m1 {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hs : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem prime_pow_factorization_eq_t28m1 {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsupp : ∀ r ∈ m.primeFactors, r ∣ p * q) :
    m = p ^ m.factorization p * q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)).ne' fun r ↦ ?_
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' (pow_pos hq.pos _).ne', add_apply,
    hp.factorization_pow, hq.factorization_pow, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hrp : p = r
  · subst hrp
    simp only [↓reduceIte, hne, add_zero]
  · by_cases hrq : q = r
    · subst hrq
      simp only [Ne.symm hne, ↓reduceIte, zero_add]
    · simp only [Ne.symm hrp, Ne.symm hrq, ↓reduceIte, add_zero]
      by_contra hne0
      have hr_mem : r ∈ m.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
      have hr_prime := Nat.prime_of_mem_primeFactors hr_mem
      rcases hr_prime.dvd_mul.mp (hsupp r hr_mem) with h1 | h2
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp).mp h1).symm
      · exact hrq ((Nat.prime_dvd_prime_iff_eq hr_prime hq).mp h2).symm

private theorem prime_dvd_m_of_dvd_index_t28m1 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_d : q ∣ P.index := Nat.dvd_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans hq_d hd_m2)
  have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_t28m1 P).ne'⟩
  have h1 : 1 ≤ P.m.factorization q :=
    (hq_p.dvd_iff_one_le_factorization (m_pos_t28m1 P).ne').mp hq_m
  exact ⟨hmem, h1⟩

private theorem sigma_prime_pow_pos_t28m1 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem q0_mem_index_pf_t28m1 {n q₀ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_m : q₀ ∣ P.m := Nat.dvd_of_mem_primeFactors hq₀
  have hq₀_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hq₀_m (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_t28m1 hodd hq₀_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ := (hq₀_p.dvd_iff_one_le_factorization (m_pos_t28m1 P).ne').mp hq₀_m
  refine Nat.mem_primeFactors.mpr ⟨hq₀_p, ?_, (index_pos_t28m1 P).ne'⟩
  by_contra hndvd
  have hq₀_ndvd_s : ¬ q₀ ∣ P.s := fun hs ↦ hndvd (dvd_mul_of_dvd_left hs (P.u ^ 2))
  have hq₀_ndvd_u : ¬ q₀ ∣ P.u := fun hu ↦
    hndvd (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) P.s)
  have hfs : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_s
  have hfu : P.u.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq₀_ndvd_u
  have hfm : P.m.factorization q₀ = P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
  have hfv : e₀ = P.v.factorization q₀ := by omega
  have hq₀e_dvd_v : q₀ ^ e₀ ∣ P.v :=
    (hq₀_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr (le_of_eq hfv)
  have hq₀2e_le_v2 : q₀ ^ (2 * e₀) ≤ P.v ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hq₀e_dvd_v) 2
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add, add_comm] using h
  have h2q_le : 2 * q₀ ^ (2 * e₀) ≤ P.p + 1 := by
    rw [hp1_eq]
    have hs1 : 1 ≤ P.s := P.hs_pos
    calc 2 * q₀ ^ (2 * e₀) = 2 * 1 * q₀ ^ (2 * e₀) := by ring
      _ ≤ 2 * P.s * P.v ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1) hq₀2e_le_v2
  have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
    Nat.le_of_dvd (sigma_prime_pow_pos_t28m1 hq₀_p _) hp_dvd
  have hσ_lt : σ 1 (q₀ ^ (2 * e₀)) < 2 * q₀ ^ (2 * e₀) - 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
    have hmul : (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) < (q₀ - 1) * (2 * q₀ ^ (2 * e₀) - 1) := by
      have h1 : 1 ≤ 2 * q₀ ^ (2 * e₀) := by have := pow_pos hq₀_p.pos (2 * e₀); omega
      have h2 : q₀ ^ (2 * e₀ + 1) = q₀ * q₀ ^ (2 * e₀) := pow_succ' q₀ _
      have h3 : (q₀ - 1) * (2 * q₀ ^ (2 * e₀) - 1) + (q₀ - 1) = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
        zify [h1]; ring
      have h4 : q₀ * q₀ ^ (2 * e₀) + q₀ ≤ (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
        have hq2e : q₀ ≤ q₀ ^ (2 * e₀) := Nat.le_self_pow (by omega) q₀
        have hexp : (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) + 2 * q₀ ^ (2 * e₀) = 2 * q₀ * q₀ ^ (2 * e₀) := by
          zify [(by omega : 1 ≤ q₀)]; ring
        nlinarith
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  omega

/-! ### Helpers pour Thm 1 (`b = 0`, `b = 1`, `b ≥ 2`) -/

private theorem master_step_abc_t28m1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r M e b c m R : ℕ} {KN : ℝ}
    (hq : q.Prime) (hr : r.Prime) (hM : M.Prime) (hq3 : 3 ≤ q) (hm : 1 ≤ m)
    (hσ : σ 1 (q ^ (2 * e)) = r ^ b * M ^ c)
    (hR : radical (1 * ((q - 1) * (r ^ b * M ^ c)) * q ^ (2 * e + 1)) ≤ R)
    (hKN : K (1 / ((2 * m : ℕ) : ℝ)) ≤ KN) :
    ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (4 * m) <
      ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) * (R : ℝ) ^ (4 * m + 2) := by
  have hgeom : 1 + (q - 1) * (r ^ b * M ^ c) = q ^ (2 * e + 1) := by
    rw [← hσ]; exact one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have h23_lt : (2 : ℝ) / 3 * ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) < ((q ^ (2 * e + 1) : ℕ) : ℝ) := by
    have hqm1 : (2 : ℝ) / 3 * (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
      have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith
    have hstep : ((q - 1 : ℕ) : ℝ) * ((r : ℝ) ^ b * (M : ℝ) ^ c) < ((q ^ (2 * e + 1) : ℕ) : ℝ) := by
      have hnat : (q - 1) * (r ^ b * M ^ c) < q ^ (2 * e + 1) := by omega
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (r : ℝ) ^ b * (M : ℝ) ^ c :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hr.pos) b) (pow_pos (Nat.cast_pos.mpr hM.pos) c)
    calc (2 : ℝ) / 3 * ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c)
        = ((2 : ℝ) / 3 * (q : ℝ)) * ((r : ℝ) ^ b * (M : ℝ) ^ c) := by ring
      _ ≤ ((q - 1 : ℕ) : ℝ) * ((r : ℝ) ^ b * (M : ℝ) ^ c) := mul_le_mul_of_nonneg_right hqm1 hpos.le
      _ < ((q ^ (2 * e + 1) : ℕ) : ℝ) := hstep
  have h2m_pos : 0 < 2 * m := by omega
  have habc_N := abc_nat_pow_t28m1 K hABC (2 * m) (by decide : 0 < 1)
    (Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos hr.pos b) (pow_pos hM.pos c)))
    hgeom (Nat.coprime_one_left _) hR h2m_pos
  have hpow_lt := pow_lt_pow_left₀ h23_lt (by positivity) h2m_pos.ne'
  have hmul := lt_trans hpow_lt habc_N
  rw [mul_pow] at hmul
  have hinv : ((2 : ℝ) / 3) ^ (2 * m) * ((3 : ℝ) / 2) ^ (2 * m) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < ((3 : ℝ) / 2) ^ (2 * m))
  have h1 : ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (2 * m) <
      ((3 : ℝ) / 2) ^ (2 * m) * KN ^ (2 * m) * (R : ℝ) ^ (2 * m + 1) := by
    calc ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (2 * m)
        = (((2 : ℝ) / 3) ^ (2 * m) * ((3 : ℝ) / 2) ^ (2 * m)) *
            ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (2 * m) := by rw [hinv, one_mul]
      _ = ((3 : ℝ) / 2) ^ (2 * m) *
            (((2 : ℝ) / 3) ^ (2 * m) * ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (2 * m)) := by ring
      _ < ((3 : ℝ) / 2) ^ (2 * m) *
            (K (1 / ((2 * m : ℕ) : ℝ)) ^ (2 * m) * (R : ℝ) ^ (2 * m + 1)) := hmul2
      _ ≤ ((3 : ℝ) / 2) ^ (2 * m) * (KN ^ (2 * m) * (R : ℝ) ^ (2 * m + 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact pow_le_pow_left₀ (hABC (1 / ((2 * m : ℕ) : ℝ)) (by positivity)).1.le hKN _
      _ = ((3 : ℝ) / 2) ^ (2 * m) * KN ^ (2 * m) * (R : ℝ) ^ (2 * m + 1) := by ring
  have hsq := pow_lt_pow_left₀ h1 (by positivity) (by decide : 2 ≠ 0)
  have hL : (((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (2 * m)) ^ 2 =
      ((q : ℝ) * (r : ℝ) ^ b * (M : ℝ) ^ c) ^ (4 * m) := pow_mul_eq_t28m1 (by omega)
  have hR_eq : (((3 : ℝ) / 2) ^ (2 * m) * KN ^ (2 * m) * (R : ℝ) ^ (2 * m + 1)) ^ 2 =
      ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) * (R : ℝ) ^ (4 * m + 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 2 * m * 2 = 4 * m by omega, show (2 * m + 1) * 2 = 4 * m + 2 by omega]
  rwa [hL, hR_eq] at hsq

private theorem master_b0_core_t28m1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r M e c m : ℕ} {KN : ℝ}
    (hq : q.Prime) (hr : r.Prime) (hM : M.Prime) (hq3 : 3 ≤ q) (hm : 1 ≤ m) (hc3 : 3 ≤ c)
    (hσ : σ 1 (q ^ (2 * e)) = r ^ 0 * M ^ c)
    (hq4_lt_r : (q : ℝ) ^ 4 < (M : ℝ) ^ c)
    (hKN : K (1 / ((2 * m : ℕ) : ℝ)) ≤ KN) :
    (M : ℝ) ^ ((3 * m - 1) * c - (4 * m + 2)) < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) := by
  have hKN_pos : 0 < KN := lt_of_lt_of_le (hABC (1 / ((2 * m : ℕ) : ℝ)) (by positivity)).1 hKN
  have hrad : radical (1 * ((q - 1) * (r ^ 0 * M ^ c)) * q ^ (2 * e + 1)) ≤ q * (q - 1) * M := by
    refine radical_le_of_dvd_t28m1 (Nat.mul_pos (Nat.mul_pos hq.pos (by omega)) hM.pos) fun p hp ↦ ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul, pow_zero, one_mul] at hd
    rcases hp_p.dvd_mul.mp hd with h1 | h2
    · rcases hp_p.dvd_mul.mp h1 with hq1 | hMc
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q) M
      · exact dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hMc) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp_p.dvd_of_dvd_pow h2) _) M
  have hR_le : ((q * (q - 1) * M : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (M : ℝ) := by
    have : q * (q - 1) * M ≤ q ^ 2 * M := by
      calc q * (q - 1) * M ≤ q * q * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left q (Nat.sub_le q 1))
        _ = q ^ 2 * M := by ring
    exact_mod_cast this
  have h1 := master_step_abc_t28m1 K hABC hq hr hM hq3 hm hσ hrad hKN
  rw [pow_zero, mul_one, mul_pow, ← pow_mul] at h1
  have h2 : ((q * (q - 1) * M : ℕ) : ℝ) ^ (4 * m + 2) ≤
      (q : ℝ) ^ (4 * m) * ((q : ℝ) ^ 4) ^ (m + 1) * (M : ℝ) ^ (4 * m + 2) := by
    calc ((q * (q - 1) * M : ℕ) : ℝ) ^ (4 * m + 2)
        ≤ ((q : ℝ) ^ 2 * (M : ℝ)) ^ (4 * m + 2) := pow_le_pow_left₀ (by positivity) hR_le _
      _ = (q : ℝ) ^ (2 * (4 * m + 2)) * (M : ℝ) ^ (4 * m + 2) := by rw [mul_pow, ← pow_mul]
      _ = (q : ℝ) ^ (4 * m) * ((q : ℝ) ^ 4) ^ (m + 1) * (M : ℝ) ^ (4 * m + 2) := by
          rw [← pow_mul, ← pow_add]; congr 2; omega
  have hq4_pow : ((q : ℝ) ^ 4) ^ (m + 1) ≤ (M : ℝ) ^ ((m + 1) * c) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq4_lt_r.le (m + 1)
  have h3 := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (q : ℝ) ^ (4 * m) * (M : ℝ) ^ (c * (4 * m)) <
      (q : ℝ) ^ (4 * m) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
        (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) := by
    calc (q : ℝ) ^ (4 * m) * (M : ℝ) ^ (c * (4 * m))
        < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * ((q : ℝ) ^ 4) ^ (m + 1) * (M : ℝ) ^ (4 * m + 2)) := h3
      _ ≤ ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * (M : ℝ) ^ ((m + 1) * c) * (M : ℝ) ^ (4 * m + 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq4_pow (by positivity)) (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (4 * m) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) := by rw [pow_add]; ring
  have h5 := lt_of_mul_lt_mul_left h4 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (4 * m))
  have hexp : c * (4 * m) = ((m + 1) * c + (4 * m + 2)) + ((3 * m - 1) * c - (4 * m + 2)) := by
    have h3m : 1 ≤ 3 * m := by omega
    have h1m : 4 * m + 2 ≤ (3 * m - 1) * c := by zify [h3m]; nlinarith
    have h2m : (m + 1) * c + (3 * m - 1) * c = c * (4 * m) := by zify [h3m]; ring
    omega
  rw [hexp, pow_add] at h5
  have h6 : (M : ℝ) ^ ((m + 1) * c + (4 * m + 2)) * (M : ℝ) ^ ((3 * m - 1) * c - (4 * m + 2)) <
      (M : ℝ) ^ ((m + 1) * c + (4 * m + 2)) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m)) := by
    simpa only [mul_comm (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m))] using h5
  exact lt_of_mul_lt_mul_left h6 (by positivity)

private theorem master_b1_core_t28m1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r M e c m : ℕ} {KN : ℝ}
    (hq : q.Prime) (hr : r.Prime) (hM : M.Prime) (hq3 : 3 ≤ q) (hrM : r < M)
    (hm : 8 ≤ m) (hc : 2 ≤ c)
    (hσ : σ 1 (q ^ (2 * e)) = r ^ 1 * M ^ c)
    (hq4_M : (q : ℝ) ^ 4 < (M : ℝ) ^ (c + 1))
    (hKN : K (1 / ((2 * m : ℕ) : ℝ)) ≤ KN) :
    (M : ℝ) ^ ((3 * m - 1) * c - (5 * m + 5)) < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) := by
  have hKN_pos : 0 < KN := lt_of_lt_of_le (hABC (1 / ((2 * m : ℕ) : ℝ)) (by positivity)).1 hKN
  have hrad : radical (1 * ((q - 1) * (r ^ 1 * M ^ c)) * q ^ (2 * e + 1)) ≤ q * (q - 1) * r * M := by
    refine radical_le_of_dvd_t28m1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq.pos (by omega)) hr.pos) hM.pos) fun p hp ↦ ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul, pow_one] at hd
    rcases hp_p.dvd_mul.mp hd with h1 | h2
    · rcases hp_p.dvd_mul.mp h1 with hq1 | hrMc
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q) r) M
      · rcases hp_p.dvd_mul.mp hrMc with hrr | hMc
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrr _) M
        · exact dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hMc) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp_p.dvd_of_dvd_pow h2) _) r) M
  have hR_le : ((q * (q - 1) * r * M : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (r : ℝ) * (M : ℝ) := by
    have : q * (q - 1) * r * M ≤ q ^ 2 * r * M := by
      calc q * (q - 1) * r * M ≤ q * q * r * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_right r (Nat.mul_le_mul_left q (Nat.sub_le q 1)))
        _ = q ^ 2 * r * M := by ring
    exact_mod_cast this
  have h1 := master_step_abc_t28m1 K hABC hq hr hM hq3 (by omega) hσ hrad hKN
  rw [pow_one, mul_pow, mul_pow, ← pow_mul] at h1
  have h2 : ((q * (q - 1) * r * M : ℕ) : ℝ) ^ (4 * m + 2) ≤
      (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
      (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ 2 * (M : ℝ) ^ (4 * m + 2)) := by
    calc ((q * (q - 1) * r * M : ℕ) : ℝ) ^ (4 * m + 2)
        ≤ ((q : ℝ) ^ 2 * (r : ℝ) * (M : ℝ)) ^ (4 * m + 2) := pow_le_pow_left₀ (by positivity) hR_le _
      _ = (q : ℝ) ^ (2 * (4 * m + 2)) * (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2) := by
          rw [mul_pow, mul_pow, ← pow_mul]
      _ = (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
            (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ 2 * (M : ℝ) ^ (4 * m + 2)) := by
          have hq_sp : (q : ℝ) ^ (2 * (4 * m + 2)) = (q : ℝ) ^ (4 * m) * ((q : ℝ) ^ 4) ^ (m + 1) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have hr_sp : (r : ℝ) ^ (4 * m + 2) = (r : ℝ) ^ (4 * m) * (r : ℝ) ^ 2 := pow_add _ _ _
          rw [hq_sp, hr_sp]; ring
  have hq4_pow : ((q : ℝ) ^ 4) ^ (m + 1) ≤ (M : ℝ) ^ ((m + 1) * (c + 1)) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hq4_M.le (m + 1)
  have hr2_le : (r : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrM.le) 2
  have h3 := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) * (M : ℝ) ^ (c * (4 * m)) <
      (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
        (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) * (M : ℝ) ^ ((m + 1) * (c + 1) + 2 + (4 * m + 2))) := by
    calc (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) * (M : ℝ) ^ (c * (4 * m))
        < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
              (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ 2 * (M : ℝ) ^ (4 * m + 2))) := h3
      _ ≤ ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
              ((M : ℝ) ^ ((m + 1) * (c + 1)) * (M : ℝ) ^ 2 * (M : ℝ) ^ (4 * m + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul hq4_pow hr2_le (by positivity) (by positivity))
              (by positivity)) (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m) *
            (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
              (M : ℝ) ^ ((m + 1) * (c + 1) + 2 + (4 * m + 2))) := by rw [pow_add, pow_add]; ring
  have h5 := lt_of_mul_lt_mul_left h4 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (4 * m))
  have hexp : c * (4 * m) = ((m + 1) * (c + 1) + 2 + (4 * m + 2)) + ((3 * m - 1) * c - (5 * m + 5)) := by
    have h3m : 1 ≤ 3 * m := by omega
    have h1m : 5 * m + 5 ≤ (3 * m - 1) * c := by zify [h3m]; nlinarith
    have h2m : (m + 1) * (c + 1) + 2 + (4 * m + 2) = (m + 1) * c + (5 * m + 5) := by ring
    have h3m_eq : (m + 1) * c + (3 * m - 1) * c = c * (4 * m) := by zify [h3m]; ring
    omega
  rw [hexp, pow_add] at h5
  have h6 : (M : ℝ) ^ ((m + 1) * (c + 1) + 2 + (4 * m + 2)) * (M : ℝ) ^ ((3 * m - 1) * c - (5 * m + 5)) <
      (M : ℝ) ^ ((m + 1) * (c + 1) + 2 + (4 * m + 2)) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m)) := by
    simpa only [mul_comm (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m))] using h5
  exact lt_of_mul_lt_mul_left h6 (by positivity)

private theorem master_b2_core_t28m1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r M e b c m : ℕ} {KN : ℝ}
    (hq : q.Prime) (hr : r.Prime) (hM : M.Prime) (hq3 : 3 ≤ q)
    (hm : 5 ≤ m) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hσ : σ 1 (q ^ (2 * e)) = r ^ b * M ^ c)
    (hq4_lt_r : (q : ℝ) ^ 4 < (r : ℝ) ^ b * (M : ℝ) ^ c)
    (hKN : K (1 / ((2 * m : ℕ) : ℝ)) ≤ KN) :
    (M : ℝ) ^ ((3 * m - 1) * c - (4 * m + 2)) < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) := by
  have hKN_pos : 0 < KN := lt_of_lt_of_le (hABC (1 / ((2 * m : ℕ) : ℝ)) (by positivity)).1 hKN
  have hr_1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr.one_le
  have hrad : radical (1 * ((q - 1) * (r ^ b * M ^ c)) * q ^ (2 * e + 1)) ≤ q * (q - 1) * r * M := by
    refine radical_le_of_dvd_t28m1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq.pos (by omega)) hr.pos) hM.pos) fun p hp ↦ ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hd
    rcases hp_p.dvd_mul.mp hd with h1 | h2
    · rcases hp_p.dvd_mul.mp h1 with hq1 | hrMc
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1 q) r) M
      · rcases hp_p.dvd_mul.mp hrMc with hrr | hMc
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hrr) _) M
        · exact dvd_mul_of_dvd_right (hp_p.dvd_of_dvd_pow hMc) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp_p.dvd_of_dvd_pow h2) _) r) M
  have hR_le : ((q * (q - 1) * r * M : ℕ) : ℝ) ≤ (q : ℝ) ^ 2 * (r : ℝ) * (M : ℝ) := by
    have : q * (q - 1) * r * M ≤ q ^ 2 * r * M := by
      calc q * (q - 1) * r * M ≤ q * q * r * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_right r (Nat.mul_le_mul_left q (Nat.sub_le q 1)))
        _ = q ^ 2 * r * M := by ring
    exact_mod_cast this
  have h1 := master_step_abc_t28m1 K hABC hq hr hM hq3 (by omega) hσ hrad hKN
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h1
  have h2 : ((q * (q - 1) * r * M : ℕ) : ℝ) ^ (4 * m + 2) ≤
      (q : ℝ) ^ (4 * m) * (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2)) := by
    calc ((q * (q - 1) * r * M : ℕ) : ℝ) ^ (4 * m + 2)
        ≤ ((q : ℝ) ^ 2 * (r : ℝ) * (M : ℝ)) ^ (4 * m + 2) := pow_le_pow_left₀ (by positivity) hR_le _
      _ = (q : ℝ) ^ (2 * (4 * m + 2)) * (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2) := by
          rw [mul_pow, mul_pow, ← pow_mul]
      _ = (q : ℝ) ^ (4 * m) * (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2)) := by
          have hq_sp : (q : ℝ) ^ (2 * (4 * m + 2)) = (q : ℝ) ^ (4 * m) * ((q : ℝ) ^ 4) ^ (m + 1) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [hq_sp]; ring
  have hq4_pow : ((q : ℝ) ^ 4) ^ (m + 1) ≤ (r : ℝ) ^ ((m + 1) * b) * (M : ℝ) ^ ((m + 1) * c) := by
    calc ((q : ℝ) ^ 4) ^ (m + 1) ≤ ((r : ℝ) ^ b * (M : ℝ) ^ c) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) hq4_lt_r.le (m + 1)
      _ = (r : ℝ) ^ ((m + 1) * b) * (M : ℝ) ^ ((m + 1) * c) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b, mul_comm c]
  have h3 := lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (q : ℝ) ^ (4 * m) * ((r : ℝ) ^ (b * (4 * m)) * (M : ℝ) ^ (c * (4 * m))) <
      (q : ℝ) ^ (4 * m) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
        ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2)))) := by
    calc (q : ℝ) ^ (4 * m) * ((r : ℝ) ^ (b * (4 * m)) * (M : ℝ) ^ (c * (4 * m)))
        = (q : ℝ) ^ (4 * m) * (r : ℝ) ^ (b * (4 * m)) * (M : ℝ) ^ (c * (4 * m)) := by ring
      _ < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * (((q : ℝ) ^ 4) ^ (m + 1) * (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2))) := h3
      _ ≤ ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((q : ℝ) ^ (4 * m) * (((r : ℝ) ^ ((m + 1) * b) * (M : ℝ) ^ ((m + 1) * c)) *
              (r : ℝ) ^ (4 * m + 2) * (M : ℝ) ^ (4 * m + 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq4_pow (by positivity))
              (by positivity)) (by positivity)) (by positivity)
      _ = (q : ℝ) ^ (4 * m) * (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2)))) := by
          rw [pow_add, pow_add]; ring
  have h5 := lt_of_mul_lt_mul_left h4 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (4 * m))
  have hexp_b : (m + 1) * b + (4 * m + 2) ≤ b * (4 * m) := by nlinarith
  have hexp_c : c * (4 * m) = ((m + 1) * c + (4 * m + 2)) + ((3 * m - 1) * c - (4 * m + 2)) := by
    have h3m : 1 ≤ 3 * m := by omega
    have h1m : 4 * m + 2 ≤ (3 * m - 1) * c := by zify [h3m]; nlinarith
    have h2m : (m + 1) * c + (3 * m - 1) * c = c * (4 * m) := by zify [h3m]; ring
    omega
  have hr_le : (r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) ≤ (r : ℝ) ^ (b * (4 * m)) :=
    pow_le_pow_right₀ hr_1 hexp_b
  have h6 : ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) *
      (M : ℝ) ^ ((3 * m - 1) * c - (4 * m + 2)) <
      ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) *
      (((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m)) := by
    calc ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) *
          (M : ℝ) ^ ((3 * m - 1) * c - (4 * m + 2))
        = (r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ (c * (4 * m)) := by rw [hexp_c, pow_add]; ring
      _ ≤ (r : ℝ) ^ (b * (4 * m)) * (M : ℝ) ^ (c * (4 * m)) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ < ((3 : ℝ) / 2) ^ (4 * m) * KN ^ (4 * m) *
            ((r : ℝ) ^ ((m + 1) * b + (4 * m + 2)) * (M : ℝ) ^ ((m + 1) * c + (4 * m + 2))) := h5
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h6 (by positivity)

/-! ### Thm 1 : Master `c ≥ 2` Theorem (`N = 24` & `N = 96`) -/

/-- **[T28a — Thm 1 : Master `c ≥ 2` Theorem (`N = 24` et `N = 96`)]** :
Pour `q, r, M` premiers avec `3 ≤ q`, `q < M`, `r < M`, `1 ≤ e`, `2 ≤ c` et
`σ 1 (q ^ (2 * e)) = r ^ b * M ^ c`, on a sous `EffectiveABCConjectureStmt K` seul :
`(q * r * M : ℝ) < 9 ^ 21 * max (K (1 / 24)) 1 ^ 29` et `(q * r * M : ℝ) < max (K (1 / 96)) 1 ^ 17`. -/
theorem master_sigma_max_val_ge_two_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q r M e b c : ℕ} (hq : q.Prime) (hr : r.Prime) (hM : M.Prime)
    (hq3 : 3 ≤ q) (hqM : q < M) (hrM : r < M)
    (he : 1 ≤ e) (hc : 2 ≤ c) (hσ : σ 1 (q ^ (2 * e)) = r ^ b * M ^ c) :
    ((q * r * M : ℕ) : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 ∧
    ((q * r * M : ℕ) : ℝ) < (max (K (1 / 96)) 1) ^ 17 := by
  have hK10_24 : (10 : ℝ) < K (1 / (24 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 24 (by decide)
  have hK10_96 : (10 : ℝ) < K (1 / (96 : ℝ)) := by
    simpa only [Nat.cast_ofNat] using (abc_witness_seven_and_ten_lt_K K hABC).2 96 (by decide)
  set K0 : ℝ := max (K (1 / 24)) 1
  set K96 : ℝ := max (K (1 / 96)) 1
  have hK0_10 : (10 : ℝ) < K0 := lt_of_lt_of_le hK10_24 (le_max_left _ _)
  have hK96_10 : (10 : ℝ) < K96 := lt_of_lt_of_le hK10_96 (le_max_left _ _)
  have hK0_1 : (1 : ℝ) ≤ K0 := by linarith
  have hK96_1 : (1 : ℝ) ≤ K96 := by linarith
  have hM_1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM.one_le
  have hqrM_lt : q * r * M < M ^ 3 := by
    have h1 : q * r < M * M := Nat.mul_lt_mul'' hqM hrM
    calc q * r * M < M * M * M := Nat.mul_lt_mul_of_pos_right h1 hM.pos
      _ = M ^ 3 := by ring
  have hqrM_lt_r : ((q * r * M : ℕ) : ℝ) < (M : ℝ) ^ 3 := by exact_mod_cast hqrM_lt
  have hq2e_lt : q ^ (2 * e) < r ^ b * M ^ c := hσ ▸ pow_lt_sigma_t28m1 hq (by omega)
  have hM3_small : M ≤ 11 →
      ((q * r * M : ℕ) : ℝ) < (9 ^ 21 : ℝ) * K0 ^ 29 ∧ ((q * r * M : ℕ) : ℝ) < K96 ^ 17 := by
    intro hM11
    have hlt104 : ((q * r * M : ℕ) : ℝ) < 10 ^ 4 := by
      have : q * r * M < 10 ^ 4 := lt_of_lt_of_le hqrM_lt (le_trans (Nat.pow_le_pow_left hM11 3) (by decide))
      exact_mod_cast this
    constructor
    · calc ((q * r * M : ℕ) : ℝ) < 10 ^ 4 := hlt104
        _ < K0 ^ 4 := pow_lt_pow_left₀ hK0_10 (by norm_num) (by decide)
        _ ≤ K0 ^ 29 := pow_le_pow_right₀ hK0_1 (by decide)
        _ ≤ (9 ^ 21 : ℝ) * K0 ^ 29 := le_mul_of_one_le_left (by positivity) (by norm_num)
    · calc ((q * r * M : ℕ) : ℝ) < 10 ^ 4 := hlt104
        _ < K96 ^ 4 := pow_lt_pow_left₀ hK96_10 (by norm_num) (by decide)
        _ ≤ K96 ^ 17 := pow_le_pow_right₀ hK96_1 (by decide)
  have he2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 1 := by omega
    rw [he1, mul_one, sigma_one_prime_pow hq] at hσ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hσ
    have hM2_le : M ^ 2 ≤ r ^ b * M ^ c := by
      have h1 : 1 ≤ r ^ b := Nat.one_le_pow _ _ hr.pos
      have h2 : M ^ 2 ≤ M ^ c := Nat.pow_le_pow_right hM.pos hc
      nlinarith
    have hq2_lt : q ^ 2 + q + 1 < M ^ 2 := by nlinarith
    omega
  have hq4_lt : q ^ 4 < r ^ b * M ^ c :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos (by omega : 4 ≤ 2 * e)) hq2e_lt
  have hq4_lt_r : (q : ℝ) ^ 4 < (r : ℝ) ^ b * (M : ℝ) ^ c := by exact_mod_cast hq4_lt
  have h32_48 : ((3 : ℝ) / 2) ^ 48 < 10 ^ 9 := by norm_num
  have h32_192 : ((3 : ℝ) / 2) ^ 192 < 10 ^ 34 := by norm_num
  have h32_144 : ((3 : ℝ) / 2) ^ 144 < (9 ^ 21 : ℝ) ^ 5 := by norm_num
  have hK24_le : K (1 / ((2 * 12 : ℕ) : ℝ)) ≤ K0 := by
    have : ((2 * 12 : ℕ) : ℝ) = 24 := by norm_num
    rw [this]; exact le_max_left _ _
  have hK96_le : K (1 / ((2 * 48 : ℕ) : ℝ)) ≤ K96 := by
    have : ((2 * 48 : ℕ) : ℝ) = 96 := by norm_num
    rw [this]; exact le_max_left _ _
  rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
  · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
    · rw [pow_zero, one_mul] at hσ
      have hq3_eq : q = 3 := by
        by_contra hne3
        have hq5 : 5 ≤ q := by
          have hne4 : q ≠ 4 := fun h4 ↦ by rw [h4] at hq; exact (by decide : ¬ Nat.Prime 4) hq
          omega
        exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq hq5 ⟨e, rfl⟩ (by omega)
          (by simpa only [Nat.add_sub_cancel] using hσ)
      subst hq3_eq
      rcases sq_sigma_three_pow_even_iff.mp hσ with ⟨h0, _⟩ | ⟨_, hM11⟩
      · omega
      · exact hM3_small (by omega)
    · have hq4_M : (q : ℝ) ^ 4 < (M : ℝ) ^ c := by simpa only [pow_zero, one_mul] using hq4_lt_r
      constructor
      · have h24 := master_b0_core_t28m1 K hABC hq hr hM hq3 (by decide : 1 ≤ 12) hc3 hσ hq4_M hK24_le
        have h55 : (M : ℝ) ^ 55 < K0 ^ 57 := by
          calc (M : ℝ) ^ 55 ≤ (M : ℝ) ^ ((3 * 12 - 1) * c - (4 * 12 + 2)) := pow_le_pow_right₀ hM_1 (by omega)
            _ < ((3 : ℝ) / 2) ^ 48 * K0 ^ 48 := h24
            _ < 10 ^ 9 * K0 ^ 48 := mul_lt_mul_of_pos_right h32_48 (by positivity)
            _ < K0 ^ 9 * K0 ^ 48 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK0_10 (by norm_num) (by decide)) (by positivity)
            _ = K0 ^ 57 := pow_add_eq_t28m1 (by decide)
        have hM3 : (M : ℝ) ^ 3 < K0 ^ 4 := by
          refine lt_of_pow_lt_pow_left₀ 55 (by positivity) ?_
          calc ((M : ℝ) ^ 3) ^ 55 = ((M : ℝ) ^ 55) ^ 3 := by rw [← pow_mul, ← pow_mul]
            _ < (K0 ^ 57) ^ 3 := pow_lt_pow_left₀ h55 (by positivity) (by decide)
            _ = K0 ^ 171 := pow_mul_eq_t28m1 (by decide)
            _ ≤ K0 ^ 220 := pow_le_pow_right₀ hK0_1 (by decide)
            _ = (K0 ^ 4) ^ 55 := (pow_mul_eq_t28m1 (by decide)).symm
        calc ((q * r * M : ℕ) : ℝ) < (M : ℝ) ^ 3 := hqrM_lt_r
          _ < K0 ^ 4 := hM3
          _ ≤ K0 ^ 29 := pow_le_pow_right₀ hK0_1 (by decide)
          _ ≤ (9 ^ 21 : ℝ) * K0 ^ 29 := le_mul_of_one_le_left (by positivity) (by norm_num)
      · have h96 := master_b0_core_t28m1 K hABC hq hr hM hq3 (by decide : 1 ≤ 48) hc3 hσ hq4_M hK96_le
        have h235 : (M : ℝ) ^ 235 < K96 ^ 226 := by
          calc (M : ℝ) ^ 235 ≤ (M : ℝ) ^ ((3 * 48 - 1) * c - (4 * 48 + 2)) := pow_le_pow_right₀ hM_1 (by omega)
            _ < ((3 : ℝ) / 2) ^ 192 * K96 ^ 192 := h96
            _ < 10 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right h32_192 (by positivity)
            _ < K96 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK96_10 (by norm_num) (by decide)) (by positivity)
            _ = K96 ^ 226 := pow_add_eq_t28m1 (by decide)
        have hM3 : (M : ℝ) ^ 3 < K96 ^ 17 := by
          refine lt_of_pow_lt_pow_left₀ 235 (by positivity) ?_
          calc ((M : ℝ) ^ 3) ^ 235 = ((M : ℝ) ^ 235) ^ 3 := by rw [← pow_mul, ← pow_mul]
            _ < (K96 ^ 226) ^ 3 := pow_lt_pow_left₀ h235 (by positivity) (by decide)
            _ = K96 ^ 678 := pow_mul_eq_t28m1 (by decide)
            _ ≤ K96 ^ 3995 := pow_le_pow_right₀ hK96_1 (by decide)
            _ = (K96 ^ 17) ^ 235 := (pow_mul_eq_t28m1 (by decide)).symm
        exact lt_trans hqrM_lt_r hM3
  · have hq4_M : (q : ℝ) ^ 4 < (M : ℝ) ^ (c + 1) := by
      rw [pow_one] at hq4_lt_r
      calc (q : ℝ) ^ 4 < (r : ℝ) * (M : ℝ) ^ c := hq4_lt_r
        _ < (M : ℝ) * (M : ℝ) ^ c := mul_lt_mul_of_pos_right (by exact_mod_cast hrM) (by positivity)
        _ = (M : ℝ) ^ (c + 1) := (pow_succ' (M : ℝ) c).symm
    constructor
    · have h24 := master_b1_core_t28m1 K hABC hq hr hM hq3 hrM (by decide : 8 ≤ 12) hc hσ hq4_M hK24_le
      have hM5 : (M : ℝ) ^ 5 < ((3 : ℝ) / 2) ^ 48 * K0 ^ 48 :=
        lt_of_le_of_lt (pow_le_pow_right₀ hM_1 (by omega)) h24
      have hM3 : (M : ℝ) ^ 3 < (9 ^ 21 : ℝ) * K0 ^ 29 := by
        refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
        calc ((M : ℝ) ^ 3) ^ 5 = ((M : ℝ) ^ 5) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ < (((3 : ℝ) / 2) ^ 48 * K0 ^ 48) ^ 3 := pow_lt_pow_left₀ hM5 (by positivity) (by decide)
          _ = ((3 : ℝ) / 2) ^ 144 * K0 ^ 144 := by rw [mul_pow, ← pow_mul, ← pow_mul]
          _ < (9 ^ 21 : ℝ) ^ 5 * K0 ^ 144 := mul_lt_mul_of_pos_right h32_144 (by positivity)
          _ ≤ (9 ^ 21 : ℝ) ^ 5 * K0 ^ 145 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK0_1 (by decide)) (by positivity)
          _ = ((9 ^ 21 : ℝ) * K0 ^ 29) ^ 5 := by rw [mul_pow, pow_mul_eq_t28m1 (by decide : 29 * 5 = 145)]
      exact lt_trans hqrM_lt_r hM3
    · have h96 := master_b1_core_t28m1 K hABC hq hr hM hq3 hrM (by decide : 8 ≤ 48) hc hσ hq4_M hK96_le
      have hM41 : (M : ℝ) ^ 41 < K96 ^ 226 := by
        calc (M : ℝ) ^ 41 ≤ (M : ℝ) ^ ((3 * 48 - 1) * c - (5 * 48 + 5)) := pow_le_pow_right₀ hM_1 (by omega)
          _ < ((3 : ℝ) / 2) ^ 192 * K96 ^ 192 := h96
          _ < 10 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right h32_192 (by positivity)
          _ < K96 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK96_10 (by norm_num) (by decide)) (by positivity)
          _ = K96 ^ 226 := pow_add_eq_t28m1 (by decide)
      have hM3 : (M : ℝ) ^ 3 < K96 ^ 17 := by
        refine lt_of_pow_lt_pow_left₀ 41 (by positivity) ?_
        calc ((M : ℝ) ^ 3) ^ 41 = ((M : ℝ) ^ 41) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ < (K96 ^ 226) ^ 3 := pow_lt_pow_left₀ hM41 (by positivity) (by decide)
          _ = K96 ^ 678 := pow_mul_eq_t28m1 (by decide)
          _ ≤ K96 ^ 697 := pow_le_pow_right₀ hK96_1 (by decide)
          _ = (K96 ^ 17) ^ 41 := (pow_mul_eq_t28m1 (by decide)).symm
      exact lt_trans hqrM_lt_r hM3
  · constructor
    · have h24 := master_b2_core_t28m1 K hABC hq hr hM hq3 (by decide : 5 ≤ 12) hb2 hc hσ hq4_lt_r hK24_le
      have h20 : (M : ℝ) ^ 20 < K0 ^ 57 := by
        calc (M : ℝ) ^ 20 ≤ (M : ℝ) ^ ((3 * 12 - 1) * c - (4 * 12 + 2)) := pow_le_pow_right₀ hM_1 (by omega)
          _ < ((3 : ℝ) / 2) ^ 48 * K0 ^ 48 := h24
          _ < 10 ^ 9 * K0 ^ 48 := mul_lt_mul_of_pos_right h32_48 (by positivity)
          _ < K0 ^ 9 * K0 ^ 48 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK0_10 (by norm_num) (by decide)) (by positivity)
          _ = K0 ^ 57 := pow_add_eq_t28m1 (by decide)
      have hM3 : (M : ℝ) ^ 3 < K0 ^ 9 := by
        refine lt_of_pow_lt_pow_left₀ 20 (by positivity) ?_
        calc ((M : ℝ) ^ 3) ^ 20 = ((M : ℝ) ^ 20) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ < (K0 ^ 57) ^ 3 := pow_lt_pow_left₀ h20 (by positivity) (by decide)
          _ = K0 ^ 171 := pow_mul_eq_t28m1 (by decide)
          _ ≤ K0 ^ 180 := pow_le_pow_right₀ hK0_1 (by decide)
          _ = (K0 ^ 9) ^ 20 := (pow_mul_eq_t28m1 (by decide)).symm
      calc ((q * r * M : ℕ) : ℝ) < (M : ℝ) ^ 3 := hqrM_lt_r
        _ < K0 ^ 9 := hM3
        _ ≤ K0 ^ 29 := pow_le_pow_right₀ hK0_1 (by decide)
        _ ≤ (9 ^ 21 : ℝ) * K0 ^ 29 := le_mul_of_one_le_left (by positivity) (by norm_num)
    · have h96 := master_b2_core_t28m1 K hABC hq hr hM hq3 (by decide : 5 ≤ 48) hb2 hc hσ hq4_lt_r hK96_le
      have h92 : (M : ℝ) ^ 92 < K96 ^ 226 := by
        calc (M : ℝ) ^ 92 ≤ (M : ℝ) ^ ((3 * 48 - 1) * c - (4 * 48 + 2)) := pow_le_pow_right₀ hM_1 (by omega)
          _ < ((3 : ℝ) / 2) ^ 192 * K96 ^ 192 := h96
          _ < 10 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right h32_192 (by positivity)
          _ < K96 ^ 34 * K96 ^ 192 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hK96_10 (by norm_num) (by decide)) (by positivity)
          _ = K96 ^ 226 := pow_add_eq_t28m1 (by decide)
      have hM3 : (M : ℝ) ^ 3 < K96 ^ 17 := by
        refine lt_of_pow_lt_pow_left₀ 92 (by positivity) ?_
        calc ((M : ℝ) ^ 3) ^ 92 = ((M : ℝ) ^ 92) ^ 3 := by rw [← pow_mul, ← pow_mul]
          _ < (K96 ^ 226) ^ 3 := pow_lt_pow_left₀ h92 (by positivity) (by decide)
          _ = K96 ^ 678 := pow_mul_eq_t28m1 (by decide)
          _ ≤ K96 ^ 1564 := pow_le_pow_right₀ hK96_1 (by decide)
          _ = (K96 ^ 17) ^ 92 := (pow_mul_eq_t28m1 (by decide)).symm
      exact lt_trans hqrM_lt_r hM3

/-! ### Helper pour Thm 2 (`q₀ ∣ P.v → g = q₀^2 - q₀ - 1`) -/

private theorem q0_dvd_v_eq_q0_sq_sub_t28m1
    {n q₀ e₀ g : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀_p : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀) (he₀_pos : 1 ≤ e₀) (hg_pos : 0 < g)
    (hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀))) (hg_lt : g < q₀ ^ 2) (hqv : q₀ ∣ P.v) :
    g = q₀ ^ 2 - q₀ - 1 := by
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
      zero_add, add_comm] using h
  have hq0_sq_p1 : q₀ ^ 2 ∣ P.p + 1 := hp1_eq ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqv 2) _
  have hσ_split : σ 1 (q₀ ^ (2 * e₀)) = 1 + q₀ + q₀ ^ 2 * σ 1 (q₀ ^ (2 * e₀ - 2)) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
    have h2 := one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀ - 2)
    have hpow : q₀ ^ (2 * e₀ + 1) = q₀ ^ 2 * q₀ ^ (2 * e₀ - 2 + 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul : (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) =
        (q₀ - 1) * (1 + q₀ + q₀ ^ 2 * σ 1 (q₀ ^ (2 * e₀ - 2))) := by
      zify [hq₀_p.one_le] at h1 h2 ⊢
      have hpowz : (q₀ : ℤ) ^ (2 * e₀ + 1) = (q₀ : ℤ) ^ 2 * (q₀ : ℤ) ^ (2 * e₀ - 2 + 1) := by
        exact_mod_cast hpow
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hdiff : (P.p + 1) * g = (g + q₀ + 1) + q₀ ^ 2 * σ 1 (q₀ ^ (2 * e₀ - 2)) := by
    have h1 : (P.p + 1) * g = P.p * g + g := by ring
    rw [h1, hpg, hσ_split]; ring
  have hq0_sq_sum : q₀ ^ 2 ∣ g + q₀ + 1 := by
    have hd1 : q₀ ^ 2 ∣ (P.p + 1) * g := dvd_mul_of_dvd_left hq0_sq_p1 g
    rw [hdiff] at hd1
    exact (Nat.dvd_add_left (dvd_mul_right (q₀ ^ 2) _)).mp hd1
  rcases hq0_sq_sum with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this, mul_zero] at hk; omega
  have hk_lt2 : k < 2 := by
    by_contra hge2
    have : 2 * q₀ ^ 2 ≤ q₀ ^ 2 * k := by nlinarith
    nlinarith
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  omega

/-! ### Thm 2 : Miracle Produit Universel `100 % ℕ` & `g < q₀^2`, `q₀ ∣ P.v → g = q₀^2 - q₀ - 1` -/

/-- **[T28a — Thm 2 : Miracle Produit Universel `100 % ℕ` (`ω(d) = 3, q₀ = q_max`, tout `e₀, g ≥ 1`)]** :
Pour `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}` (`q₁ < q₂ < q₀`), tout `e₀ ≥ 1` et tout `g ≥ 1` :
factorisation de `g, σ(q₁^(2e₁)), σ(q₂^(2e₂))`, `1 ≤ a₀ + b₀`,
`g * q₁^(2e₁ - g₁ - b₁) * q₂^(2e₂ - g₂ - a₂) < q₀^(a₀ + b₀)`, et dès que `a₀ + b₀ ≤ 2` :
`g < q₀^2` et `q₀ ∣ P.v → g = q₀^2 - q₀ - 1`. -/
theorem omega_three_q0_max_universal_product_miracle_pure_nat
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let _e₀ := P.m.factorization q₀
    let e₁ := P.m.factorization q₁
    let e₂ := P.m.factorization q₂
    let g := eulerGeneratorCofactor P q₀
    let a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
    let b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
    let a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
    let b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
    let g₁ := g.factorization q₁
    let g₂ := g.factorization q₂
    g = q₁ ^ g₁ * q₂ ^ g₂ ∧
    σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ ∧
    σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ ∧
    g₁ + b₁ ≤ 2 * e₁ ∧ g₂ + a₂ ≤ 2 * e₂ ∧
    1 ≤ a₀ + b₀ ∧
    g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) < q₀ ^ (a₀ + b₀) ∧
    (a₀ + b₀ ≤ 2 → g < q₀ ^ 2 ∧ (q₀ ∣ P.v → g = q₀ ^ 2 - q₀ - 1)) := by
  intro e₀ e₁ e₂ g a₀ b₀ a₂ b₁ g₁ g₂
  have hd_pos : 0 < P.index := index_pos_t28m1 P
  have hd_odd := index_odd_t28m1 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hq₁_m, he₁_pos⟩ := prime_dvd_m_of_dvd_index_t28m1 P hq₁_d
  obtain ⟨hq₂_m, he₂_pos⟩ := prime_dvd_m_of_dvd_index_t28m1 P hq₂_d
  have he₀_pos : 1 ≤ e₀ := (hq₀_p.dvd_iff_one_le_factorization (m_pos_t28m1 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  have hd_eq : P.index = g * σ 1 (nonGeneratorPart P q₀ ^ 2) := hstruct.2.2.2.2.1
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hq₁_m₀ : q₁ ∈ (nonGeneratorPart P q₀).primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨by omega, hq₁_m⟩
  have hq₂_m₀ : q₂ ∈ (nonGeneratorPart P q₀).primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨by omega, hq₂_m⟩
  have hfm1 : (nonGeneratorPart P q₀).factorization q₁ = e₁ := hm₀_fact q₁ hq₁_m₀
  have hfm2 : (nonGeneratorPart P q₀).factorization q₂ = e₂ := hm₀_fact q₂ hq₂_m₀
  have hjoint_dvd : g * σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := by
    set m₀ := nonGeneratorPart P q₀
    set A₁ := q₁ ^ (2 * e₁)
    set A₂ := q₂ ^ (2 * e₂)
    have hA1 : A₁ ∣ m₀ ^ 2 := by
      dsimp only [A₁]; rw [← hfm1, mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ q₁) 2
    have hA2 : A₂ ∣ m₀ ^ 2 := by
      dsimp only [A₂]; rw [← hfm2, mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd m₀ q₂) 2
    have hcop12 : Nat.Coprime A₁ A₂ := ((Nat.coprime_primes hq₁_p hq₂_p).mpr (by omega)).pow _ _
    have hA12 : A₁ * A₂ ∣ m₀ ^ 2 := hcop12.mul_dvd_of_dvd_of_dvd hA1 hA2
    set B := m₀ ^ 2 / (A₁ * A₂)
    have hm₀2 : m₀ ^ 2 = A₁ * A₂ * B := (Nat.mul_div_cancel' hA12).symm
    have hcop_AB : Nat.Coprime (A₁ * A₂) B := by
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.pow_left _ (hq₁_p.coprime_iff_not_dvd.mpr fun hqB ↦ ?_)
        have h1 : A₁ * q₁ ∣ m₀ ^ 2 := by
          rw [hm₀2]; exact ⟨A₂ * (B / q₁), by
            have := Nat.mul_div_cancel' hqB
            calc A₁ * A₂ * B = A₁ * A₂ * (q₁ * (B / q₁)) := by rw [this]
              _ = A₁ * q₁ * (A₂ * (B / q₁)) := by ring⟩
        have hv := (hq₁_p.pow_dvd_iff_le_factorization (pow_pos hm₀_pos 2).ne').mp
          (by rwa [← pow_succ] at h1)
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfm1] at hv; omega
      · refine Nat.Coprime.pow_left _ (hq₂_p.coprime_iff_not_dvd.mpr fun hqB ↦ ?_)
        have h1 : A₂ * q₂ ∣ m₀ ^ 2 := by
          rw [hm₀2]; exact ⟨A₁ * (B / q₂), by
            have := Nat.mul_div_cancel' hqB
            calc A₁ * A₂ * B = A₁ * A₂ * (q₂ * (B / q₂)) := by rw [this]
              _ = A₂ * q₂ * (A₁ * (B / q₂)) := by ring⟩
        have hv := (hq₂_p.pow_dvd_iff_le_factorization (pow_pos hm₀_pos 2).ne').mp
          (by rwa [← pow_succ] at h1)
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hfm2] at hv; omega
    have hσ_eq : σ 1 (m₀ ^ 2) = σ 1 A₁ * σ 1 A₂ * σ 1 B := by
      rw [hm₀2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_AB,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop12]
    rw [hd_eq, hσ_eq]
    exact ⟨σ 1 B, by ring⟩
  have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := sigma_prime_pow_pos_t28m1 hq₁_p _
  have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := sigma_prime_pow_pos_t28m1 hq₂_p _
  have hd_le_2m : ∀ q : ℕ, P.index.factorization q ≤ 2 * P.m.factorization q := by
    intro q
    have hd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    have hle := (Nat.factorization_le_iff_dvd hd_pos.ne' (pow_pos (m_pos_t28m1 P) 2).ne').mpr hd_m2 q
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
  have hprod_le : ∀ q : ℕ,
      g.factorization q + (σ 1 (q₁ ^ (2 * e₁))).factorization q + (σ 1 (q₂ ^ (2 * e₂))).factorization q ≤
      P.index.factorization q := by
    intro q
    have hle := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.mul_pos hg_pos hσ1_pos) hσ2_pos).ne' hd_pos.ne').mpr hjoint_dvd q
    rwa [Nat.factorization_mul (Nat.mul_pos hg_pos hσ1_pos).ne' hσ2_pos.ne',
      Nat.factorization_mul hg_pos.ne' hσ1_pos.ne', add_apply, add_apply] at hle
  have hg1b1 : g₁ + b₁ ≤ 2 * e₁ := le_trans (by have := hprod_le q₁; omega) (hd_le_2m q₁)
  have hg2a2 : g₂ + a₂ ≤ 2 * e₂ := le_trans (by have := hprod_le q₂; omega) (hd_le_2m q₂)
  have hg_eq : g = q₁ ^ g₁ * q₂ ^ g₂ := by
    refine prime_pow_factorization_eq_t28m1 hg_pos hq₁_p hq₂_p (by omega) fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_g := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_g hstruct.2.2.2.2.2.1, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exfalso
      have hr_σ : r ∣ σ 1 (r ^ (2 * e₀)) := hpg ▸ dvd_mul_of_dvd_right hr_g P.p
      exact hq₀_p.not_dvd_one (by
        rw [← (coprime_prime_sigma_one_prime_pow hq₀_p (2 * e₀)).gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hr_σ)
  have hσ1_eq : σ 1 (q₁ ^ (2 * e₁)) = q₂ ^ a₂ * q₀ ^ a₀ := by
    refine prime_pow_factorization_eq_t28m1 hσ1_pos hq₂_p hq₀_p (by omega) fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr_p, dvd_trans hr_σ (dvd_trans ⟨g * σ 1 (q₂ ^ (2 * e₂)), by ring⟩ hjoint_dvd), hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exfalso
      exact hq₁_p.not_dvd_one (by
        rw [← (coprime_prime_sigma_one_prime_pow hq₁_p (2 * e₁)).gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hσ2_eq : σ 1 (q₂ ^ (2 * e₂)) = q₁ ^ b₁ * q₀ ^ b₀ := by
    refine prime_pow_factorization_eq_t28m1 hσ2_pos hq₁_p hq₀_p (by omega) fun r hr ↦ ?_
    have hr_p := Nat.prime_of_mem_primeFactors hr
    have hr_σ := Nat.dvd_of_mem_primeFactors hr
    have hr_d : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr_p, dvd_trans hr_σ (dvd_trans ⟨g * σ 1 (q₁ ^ (2 * e₁)), by ring⟩ hjoint_dvd), hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exfalso
      exact hq₂_p.not_dvd_one (by
        rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hr_σ)
    · exact dvd_mul_left _ _
  have hmiracle : g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) < q₀ ^ (a₀ + b₀) := by
    have hlt1 : q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) := pow_lt_sigma_t28m1 hq₁_p (by omega)
    have hlt2 : q₂ ^ (2 * e₂) < σ 1 (q₂ ^ (2 * e₂)) := pow_lt_sigma_t28m1 hq₂_p (by omega)
    have hlt12 : q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂) < σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) :=
      Nat.mul_lt_mul'' hlt1 hlt2
    have hpos_L : 0 < g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) :=
      Nat.mul_pos (Nat.mul_pos hg_pos (pow_pos hq₁_p.pos _)) (pow_pos hq₂_p.pos _)
    have hmul_lt := Nat.mul_lt_mul_of_pos_left hlt12 hpos_L
    have heq_rhs : g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) *
        (σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂))) =
        q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂) * q₀ ^ (a₀ + b₀) := by
      have h1 : g₁ + b₁ + (2 * e₁ - g₁ - b₁) = 2 * e₁ := by omega
      have h2 : g₂ + a₂ + (2 * e₂ - g₂ - a₂) = 2 * e₂ := by omega
      conv_lhs => rw [hg_eq, hσ1_eq, hσ2_eq]
      calc q₁ ^ g₁ * q₂ ^ g₂ * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) *
              (q₂ ^ a₂ * q₀ ^ a₀ * (q₁ ^ b₁ * q₀ ^ b₀))
          = (q₁ ^ g₁ * q₁ ^ b₁ * q₁ ^ (2 * e₁ - g₁ - b₁)) *
              (q₂ ^ g₂ * q₂ ^ a₂ * q₂ ^ (2 * e₂ - g₂ - a₂)) * (q₀ ^ a₀ * q₀ ^ b₀) := by ring
        _ = q₁ ^ (g₁ + b₁ + (2 * e₁ - g₁ - b₁)) *
              q₂ ^ (g₂ + a₂ + (2 * e₂ - g₂ - a₂)) * q₀ ^ (a₀ + b₀) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ = q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂) * q₀ ^ (a₀ + b₀) := by rw [h1, h2]
    rw [heq_rhs] at hmul_lt
    have hmul_lt2 : (q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂)) *
        (g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂)) <
        (q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂)) * q₀ ^ (a₀ + b₀) := by
      simpa only [mul_comm (q₁ ^ (2 * e₁) * q₂ ^ (2 * e₂))] using hmul_lt
    exact Nat.lt_of_mul_lt_mul_left hmul_lt2
  have ha0b0_pos : 1 ≤ a₀ + b₀ := by
    by_contra hz
    have h0 : a₀ + b₀ = 0 := by omega
    rw [h0, pow_zero] at hmiracle
    have hge1 : 1 ≤ g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) :=
      Nat.mul_pos (Nat.mul_pos hg_pos (pow_pos hq₁_p.pos _)) (pow_pos hq₂_p.pos _)
    omega
  refine ⟨hg_eq, hσ1_eq, hσ2_eq, hg1b1, hg2a2, ha0b0_pos, hmiracle, fun hle2 ↦ ?_⟩
  have hg_lt_q02 : g < q₀ ^ 2 := by
    have h1 : g ≤ g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) := by
      have : 1 ≤ q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) :=
        Nat.mul_pos (pow_pos hq₁_p.pos _) (pow_pos hq₂_p.pos _)
      nlinarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hmiracle (Nat.pow_le_pow_right hq₀_p.pos hle2))
  have hq0_ge3 : 3 ≤ q₀ := by
    have hq0_d : q₀ ∈ P.index.primeFactors := by
      rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    have hq0_odd := odd_of_dvd_odd_t28m1 hd_odd (Nat.dvd_of_mem_primeFactors hq0_d)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hq0_odd; omega
  exact ⟨hg_lt_q02, q0_dvd_v_eq_q0_sq_sub_t28m1 P hα1 hq₀_p hq0_ge3 he₀_pos hg_pos hpg hg_lt_q02⟩

/-! ### Thm 3 : Clôture `100 %` de `e₀ = 4, q₀ = q_max` (ALL `g ≥ 1`, ALL `e₁, e₂ ≥ 1`) -/

/-- **[T28a — Thm 3 : Clôture `100 %` de `e₀ = 4, q₀ = q_max` (tout `g ≥ 1`, tout `e₁, e₂ ≥ 1`)]** :
Sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), si `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}`
(`q₁ < q₂ < q₀`) et `P.m.factorization q₀ = 4`, alors
`(radical P.index : ℝ) < 9 ^ 21 * max (K (1 / 24)) 1 ^ 29`. -/
theorem alpha_one_omega_three_q0_max_e0_four_complete_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₁₂ : q₁ < q₂) (hq₂₀ : q₂ < q₀)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₀})
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) :
    (radical P.index : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 := by
  have hd_odd := index_odd_t28m1 hodd P
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf_d]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by
    rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_ge3 : 3 ≤ q₁ := by
    have := odd_of_dvd_odd_t28m1 hd_odd (Nat.dvd_of_mem_primeFactors hq₁_d)
    have := hq₁_p.two_le; have := Nat.odd_iff.mp ‹Odd q₁›; omega
  have hq₂_ge3 : 3 ≤ q₂ := by omega
  obtain ⟨_, he₁_pos⟩ := prime_dvd_m_of_dvd_index_t28m1 P hq₁_d
  obtain ⟨_, he₂_pos⟩ := prime_dvd_m_of_dvd_index_t28m1 P hq₂_d
  have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
    unfold radical
    rw [hpf_d,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, mul_assoc]
  have hrad_q2_eq : radical P.index = q₂ * q₁ * q₀ := by rw [hrad_eq]; ring
  have hmir := omega_three_q0_max_universal_product_miracle_pure_nat
    hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd
  dsimp only at hmir
  set a₀ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀
  set b₀ := (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₀
  by_cases ha0 : 2 ≤ a₀
  · have hm := master_sigma_max_val_ge_two_abc K hABC hq₁_p hq₂_p hq₀_p hq₁_ge3 (by omega) hq₂₀
      he₁_pos ha0 hmir.2.1
    rw [hrad_eq]; exact hm.1
  · by_cases hb0 : 2 ≤ b₀
    · have hm := master_sigma_max_val_ge_two_abc K hABC hq₂_p hq₁_p hq₀_p hq₂_ge3 hq₂₀ (by omega)
        he₂_pos hb0 hmir.2.2.1
      rw [hrad_q2_eq]; exact hm.1
    · have hle2 : a₀ + b₀ ≤ 2 := by omega
      have hg_lt : eulerGeneratorCofactor P q₀ < q₀ ^ 2 := (hmir.2.2.2.2.2.2.2 hle2).1
      have hdich := alpha_one_e0_four_cyclotomic_dichotomy n hodd hperf P hα1 q₀ hq₀ hp_dvd he4
      rcases hdich.2.2 with ⟨hp_phi3, _, _⟩ | ⟨hnp_phi3, hp_phi9, _⟩
      · have hω3 : omega P.index = 3 := by
          unfold omega
          rw [hpf_d,
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
            Finset.card_singleton]
        have hq₀_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀ := by
          intro q hq
          rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> omega
        have hca := (alpha_one_e0_four_case_a_parametric_abc K hABC n 3 hodd hperf P hα1 hω3
          q₀ hq₀ he4 hp_phi3 hq₀_max).2.2.2.2 rfl
        have hM1 : (1 : ℝ) ≤ max (K (1 / 24)) 1 := le_max_right _ _
        calc (radical P.index : ℝ) < (max (K (1 / 24)) 1) ^ 2 := hca
          _ ≤ (max (K (1 / 24)) 1) ^ 29 := pow_le_pow_right₀ hM1 (by decide)
          _ ≤ (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 :=
              le_mul_of_one_le_left (by positivity) (by norm_num)
      · exfalso
        have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
        have hpg : P.p * eulerGeneratorCofactor P q₀ = (q₀ ^ 2 + q₀ + 1) * (q₀ ^ 6 + q₀ ^ 3 + 1) := by
          have h := hstruct.2.1
          rw [he4, show 2 * 4 = 8 by decide, hdich.1] at h
          exact h
        have hcop : Nat.Coprime P.p (q₀ ^ 2 + q₀ + 1) := P.hp_prime.coprime_iff_not_dvd.mpr hnp_phi3
        have hphi3_dvd_g : q₀ ^ 2 + q₀ + 1 ∣ eulerGeneratorCofactor P q₀ :=
          hcop.symm.dvd_of_dvd_mul_left ⟨q₀ ^ 6 + q₀ ^ 3 + 1, hpg⟩
        have hle : q₀ ^ 2 + q₀ + 1 ≤ eulerGeneratorCofactor P q₀ :=
          Nat.le_of_dvd hstruct.1 hphi3_dvd_g
        omega

/-! ### Thm 4 : Pont ZERO-coût `AssemblyStatusV10` (`e₀ = 4, q₀ = q_max` éliminé!) -/

/-- **[T28a — Thm 4 : Pont ZERO-coût `AssemblyStatusV10` (`e₀ = 4, q₀ = q_max` éliminé)]** :
Sur `ResLockCOmegaGe3G1V10` et `ResLockCOmegaGe3GGt1V10`, dès que `9 ^ 21 * M₀ ^ 33 ≤ R`
(déjà présent dans `hR_v10`), `ω(P.index) = 3 ∧ q₀ = q_max ⇒ P.m.factorization q₀ ≠ 4`. -/
theorem assembly_v10_e0_four_q0_max_bridge
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (R K_d M M₀ : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hR : 9 ^ 21 * M₀ ^ 33 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
      omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ ≠ 4) ∧
    (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
      omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ ≠ 4) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hM0_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK_pos hM₀)
  have hM0_r1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM0_ge1
  have hM0_max : max (K (1 / 24)) 1 ≤ (M₀ : ℝ) := max_le hM₀.le hM0_r1
  have hbd_le_R : (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 ≤ (R : ℝ) := by
    calc (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29
        ≤ (9 ^ 21 : ℝ) * (M₀ : ℝ) ^ 29 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM0_max 29) (by positivity)
      _ ≤ (9 ^ 21 : ℝ) * (M₀ : ℝ) ^ 33 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM0_r1 (by decide)) (by positivity)
      _ = ((9 ^ 21 * M₀ ^ 33 : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]; norm_num
      _ ≤ (R : ℝ) := by exact_mod_cast hR
  have hcore : P.α = 1 → R < radical P.index → omega P.index = 3 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) → P.m.factorization q₀ ≠ 4 := by
    intro hα1 hRlt hω3 hq₀ hp_dvd hq₀_max he4
    have hq₀_d : q₀ ∈ P.index.primeFactors := q0_mem_index_pf_t28m1 hodd P hα1 hq₀ hp_dvd
    have hcard_er : (P.index.primeFactors.erase q₀).card = 2 := by
      rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
    obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hcard_er
    have hpf_ab : P.index.primeFactors = {a, b, q₀} := by
      rw [← Finset.insert_erase hq₀_d, hpair]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have ha_lt : a < q₀ := by
      have ha_er : a ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
      exact lt_of_le_of_ne (hq₀_max a (Finset.mem_erase.mp ha_er).2) (Finset.mem_erase.mp ha_er).1
    have hb_lt : b < q₀ := by
      have hb_er : b ∈ P.index.primeFactors.erase q₀ := by rw [hpair]; simp
      exact lt_of_le_of_ne (hq₀_max b (Finset.mem_erase.mp hb_er).2) (Finset.mem_erase.mp hb_er).1
    have hrad_lt : (radical P.index : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29 := by
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · exact alpha_one_omega_three_q0_max_e0_four_complete_abc K hABC hodd hperf P hα1
          hab hb_lt hpf_ab hq₀ hp_dvd he4
      · have hpf_ba : P.index.primeFactors = {b, a, q₀} := by
          rw [hpf_ab]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact alpha_one_omega_three_q0_max_e0_four_complete_abc K hABC hodd hperf P hα1
          hba ha_lt hpf_ba hq₀ hp_dvd he4
    have hRlt_r : (R : ℝ) < (radical P.index : ℝ) := by exact_mod_cast hRlt
    linarith
  exact ⟨fun hG1 hω3 hmax ↦
    let hv5 := hG1.1.1.1.1.1
    hcore hv5.1 hv5.2.2.1 hω3 hv5.2.2.2.2.2.2.2.2.1 hv5.2.2.2.2.2.2.2.2.2.1 hmax,
    fun hGt1 hω3 hmax ↦
    let hv5 := hGt1.1.1.1.1.1
    hcore hv5.1 hv5.2.2.1 hω3 hv5.2.2.2.2.2.2.2.2.1 hv5.2.2.2.2.2.2.2.2.2.1 hmax⟩

/-! ### Thm 5 & 6 : Finitude 4-variantes *abc* & Filtre anti-*spoof* (`T28a`) -/

private theorem exists_effective_abc_of_abc_t28a (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem bound_n_of_rad_bound_t28a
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

/-- **[T28a — Thm 5 : Finitude 4-variantes *abc* (`e₀ = 4, q₀ = q_max`, tous `g ≥ 1`)]** :
Sous chacune des 4 variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`), l'ensemble
des nombres parfaits impairs vérifiant `P.α = 1`, `P.index.primeFactors = {q₁, q₂, q₀}`
(`q₁ < q₂ < q₀`) et `P.m.factorization q₀ = 4` est fini (et explicitement borné). -/
theorem alpha_one_omega_three_q0_max_e0_four_finite_of_abc :
    let S_e04 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (q₁ q₂ q₀ : ℕ),
        P.α = 1 ∧ q₁ < q₂ ∧ q₂ < q₀ ∧
        P.index.primeFactors = {q₁, q₂, q₀} ∧
        q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        P.m.factorization q₀ = 4}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ n ∈ S_e04, ∀ (P : OddPerfectParams n) (q₁ q₂ q₀ : ℕ),
        P.α = 1 → q₁ < q₂ → q₂ < q₀ →
        P.index.primeFactors = {q₁, q₂, q₀} →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = 4 →
        (radical P.index : ℝ) < (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29) ∧
      (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) ∧
    (ABCConjectureStmt → S_e04.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) ∧
    (BakerExplicitABCStmt → (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite) := by
  intro S_e04
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ n ∈ S_e04, n < B) ∧ S_e04.Finite := by
    intro K hABC
    obtain ⟨R, hR⟩ := exists_nat_gt ((9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 29)
    obtain ⟨B, hB⟩ := bound_n_of_rad_bound_t28a K hABC R
    have hlt : ∀ n ∈ S_e04, n < B := by
      rintro n ⟨hodd, hperf, P, q₁, q₂, q₀, hα1, hq₁₂, hq₂₀, hpf_d, hq₀, hp_dvd, he4⟩
      have hrad := alpha_one_omega_three_q0_max_e0_four_complete_abc
        K hABC hodd hperf P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4
      have hrad_le : radical P.index ≤ R := Nat.le_of_lt (by exact_mod_cast (lt_trans hrad hR))
      exact hB n hodd hperf P hrad_le
    exact ⟨⟨B, hlt⟩, (Set.finite_Iio_nat B).subset fun n hn ↦ hlt n hn⟩
  refine ⟨fun K hABC ↦ ⟨fun n hn P q₁ q₂ q₀ hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4 ↦
      alpha_one_omega_three_q0_max_e0_four_complete_abc
        K hABC hn.1 hn.2.1 P hα1 hq₁₂ hq₂₀ hpf_d hq₀ hp_dvd he4,
      heff K hABC⟩,
    fun hABC ↦ by obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_t28a hABC; exact (heff K hEff).2,
    fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ by obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker; exact heff K hEff⟩

/-- **[T28a — Thm 6 : Filtre anti-*spoof* & témoins `T28a` (`100 % ℕ`)]** :
Certifie `descartesSpoof` (`198585576189`, `¬ Prime 22021`, `¬ Perfect`), le témoin carré
`σ 1 (3 ^ 4) = 11 ^ 2`, et le témoin contre-exemple `g = 7^2 - 7 - 1 = 41` (`49 ∣ (41 + 7 + 1)`
et `σ 1 (7 ^ 4) % 49 = 8`). -/
theorem descartesSpoof_and_t28a_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2) ∧
    (49 ∣ (41 + 7 + 1) ∧ σ 1 (7 ^ 4) % 49 = 8) := by
  refine ⟨descartesSpoof_t26_v10_filter.1,
    descartesSpoof_t26_v10_filter.2.2.2,
    ⟨by decide, by rw [sigma_one_prime_pow (by decide : Nat.Prime 7)]; decide⟩⟩

end Strategy.Proofs

end
