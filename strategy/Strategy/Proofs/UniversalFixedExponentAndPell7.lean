module

public import Assumptions.ExternalConjectures
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Strategy.Proofs.DrisGlobalValuationInvariant
import Assumptions.Proofs.AcquaahKonyagin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
import Strategy.Proofs.TopPrimesEngine

/-!
# Zero-`TauCeti` Order Tower, Pell-7 Wall Attack, Conditional *abc*/Pasten, and Universal Fixed-Exponent `1/3`-Rupture

Formalizes four completely self-contained results (zero `sorry`, zero `axiom`, zero `admit`,
zero `unsafe`, zero `native_decide`, zero new global `instance` [`IMP-06`]):

- **Part 1 (Pure-Mathlib Order Tower & Non-Locked Bound)**:
  - `factorization_pow_sub_one_eq_ite_orderOf_dvd`
  - `euler_gen_universal_qb_bounds`
  - `nonlocked_local_t_gt_q_pow_two_b`
  - `odd_perfect_fermat_gen_breaks_one_third`
  - `odd_perfect_order_tower_three_tenths_dichotomy`
- **Part 2 (Unconditional Attack on the Pell-7 Wall, `q = 7`)**:
  - `pell7_locked_t_ge_13`
  - `pell7_bounded_local_val_breaks_one_third`
  - `pell7_unconditional_three_tenths_dichotomy`
- **Part 3 (Conditional *abc* Shattering & Pasten Local Growth)**:
  - `abc_fixed_q_breaks_one_third_to_quarter`
  - `abc_fixed_q_mod2_breaks_to_fifth`
  - `pasten_pell7_locked_prime_superpoly`
- **Part 4 (Universal Fixed-Exponent `1/3`-Rupture, 100% Pure `ℕ`, ALL `e ≥ 1`)**:
  - `fixedExpRuptureConst`
  - `fixed_exponent_e_breaks_one_third_unconditional`
  - `fixed_exponent_three_breaks_one_third`
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Shared Private Helpers (`_ufep7`) -/

private theorem factorization_eq_multiplicity_ufep7 {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    m.factorization p = multiplicity p m := by
  have hfin : FiniteMultiplicity p m := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hm⟩
  exact le_antisymm
    (hfin.le_multiplicity_of_pow_dvd (Nat.ordProj_dvd m p))
    ((hp.pow_dvd_iff_le_factorization hm.ne').mp (hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl))

private theorem m_pos_ufep7 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ufep7 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_ufep7 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_ufep7 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem pow_lt_sigma_pp_ufep7 {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem two_mul_sigma_lt_three_mul_pow_ufep7 {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hmul : (q - 1) * (2 * σ 1 (q ^ k)) < (q - 1) * (3 * q ^ k) := by
    have hL : (q - 1) * (2 * σ 1 (q ^ k)) = 2 * (q ^ (k + 1) - 1) := by
      have : (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1 := by omega
      calc
        (q - 1) * (2 * σ 1 (q ^ k)) = 2 * ((q - 1) * σ 1 (q ^ k)) := by ring
        _ = 2 * (q ^ (k + 1) - 1) := by rw [this]
    have hq_pow : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq.pos
    have h2q : 2 * q ≤ 3 * (q - 1) := by omega
    rw [hL]
    calc
      2 * (q ^ (k + 1) - 1) < 2 * q ^ (k + 1) := by omega
      _ = q ^ k * (2 * q) := by rw [pow_succ]; ring
      _ ≤ q ^ k * (3 * (q - 1)) := Nat.mul_le_mul_left _ h2q
      _ = (q - 1) * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem bernoulli_pred_mul_le_pow_sub_one_ufep7 {p : ℕ} (hp : 1 ≤ p) (b : ℕ) :
    (p - 1) * b ≤ p ^ b - 1 := by
  induction b with
  | zero => simp only [mul_zero, pow_zero, Nat.sub_self, le_refl]
  | succ b ih =>
    have hpow : 1 ≤ p ^ b := Nat.one_le_pow b p hp
    have hpow' : 1 ≤ p ^ (b + 1) := Nat.one_le_pow (b + 1) p hp
    have h1 : (p - 1) * (b + 1) = (p - 1) * b + (p - 1) := by ring
    have h2 : p ^ (b + 1) - 1 = p * (p ^ b - 1) + (p - 1) := by
      zify [hpow, hpow', hp]
      rw [pow_succ']
      ring
    rw [h1, h2]
    have h3 : (p - 1) * b ≤ p * (p ^ b - 1) :=
      le_trans ih (Nat.le_mul_of_pos_left _ hp)
    omega

private theorem four_mul_le_three_pow_sub_one_ufep7 {b : ℕ} (hb : 2 ≤ b) :
    4 * b ≤ 3 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 3 ^ (2 + k) := Nat.one_le_pow _ _ (by decide)
    have h1 : 3 ^ (2 + (k + 1)) = 3 * 3 ^ (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    omega

private theorem three_mul_le_seven_pow_sub_three_ufep7 {c : ℕ} (hc : 1 ≤ c) :
    3 * c ≤ 7 ^ c - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ≤ 7 ^ (1 + k) :=
      le_trans (by decide : 3 ≤ 7) (Nat.le_self_pow (by omega) 7)
    have h1 : 7 ^ (1 + (k + 1)) = 7 * 7 ^ (1 + k) := by
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ']
    omega

private theorem prod_pow_eq_pow_sum_ufep7 (T : Finset ℕ) (q : ℕ) (f : ℕ → ℕ) :
    (∏ r ∈ T, q ^ f r) = q ^ (∑ r ∈ T, f r) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, pow_zero]
  | @insert r s hrs ih =>
    rw [Finset.prod_insert hrs, Finset.sum_insert hrs, pow_add, ih]

private theorem sigma_sq_eq_prod_components_ufep7 {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ r ∈ M.primeFactors, σ 1 (r ^ (2 * M.factorization r)) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [sigma_one_eq_prod_primeFactors hM2, Nat.primeFactors_pow M (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_m_sq_lt_two_m_sq_ufep7 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := pow_lt_sigma_pp_ufep7 P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      P.p ^ P.α * σ 1 (P.m ^ 2)
          < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by dsimp only [OddPerfectParams.m]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Part 1 — Pure-Mathlib Zero-`TauCeti` Order Tower & Sharpened Non-Locked Bound -/

/-- **Part 1, Thm 1 (`factorization_pow_sub_one_eq_ite_orderOf_dvd`)**:
Exact `q`-adic valuation of `r ^ m - 1` for every odd prime `q ≥ 3`, `r ≥ 2` with `¬ q ∣ r`,
and `m > 0`, via `Padic.log` LTE (`lte_multiplicity_pow_sub_one_via_padic_log`). -/
theorem factorization_pow_sub_one_eq_ite_orderOf_dvd {q r m : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hr : 2 ≤ r) (hqr : ¬ q ∣ r) (hm : 0 < m) :
    let d := orderOf (r : ZMod q)
    (r ^ m - 1).factorization q =
      if d ∣ m then (r ^ d - 1).factorization q + m.factorization q else 0 := by
  intro d
  have : Fact q.Prime := ⟨hq⟩
  have hr_ne : (r : ZMod q) ≠ 0 := fun h0 ↦ hqr ((ZMod.natCast_eq_zero_iff r q).mp h0)
  have hd_dvd_qm1 : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hr_ne
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hd_dvd_qm1
    exact absurd (zero_dvd_iff.mp hd_dvd_qm1) (by omega)
  have hd_lt_q : d < q := by
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hd_dvd_qm1
    omega
  split_ifs with hdm
  · set k := m / d
    have hdk : d * k = m := Nat.mul_div_cancel' hdm
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm hdm) hd_pos
    have hq_ndvd_d : ¬ q ∣ d := fun hdvd ↦ by
      have := Nat.le_of_dvd hd_pos hdvd
      omega
    have hd_fac0 : d.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d
    have hm_fac : m.factorization q = k.factorization q := by
      rw [← hdk, Nat.factorization_mul hd_pos.ne' hk_pos.ne', add_apply, hd_fac0, zero_add]
    have hrd_one : (r : ZMod q) ^ d = 1 := pow_orderOf_eq_one (r : ZMod q)
    have hmod_rd : q ∣ r ^ d - 1 := by
      have hmod : r ^ d ≡ 1 [MOD q] :=
        (ZMod.natCast_eq_natCast_iff (r ^ d) 1 q).mp
          (by simpa only [Nat.cast_pow, Nat.cast_one] using hrd_one)
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow d r (by omega))).mp hmod.symm
    have hrd_gt1 : 1 < r ^ d := one_lt_pow₀ (by omega) hd_pos.ne'
    have hrm_gt1 : 1 < r ^ m := one_lt_pow₀ (by omega) hm.ne'
    have hlte := lte_multiplicity_pow_sub_one_via_padic_log hq (by omega) hrd_gt1 hmod_rd hk_pos
    rw [← pow_mul, hdk] at hlte
    rw [factorization_eq_multiplicity_ufep7 hq (by omega),
      factorization_eq_multiplicity_ufep7 hq (by omega), hm_fac,
      factorization_eq_multiplicity_ufep7 hq hk_pos]
    exact hlte
  · refine Nat.factorization_eq_zero_of_not_dvd fun hq_dvd ↦ hdm ?_
    have hmod : r ^ m ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mpr hq_dvd).symm
    have hpow1 : (r : ZMod q) ^ m = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff (r ^ m) 1 q).mpr hmod
    exact orderOf_dvd_of_pow_eq_one hpow1

/-- Internal comprehensive bundle for an `α = 1` Euler generator `q ∣ m` with
`P.p ∣ σ 1 (q ^ (2 * e))`. -/
private theorem euler_gen_qb_core_ufep7 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let h := (P.p + 1) / 2
    let f := h.factorization q
    let b := 2 * e - f
    let m' := P.m / q ^ e
    let k := σ 1 (q ^ (2 * e)) / P.p
    let t := σ 1 (m' ^ 2) / q ^ b
    q.Prime ∧ Odd q ∧ 3 ≤ q ∧ 1 ≤ e ∧
    P.m = q ^ e * m' ∧ 0 < m' ∧ Odd m' ∧ Nat.Coprime q m' ∧
    σ 1 (q ^ (2 * e)) = k * P.p ∧ 1 ≤ k ∧ Odd k ∧ Nat.Coprime q k ∧
    2 * h = P.p + 1 ∧ 0 < h ∧ f < 2 * e ∧ 1 ≤ b ∧
    q ^ b ∣ σ 1 (m' ^ 2) ∧ σ 1 (m' ^ 2) = t * q ^ b ∧ 1 ≤ t ∧ Odd t ∧
    σ 1 (m' ^ 2) < 2 * m' ^ 2 ∧
    (q - 2) * P.p < q * q ^ b ∧ P.p < 3 * q ^ b ∧
    (q - 2) * t * P.p ^ 3 < 2 * q * n ∧
    (q - 1) * (q - 2) * t * P.p ^ 3 < 2 * q ^ 2 * n ∧
    t * P.p ^ 3 < 6 * n ∧
    P.m ^ 2 = h * (k * σ 1 (m' ^ 2)) ∧
    2 * n = P.p * (P.p + 1) * k * σ 1 (m' ^ 2) := by
  intro e h f b m' k t
  obtain ⟨hq_pr, hq_odd, hq3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, hk_odd, hcop_qk,
    h2h, hh_dvd, hd_eq, hm2_hd, h2n⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq_mem hp_dvd
  have hm_odd : Odd P.m := by
    have hm_dvd_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_ufep7 hodd hm_dvd_n
  have hm'_odd : Odd m' := odd_of_dvd_odd_ufep7 hm_odd ⟨q ^ e, by rw [hm_eq, mul_comm]⟩
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hqf_dvd_h : q ^ f ∣ h := Nat.ordProj_dvd h q
  set w := h / q ^ f
  have hh_eq : h = q ^ f * w := (Nat.mul_div_cancel' hqf_dvd_h).symm
  have hw_pos : 0 < w := Nat.div_pos (Nat.le_of_dvd hh_pos hqf_dvd_h) (pow_pos hq_pr.pos f)
  have hcop_qw : Nat.Coprime q w := by
    refine hq_pr.coprime_iff_not_dvd.mpr fun hqw ↦ ?_
    have hqf1 : q ^ (f + 1) ∣ h := by
      rw [hh_eq, pow_succ]
      exact mul_dvd_mul_left (q ^ f) hqw
    have hle : f + 1 ≤ h.factorization q :=
      (hq_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hqf1
    omega
  have hm2_eq : P.m ^ 2 = q ^ (2 * e) * m' ^ 2 := by rw [hm_eq]; ring
  have hf_le : f ≤ 2 * e := by
    have hqf_dvd_m2 : q ^ f ∣ q ^ (2 * e) * m' ^ 2 := by
      rw [← hm2_eq]
      exact dvd_trans hqf_dvd_h hh_dvd
    have hcop_qf_m'2 : Nat.Coprime (q ^ f) (m' ^ 2) := (hcop_qm'.pow_left f).pow_right 2
    exact (Nat.pow_dvd_pow_iff_le_right hq_pr.one_lt).mp (hcop_qf_m'2.dvd_of_dvd_mul_right hqf_dvd_m2)
  have h2σq : 2 * σ 1 (q ^ (2 * e)) < 3 * q ^ (2 * e) :=
    two_mul_sigma_lt_three_mul_pow_ufep7 hq_pr hq3
  have hf_lt : f < 2 * e := by
    by_contra hge
    have hfeq : f = 2 * e := by omega
    have hq2e_le_h : q ^ (2 * e) ≤ h := Nat.le_of_dvd hh_pos (hfeq ▸ hqf_dvd_h)
    have hp_le_σq : P.p ≤ σ 1 (q ^ (2 * e)) := by
      rw [hσq_eq]; exact Nat.le_mul_of_pos_left P.p hk1
    have hq2e_ge9 : 9 ≤ q ^ (2 * e) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
        _ ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq_pr.pos (by omega)
    omega
  have hb1 : 1 ≤ b := by omega
  have hm2_hkσ : P.m ^ 2 = h * (k * σ 1 (m' ^ 2)) := by rw [hm2_hd, hd_eq]
  have hqb_m'2 : q ^ b * m' ^ 2 = w * k * σ 1 (m' ^ 2) := by
    have hmul : q ^ f * (q ^ b * m' ^ 2) = q ^ f * (w * k * σ 1 (m' ^ 2)) := by
      calc
        q ^ f * (q ^ b * m' ^ 2) = (q ^ f * q ^ b) * m' ^ 2 := by ring
        _ = q ^ (2 * e) * m' ^ 2 := by rw [← pow_add, Nat.add_sub_of_le hf_le]
        _ = P.m ^ 2 := hm2_eq.symm
        _ = h * (k * σ 1 (m' ^ 2)) := hm2_hkσ
        _ = (q ^ f * w) * (k * σ 1 (m' ^ 2)) := by rw [hh_eq]
        _ = q ^ f * (w * k * σ 1 (m' ^ 2)) := by ring
    exact Nat.mul_left_cancel (pow_pos hq_pr.pos f) hmul
  have hqb_dvd_σm' : q ^ b ∣ σ 1 (m' ^ 2) := by
    have hcop_qb_wk : Nat.Coprime (q ^ b) (w * k) := (hcop_qw.mul_right hcop_qk).pow_left b
    exact hcop_qb_wk.dvd_of_dvd_mul_left ⟨m' ^ 2, hqb_m'2.symm⟩
  have hσm'_eq : σ 1 (m' ^ 2) = t * q ^ b := (Nat.div_mul_cancel hqb_dvd_σm').symm
  have hσm'_odd : Odd (σ 1 (m' ^ 2)) := by
    have hd_odd : Odd P.index := by
      have hd_dvd_n : P.index ∣ n := by
        conv_rhs => rw [P.hn_eq]
        have hd_m2 : P.index ∣ P.m ^ 2 := ⟨h, by rw [hm2_hd, mul_comm]⟩
        exact dvd_mul_of_dvd_right hd_m2 _
      exact odd_of_dvd_odd_ufep7 hodd hd_dvd_n
    exact odd_of_dvd_odd_ufep7 hd_odd ⟨k, by rw [hd_eq, mul_comm]⟩
  have ht_odd : Odd t := odd_of_dvd_odd_ufep7 hσm'_odd ⟨q ^ b, hσm'_eq⟩
  have ht1 : 1 ≤ t := by rcases ht_odd with ⟨u, hu⟩; omega
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := sigma_m_sq_lt_two_m_sq_ufep7 P
    have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q ^ (2 * e)) * σ 1 (m' ^ 2) := by
      rw [hm2_eq]
      exact isMultiplicative_sigma.map_mul_of_coprime ((hcop_qm'.pow_left (2 * e)).pow_right 2)
    have hq_lt_σq : q ^ (2 * e) < σ 1 (q ^ (2 * e)) := pow_lt_sigma_pp_ufep7 hq_pr (by omega)
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
      rw [hσm'_eq]; exact Nat.mul_pos ht1 (pow_pos hq_pr.pos b)
    have hmul : q ^ (2 * e) * σ 1 (m' ^ 2) < q ^ (2 * e) * (2 * m' ^ 2) := by
      calc
        q ^ (2 * e) * σ 1 (m' ^ 2) < σ 1 (q ^ (2 * e)) * σ 1 (m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hq_lt_σq hσm'_pos
        _ = σ 1 (P.m ^ 2) := hσm_split.symm
        _ < 2 * P.m ^ 2 := hσm_lt
        _ = q ^ (2 * e) * (2 * m' ^ 2) := by rw [hm2_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Universal `(q - 2) * P.p < q * q ^ b`:
  have hgeom : 1 + (q - 1) * (k * P.p) = q ^ (2 * e + 1) := by
    rw [← hσq_eq]
    exact sigma_one_prime_pow_geom_eq hq_pr (2 * e)
  have hkp_lt : (q - 1) * k * P.p < q * q ^ (2 * e) := by
    have hpow : q ^ (2 * e + 1) = q * q ^ (2 * e) := pow_succ' q (2 * e)
    have hassoc : (q - 1) * k * P.p = (q - 1) * (k * P.p) := by ring
    omega
  have hq2p_lt : (q - 2) * P.p < q * q ^ b := by
    rcases Nat.eq_zero_or_pos f with hf0 | hf1
    · have hb_eq : b = 2 * e := by omega
      rw [hb_eq]
      calc
        (q - 2) * P.p < (q - 1) * P.p := Nat.mul_lt_mul_of_pos_right (by omega) P.hp_prime.pos
        _ ≤ (q - 1) * (k * P.p) := Nat.mul_le_mul_left (q - 1) (Nat.le_mul_of_pos_left P.p hk1)
        _ = (q - 1) * k * P.p := by ring
        _ < q * q ^ (2 * e) := hkp_lt
    · have h2_le : 2 ≤ (q - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q - 1) hk1
      have hadd : q ^ (2 * e + 1) + ((q - 1) * k - 1) = (q - 1) * k * (P.p + 1) := by
        have hsub : 1 + ((q - 1) * k - 1) = (q - 1) * k := by omega
        calc
          q ^ (2 * e + 1) + ((q - 1) * k - 1)
            = (1 + (q - 1) * (k * P.p)) + ((q - 1) * k - 1) := by rw [← hgeom]
          _ = (q - 1) * (k * P.p) + (1 + ((q - 1) * k - 1)) := by ring
          _ = (q - 1) * (k * P.p) + (q - 1) * k := by rw [hsub]
          _ = (q - 1) * k * (P.p + 1) := by ring
      have hqf_dvd_rhs : q ^ f ∣ (q - 1) * k * (P.p + 1) := by
        refine ⟨2 * (q - 1) * k * w, ?_⟩
        rw [← h2h]
        change (q - 1) * k * (2 * h) = q ^ f * (2 * (q - 1) * k * w)
        rw [hh_eq]
        ring
      have hqf_dvd_pow : q ^ f ∣ q ^ (2 * e + 1) := Nat.pow_dvd_pow q (by omega)
      have hqf_dvd_sub : q ^ f ∣ (q - 1) * k - 1 :=
        (Nat.dvd_add_right hqf_dvd_pow).mp (hadd.symm ▸ hqf_dvd_rhs)
      have hlb : (q - 2) * q ^ f + 1 ≤ (q - 1) * k :=
        (sub_one_mul_k_lower_bound hq3 hf1 hk1 hqf_dvd_sub).1
      have hlb_lt : (q - 2) * q ^ f < (q - 1) * k := by omega
      have hq_split : q ^ (2 * e) = q ^ f * q ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hf_le]
      have hmul : q ^ f * ((q - 2) * P.p) < q ^ f * (q * q ^ b) := by
        calc
          q ^ f * ((q - 2) * P.p) = ((q - 2) * q ^ f) * P.p := by ring
          _ < ((q - 1) * k) * P.p := Nat.mul_lt_mul_of_pos_right hlb_lt P.hp_prime.pos
          _ < q * q ^ (2 * e) := hkp_lt
          _ = q ^ f * (q * q ^ b) := by rw [hq_split]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  have hp_lt_3qb : P.p < 3 * q ^ b := by
    have hq_le3 : q ≤ 3 * (q - 2) := by omega
    have hmul : q * P.p < q * (3 * q ^ b) := by
      calc
        q * P.p ≤ 3 * (q - 2) * P.p := Nat.mul_le_mul_right P.p hq_le3
        _ = 3 * ((q - 2) * P.p) := by ring
        _ < 3 * (q * q ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q * (3 * q ^ b) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Universal `(q - 2) * t * P.p ^ 3 < 2 * q * n`:
  have h2n_gt : P.p ^ 2 * t * q ^ b < 2 * n := by
    rw [h2n, hσm'_eq]
    have hpos : 0 < P.p * (t * q ^ b) :=
      Nat.mul_pos P.hp_prime.pos (Nat.mul_pos ht1 (pow_pos hq_pr.pos b))
    have hk_ge : P.p * (P.p + 1) * (t * q ^ b) ≤ P.p * (P.p + 1) * k * (t * q ^ b) := by
      have h1 : P.p * (P.p + 1) ≤ P.p * (P.p + 1) * k :=
        Nat.le_mul_of_pos_right _ hk1
      exact Nat.mul_le_mul_right (t * q ^ b) h1
    calc
      P.p ^ 2 * t * q ^ b = P.p * (P.p * (t * q ^ b)) := by ring
      _ < (P.p + 1) * (P.p * (t * q ^ b)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
      _ = P.p * (P.p + 1) * (t * q ^ b) := by ring
      _ ≤ P.p * (P.p + 1) * k * (t * q ^ b) := hk_ge
  have hq2_tp3 : (q - 2) * t * P.p ^ 3 < 2 * q * n := by
    calc
      (q - 2) * t * P.p ^ 3 = (P.p ^ 2 * t) * ((q - 2) * P.p) := by ring
      _ < (P.p ^ 2 * t) * (q * q ^ b) :=
          Nat.mul_lt_mul_of_pos_left hq2p_lt (Nat.mul_pos (pow_pos P.hp_prime.pos 2) ht1)
      _ = q * (P.p ^ 2 * t * q ^ b) := by ring
      _ < q * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt hq_pr.pos
      _ = 2 * q * n := by ring
  have hq12_tp3 : (q - 1) * (q - 2) * t * P.p ^ 3 < 2 * q ^ 2 * n := by
    calc
      (q - 1) * (q - 2) * t * P.p ^ 3 = (q - 1) * ((q - 2) * t * P.p ^ 3) := by ring
      _ < q * ((q - 2) * t * P.p ^ 3) :=
          Nat.mul_lt_mul_of_pos_right (by omega)
            (Nat.mul_pos (Nat.mul_pos (by omega) ht1) (pow_pos P.hp_prime.pos 3))
      _ < q * (2 * q * n) := Nat.mul_lt_mul_of_pos_left hq2_tp3 hq_pr.pos
      _ = 2 * q ^ 2 * n := by ring
  have htp3_6n : t * P.p ^ 3 < 6 * n := by
    have hq_le3 : q ≤ 3 * (q - 2) := by omega
    have hmul : q * (t * P.p ^ 3) < q * (6 * n) := by
      calc
        q * (t * P.p ^ 3) ≤ 3 * (q - 2) * (t * P.p ^ 3) := Nat.mul_le_mul_right _ hq_le3
        _ = 3 * ((q - 2) * t * P.p ^ 3) := by ring
        _ < 3 * (2 * q * n) := Nat.mul_lt_mul_of_pos_left hq2_tp3 (by decide)
        _ = q * (6 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hq_pr, hq_odd, hq3, he1, hm_eq, hm'_pos, hm'_odd, hcop_qm',
    hσq_eq, hk1, hk_odd, hcop_qk, h2h, hh_pos, hf_lt, hb1,
    hqb_dvd_σm', hσm'_eq, ht1, ht_odd, hσm'_lt, hq2p_lt, hp_lt_3qb,
    hq2_tp3, hq12_tp3, htp3_6n, hm2_hkσ, h2n⟩

/-- **Part 1, Thm 2 (`euler_gen_universal_qb_bounds`)**:
Universal `q ^ b` divisibility and Euler-prime / cofactor inequalities for every `α = 1`
Euler generator `q ∈ P.m.primeFactors` with `P.p ∣ σ 1 (q ^ (2 * e))`. -/
theorem euler_gen_universal_qb_bounds {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let f := ((P.p + 1) / 2).factorization q
    let b := 2 * e - f
    let m' := P.m / q ^ e
    let t := σ 1 (m' ^ 2) / q ^ b
    1 ≤ b ∧ q ^ b ∣ σ 1 (m' ^ 2) ∧ (q - 2) * P.p < q * q ^ b ∧
      (q - 1) * (q - 2) * t * P.p ^ 3 < 2 * q ^ 2 * n := by
  have hcore := euler_gen_qb_core_ufep7 hodd hperf P hα1 hq_mem hp_dvd
  exact ⟨hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Internal local order-tower analysis for a prime `r ≠ q` with `q ∣ σ 1 (r ^ (2 * a))`. -/
private theorem local_order_tower_core_ufep7 {q r a : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q) (ha : 1 ≤ a)
    (hb : 1 ≤ (σ 1 (r ^ (2 * a))).factorization q) :
    let d := orderOf (r : ZMod q)
    let u := (2 * a + 1) / d
    let b_r := (σ 1 (r ^ (2 * a))).factorization q
    1 ≤ d ∧ Odd d ∧ d ∣ q - 1 ∧ d ∣ 2 * a + 1 ∧ d * u = 2 * a + 1 ∧ Odd u ∧ 1 ≤ u ∧
    (d = 1 →
      2 * q + 1 ≤ r ∧ b_r = (2 * a + 1).factorization q ∧ q ^ b_r ≤ 2 * a + 1) ∧
    (d ≠ 1 →
      3 ≤ d ∧ 7 ≤ q ∧
      let a₀ := (σ 1 (r ^ (d - 1))).factorization q
      1 ≤ a₀ ∧ b_r = a₀ + u.factorization q ∧ 2 * q ^ a₀ < 3 * r ^ (d - 1)) := by
  intro d u b_r
  have : Fact q.Prime := ⟨hq⟩
  have hq_ndvd_r : ¬ q ∣ r := fun hd ↦ hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd).symm
  have hr_ne : (r : ZMod q) ≠ 0 := fun h0 ↦ hq_ndvd_r ((ZMod.natCast_eq_zero_iff r q).mp h0)
  have hd_dvd_qm1 : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hr_ne
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hd_dvd_qm1
    exact absurd (zero_dvd_iff.mp hd_dvd_qm1) (by omega)
  have hσ_pos : 0 < σ 1 (r ^ (2 * a)) := sigma_pp_pos_ufep7 hr (2 * a)
  have hq_dvd_σ : q ∣ σ 1 (r ^ (2 * a)) :=
    (hq.dvd_iff_one_le_factorization hσ_pos.ne').mpr hb
  have hgeom_2a : (r - 1) * σ 1 (r ^ (2 * a)) = r ^ (2 * a + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr (2 * a)
    omega
  have hq_dvd_r2a1 : q ∣ r ^ (2 * a + 1) - 1 := by
    rw [← hgeom_2a]; exact dvd_mul_of_dvd_right hq_dvd_σ (r - 1)
  have hr_pow1 : (r : ZMod q) ^ (2 * a + 1) = 1 := by
    have hmod : r ^ (2 * a + 1) ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hr.pos)).mpr hq_dvd_r2a1).symm
    simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ q).mpr hmod
  have hd_dvd_2a1 : d ∣ 2 * a + 1 := orderOf_dvd_of_pow_eq_one hr_pow1
  have hdu_eq : d * u = 2 * a + 1 := Nat.mul_div_cancel' hd_dvd_2a1
  have h2a1_odd : Odd (2 * a + 1) := ⟨a, by ring⟩
  have hd_odd : Odd d := odd_of_dvd_odd_ufep7 h2a1_odd hd_dvd_2a1
  have hu_odd : Odd u := odd_of_dvd_odd_ufep7 h2a1_odd ⟨d, by rw [← hdu_eq, mul_comm]⟩
  have hu1 : 1 ≤ u := by rcases hu_odd with ⟨k, hk⟩; omega
  have hfac_main := factorization_pow_sub_one_eq_ite_orderOf_dvd hq hq3 hr.two_le hq_ndvd_r
    (by omega : 0 < 2 * a + 1)
  change (r ^ (2 * a + 1) - 1).factorization q =
    if d ∣ 2 * a + 1 then (r ^ d - 1).factorization q + (2 * a + 1).factorization q else 0 at hfac_main
  simp only [hd_dvd_2a1, ↓reduceIte] at hfac_main
  rw [← hgeom_2a,
    Nat.factorization_mul (by omega : r - 1 ≠ 0) hσ_pos.ne', add_apply] at hfac_main
  have hgeom_d : (r - 1) * σ 1 (r ^ (d - 1)) = r ^ d - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr (d - 1)
    rw [Nat.sub_add_cancel hd_pos] at h
    omega
  have hσd_pos : 0 < σ 1 (r ^ (d - 1)) := sigma_pp_pos_ufep7 hr (d - 1)
  have hq_ndvd_d : ¬ q ∣ d := fun hdvd ↦ by
    have hle1 := Nat.le_of_dvd (by omega : 0 < q - 1) hd_dvd_qm1
    have hle2 := Nat.le_of_dvd hd_pos hdvd
    omega
  have h2a1_fac : (2 * a + 1).factorization q = u.factorization q := by
    rw [← hdu_eq, Nat.factorization_mul (by omega) (by omega), add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_d, zero_add]
  have hd1_branch : d = 1 →
      2 * q + 1 ≤ r ∧ b_r = (2 * a + 1).factorization q ∧ q ^ b_r ≤ 2 * a + 1 := by
    intro hd1
    have hq_dvd_rm1 : q ∣ r - 1 := by
      have h1 : (r : ZMod q) ^ d = 1 := pow_orderOf_eq_one (r : ZMod q)
      rw [hd1, pow_one] at h1
      have hmod : r ≡ 1 [MOD q] :=
        (ZMod.natCast_eq_natCast_iff r 1 q).mp (by simpa only [Nat.cast_one] using h1)
      exact (Nat.modEq_iff_dvd' hr.one_le).mp hmod.symm
    have h2_dvd_rm1 : 2 ∣ r - 1 := by
      have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
      rcases hr_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have h2q_dvd : 2 * q ∣ r - 1 := hq_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_rm1 hq_dvd_rm1
    have h2q1_le : 2 * q + 1 ≤ r := by
      have := Nat.le_of_dvd (by omega : 0 < r - 1) h2q_dvd
      omega
    have hbr_eq : b_r = (2 * a + 1).factorization q := by
      rw [hd1, pow_one] at hfac_main
      change (r - 1).factorization q + b_r = (r - 1).factorization q + (2 * a + 1).factorization q at hfac_main
      omega
    have hqb_le : q ^ b_r ≤ 2 * a + 1 := by
      rw [hbr_eq]
      exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (2 * a + 1) q)
    exact ⟨h2q1_le, hbr_eq, hqb_le⟩
  have hdne1_branch : d ≠ 1 →
      3 ≤ d ∧ 7 ≤ q ∧
      let a₀ := (σ 1 (r ^ (d - 1))).factorization q
      1 ≤ a₀ ∧ b_r = a₀ + u.factorization q ∧ 2 * q ^ a₀ < 3 * r ^ (d - 1) := by
    intro hd_ne1
    have hd3 : 3 ≤ d := by rcases hd_odd with ⟨k, hk⟩; omega
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have h2d_dvd : 2 * d ∣ q - 1 :=
      hd_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd
        (by rcases hq_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩) hd_dvd_qm1
    have hq7 : 7 ≤ q := by
      have hle := Nat.le_of_dvd (by omega : 0 < q - 1) h2d_dvd
      omega
    have hq_ndvd_rm1 : ¬ q ∣ r - 1 := by
      intro hdiv
      have hmod : r ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' hr.one_le).mpr hdiv).symm
      have hr1 : (r : ZMod q) = 1 := by
        simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff r 1 q).mpr hmod
      have h1 : d ∣ 1 := orderOf_dvd_of_pow_eq_one (by rw [pow_one]; exact hr1)
      exact hd_ne1 (Nat.eq_one_of_dvd_one h1)
    have hq_dvd_rd1 : q ∣ r ^ d - 1 := by
      have h1 : (r : ZMod q) ^ d = 1 := pow_orderOf_eq_one (r : ZMod q)
      have hmod : r ^ d ≡ 1 [MOD q] :=
        (ZMod.natCast_eq_natCast_iff (r ^ d) 1 q).mp
          (by simpa only [Nat.cast_pow, Nat.cast_one] using h1)
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow d r hr.pos)).mp hmod.symm
    have hq_dvd_σd : q ∣ σ 1 (r ^ (d - 1)) := by
      rw [← hgeom_d] at hq_dvd_rd1
      exact (hq.dvd_mul.mp hq_dvd_rd1).resolve_left hq_ndvd_rm1
    refine ⟨hd3, hq7, ?_⟩
    intro a₀
    have ha₀1 : 1 ≤ a₀ := (hq.dvd_iff_one_le_factorization hσd_pos.ne').mp hq_dvd_σd
    have hbr_eq : b_r = a₀ + u.factorization q := by
      rw [← hgeom_d, Nat.factorization_mul (by omega : r - 1 ≠ 0) hσd_pos.ne', add_apply,
        h2a1_fac] at hfac_main
      change (r - 1).factorization q + b_r = (r - 1).factorization q + a₀ + u.factorization q at hfac_main
      omega
    have h2qa_lt : 2 * q ^ a₀ < 3 * r ^ (d - 1) := by
      have hle : q ^ a₀ ≤ σ 1 (r ^ (d - 1)) := Nat.le_of_dvd hσd_pos (Nat.ordProj_dvd _ q)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
        (two_mul_sigma_lt_three_mul_pow_ufep7 hr hr3)
    exact ⟨ha₀1, hbr_eq, h2qa_lt⟩
  exact ⟨hd_pos, hd_odd, hd_dvd_qm1, hd_dvd_2a1, hdu_eq, hu_odd, hu1, hd1_branch, hdne1_branch⟩

/-- Sharpened local lower bounds in the Type I (`d = 1`, i.e., `q ∣ r - 1`) branch:
proves `q ^ (2 * b_r) < t_r`, `q ^ (5 * b_r) < t_r ^ 2`, and `(5 ≤ q → q ^ (3 * b_r) < t_r)`. -/
private theorem local_d1_bounds_ufep7 {q r a : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q) (ha : 1 ≤ a)
    (hb : 1 ≤ (σ 1 (r ^ (2 * a))).factorization q)
    (hd1 : orderOf (r : ZMod q) = 1) :
    let b_r := (σ 1 (r ^ (2 * a))).factorization q
    let t_r := σ 1 (r ^ (2 * a)) / q ^ b_r
    q ^ (2 * b_r) < t_r ∧ q ^ (5 * b_r) < t_r ^ 2 ∧ (5 ≤ q → q ^ (3 * b_r) < t_r) := by
  intro b_r t_r
  have hcore := local_order_tower_core_ufep7 hq hq3 hr hr3 hrq ha hb
  obtain ⟨h2q1_le, _, hqb_le⟩ := hcore.2.2.2.2.2.2.2.1 hd1
  change q ^ b_r ≤ 2 * a + 1 at hqb_le
  have hσ_eq : t_r * q ^ b_r = σ 1 (r ^ (2 * a)) := Nat.div_mul_cancel (Nat.ordProj_dvd _ q)
  have hbern : (q - 1) * b_r ≤ 2 * a := by
    have h1 := bernoulli_pred_mul_le_pow_sub_one_ufep7 hq.one_le b_r
    omega
  have hr_gt_σ : r ^ (2 * a) < σ 1 (r ^ (2 * a)) := pow_lt_sigma_pp_ufep7 hr (by omega)
  have hq5_case : 5 ≤ q → q ^ (3 * b_r) < t_r := by
    intro hq5
    have h4b_le : 4 * b_r ≤ 2 * a := le_trans (Nat.mul_le_mul_right b_r (by omega : 4 ≤ q - 1)) hbern
    have hq_lt_r : q < r := by omega
    have h4_lt : q ^ (4 * b_r) < σ 1 (r ^ (2 * a)) := by
      calc
        q ^ (4 * b_r) < r ^ (4 * b_r) := Nat.pow_lt_pow_left hq_lt_r (by omega)
        _ ≤ r ^ (2 * a) := Nat.pow_le_pow_right hr.pos h4b_le
        _ < σ 1 (r ^ (2 * a)) := hr_gt_σ
    have hmul : q ^ b_r * q ^ (3 * b_r) < q ^ b_r * t_r := by
      rw [← pow_add, show b_r + 3 * b_r = 4 * b_r by ring, mul_comm (q ^ b_r) t_r, hσ_eq]
      exact h4_lt
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_cases hq5 : 5 ≤ q
  · have h3 := hq5_case hq5
    have h2 : q ^ (2 * b_r) < t_r :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos (by omega)) h3
    have h5 : q ^ (5 * b_r) < t_r ^ 2 := by
      have h6 : q ^ (6 * b_r) < t_r ^ 2 := by
        rw [show 6 * b_r = (3 * b_r) * 2 by ring, pow_mul]
        exact Nat.pow_lt_pow_left h3 (by decide)
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hq.pos (by omega)) h6
    exact ⟨h2, h5, fun _ ↦ h3⟩
  · have hqeq3 : q = 3 := by
      have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
      rcases hq_odd with ⟨k, hk⟩; omega
    subst hqeq3
    have hr7 : 7 ≤ r := by omega
    have h5 : 3 ^ (5 * b_r) < t_r ^ 2 := by
      rcases (by omega : b_r = 1 ∨ 2 ≤ b_r) with hb1 | hb2
      · have hσ_ge57 : 57 ≤ σ 1 (r ^ (2 * a)) := by
          rw [sigma_one_prime_pow hr]
          have hsub : Finset.range 3 ⊆ Finset.range (2 * a + 1) := Finset.range_mono (by omega)
          have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ r ^ i) hsub
          have h3 : ∑ i ∈ Finset.range 3, r ^ i = 1 + r + r ^ 2 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
          have hr2 : 49 ≤ r ^ 2 := by nlinarith
          omega
        have hmul : (3 ^ b_r) ^ 2 * 3 ^ (5 * b_r) < (3 ^ b_r) ^ 2 * t_r ^ 2 := by
          rw [← mul_pow, mul_comm (3 ^ b_r), hσ_eq, hb1]
          have h57sq : 3249 ≤ σ 1 (r ^ (2 * a)) ^ 2 := by nlinarith
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      · have h4b : 4 * b_r ≤ 2 * a := by
          have := four_mul_le_three_pow_sub_one_ufep7 hb2
          omega
        have hpow_lt : 3 ^ (7 * b_r) < σ 1 (r ^ (2 * a)) ^ 2 := by
          have h74 : 3 ^ 7 < 7 ^ 4 := by decide
          have hlt1 : (3 ^ 7) ^ b_r < (7 ^ 4) ^ b_r := Nat.pow_lt_pow_left h74 (by omega)
          calc
            3 ^ (7 * b_r) = (3 ^ 7) ^ b_r := by rw [pow_mul]
            _ < (7 ^ 4) ^ b_r := hlt1
            _ = 7 ^ (4 * b_r) := by rw [← pow_mul]
            _ ≤ r ^ (4 * b_r) := Nat.pow_le_pow_left hr7 _
            _ ≤ r ^ (2 * a) := Nat.pow_le_pow_right hr.pos h4b
            _ < σ 1 (r ^ (2 * a)) := hr_gt_σ
            _ ≤ σ 1 (r ^ (2 * a)) ^ 2 := by
              rw [sq]; exact Nat.le_mul_self _
        have hmul : (3 ^ b_r) ^ 2 * 3 ^ (5 * b_r) < (3 ^ b_r) ^ 2 * t_r ^ 2 := by
          rw [← mul_pow, mul_comm (3 ^ b_r), hσ_eq, ← pow_mul, ← pow_add,
            show b_r * 2 + 5 * b_r = 7 * b_r by ring]
          exact hpow_lt
        exact Nat.lt_of_mul_lt_mul_left hmul
    have h2 : 3 ^ (2 * b_r) < t_r := by
      have hsq : (3 ^ (2 * b_r)) ^ 2 < t_r ^ 2 := by
        rw [← pow_mul]
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 2 * b_r * 2 ≤ 5 * b_r)) h5
      by_contra hle
      exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2) hsq
    exact ⟨h2, h5, fun h ↦ absurd h (by omega)⟩

/-- **Part 1, Thm 3 (`nonlocked_local_t_gt_q_pow_two_b`)**:
For odd primes `q ≥ 3, r ≥ 3`, `r ≠ q`, `a ≥ 1`, if `b_r := v_q(σ 1 (r ^ (2 * a))) ≥ 1` and
`r` is non-locked (`orderOf (r : ZMod q) = 1 ∨ orderOf (r : ZMod q) < 2 * a + 1`), then
**`q ^ (2 * b_r) < t_r`**. -/
theorem nonlocked_local_t_gt_q_pow_two_b {q r a : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (hr3 : 3 ≤ r) (hrq : r ≠ q) (ha : 1 ≤ a)
    (hb : 1 ≤ (σ 1 (r ^ (2 * a))).factorization q)
    (hnonlock : orderOf (r : ZMod q) = 1 ∨ orderOf (r : ZMod q) < 2 * a + 1) :
    let b_r := (σ 1 (r ^ (2 * a))).factorization q
    let t_r := σ 1 (r ^ (2 * a)) / q ^ b_r
    q ^ (2 * b_r) < t_r := by
  intro b_r t_r
  by_cases hd1 : orderOf (r : ZMod q) = 1
  · exact (local_d1_bounds_ufep7 hq hq3 hr hr3 hrq ha hb hd1).1
  · have hd_lt : orderOf (r : ZMod q) < 2 * a + 1 := hnonlock.resolve_left hd1
    have hcore := local_order_tower_core_ufep7 hq hq3 hr hr3 hrq ha hb
    set d := orderOf (r : ZMod q)
    set u := (2 * a + 1) / d
    have hd_pos : 1 ≤ d := hcore.1
    have hdu_eq : d * u = 2 * a + 1 := hcore.2.2.2.2.1
    have hu_odd : Odd u := hcore.2.2.2.2.2.1
    have hu3 : 3 ≤ u := by
      rcases hu_odd with ⟨k, hk⟩
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        rw [hu1, mul_one] at hdu_eq
        omega
      omega
    obtain ⟨hd3, hq7, ha₀1, hbr_eq, h2qa_lt⟩ := hcore.2.2.2.2.2.2.2.2 hd1
    set a₀ := (σ 1 (r ^ (d - 1))).factorization q
    set c₀ := u.factorization q
    change b_r = a₀ + c₀ at hbr_eq
    have hexp_r : (u - 1) + u * (d - 1) = 2 * a := by
      zify [(show 1 ≤ u by omega), hd_pos]
      have hduZ : (d : ℤ) * (u : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast hdu_eq
      linarith
    have hmain_II : 2 ^ u * q ^ (u * a₀) < 3 * r ^ (2 * a) := by
      have hpow_lt : (2 * q ^ a₀) ^ u < (3 * r ^ (d - 1)) ^ u :=
        Nat.pow_lt_pow_left h2qa_lt (by omega)
      have h3pow : 3 ^ u = 3 * 3 ^ (u - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        2 ^ u * q ^ (u * a₀)
            = (2 * q ^ a₀) ^ u := by rw [mul_pow, ← pow_mul, mul_comm a₀ u]
        _ < (3 * r ^ (d - 1)) ^ u := hpow_lt
        _ = 3 ^ u * r ^ (u * (d - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (d - 1) u]
        _ = 3 * (3 ^ (u - 1) * r ^ (u * (d - 1))) := by rw [h3pow]; ring
        _ ≤ 3 * (r ^ (u - 1) * r ^ (u * (d - 1))) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr3 _))
        _ = 3 * r ^ (2 * a) := by rw [← pow_add, hexp_r]
    have h3br_le : 3 * b_r ≤ u * a₀ := by
      rcases Nat.eq_zero_or_pos c₀ with hc0 | hc1
      · rw [hbr_eq, hc0, add_zero]
        exact Nat.mul_le_mul_right a₀ hu3
      · have hqc_le_u : q ^ c₀ ≤ u := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u q)
        have h7c_le : 7 ^ c₀ ≤ u := le_trans (Nat.pow_le_pow_left hq7 c₀) hqc_le_u
        have h3c_le : 3 * c₀ ≤ u - 3 :=
          le_trans (three_mul_le_seven_pow_sub_three_ufep7 hc1) (Nat.sub_le_sub_right h7c_le 3)
        have h3a_add : 3 * a₀ + (u - 3) ≤ u * a₀ := by
          have h1 : (u - 3) * 1 ≤ (u - 3) * a₀ := Nat.mul_le_mul_left _ ha₀1
          zify [hu3] at h1 ⊢
          nlinarith
        have h3br_eq : 3 * b_r = 3 * a₀ + 3 * c₀ := by rw [hbr_eq]; ring
        omega
    have h3_lt_2u : 3 < 2 ^ u := by
      calc 3 < 2 ^ 3 := by decide
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu3
    have hq3b_lt_r : q ^ (3 * b_r) < r ^ (2 * a) := by
      have hmul : 3 * q ^ (3 * b_r) < 3 * r ^ (2 * a) := by
        calc
          3 * q ^ (3 * b_r) < 2 ^ u * q ^ (3 * b_r) :=
            Nat.mul_lt_mul_of_pos_right h3_lt_2u (pow_pos hq.pos _)
          _ ≤ 2 ^ u * q ^ (u * a₀) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos h3br_le)
          _ < 3 * r ^ (2 * a) := hmain_II
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hσ_eq : t_r * q ^ b_r = σ 1 (r ^ (2 * a)) := Nat.div_mul_cancel (Nat.ordProj_dvd _ q)
    have hmul : q ^ b_r * q ^ (2 * b_r) < q ^ b_r * t_r := by
      rw [← pow_add, show b_r + 2 * b_r = 3 * b_r by ring, mul_comm (q ^ b_r) t_r, hσ_eq]
      exact lt_trans hq3b_lt_r (pow_lt_sigma_pp_ufep7 hr (by omega))
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Internal product decomposition of `σ 1 (m' ^ 2)` into local `q`-free cofactors `t_r` and
local `q`-valuations `b_r`, giving `b ≤ ∑ b_r` and `∏ t_r ≤ t`. -/
private theorem m'_cofactor_prod_le_t_ufep7 {q m' b : ℕ}
    (hq : q.Prime) (hm'_pos : 0 < m') (hqb_dvd : q ^ b ∣ σ 1 (m' ^ 2)) :
    let B := ∑ r ∈ m'.primeFactors, (σ 1 (r ^ (2 * m'.factorization r))).factorization q
    let t := σ 1 (m' ^ 2) / q ^ b
    b ≤ B ∧
    (∀ r ∈ m'.primeFactors,
      1 ≤ σ 1 (r ^ (2 * m'.factorization r)) /
            q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q) ∧
    (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q)) ≤ t := by
  intro B t
  have hσ_prod : σ 1 (m' ^ 2) = ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
    sigma_sq_eq_prod_components_ufep7 hm'_pos
  have hσ_pos : 0 < σ 1 (m' ^ 2) := by
    rw [hσ_prod]
    exact Finset.prod_pos fun r hr ↦ sigma_pp_pos_ufep7 (Nat.prime_of_mem_primeFactors hr) _
  have hB_eq : (σ 1 (m' ^ 2)).factorization q = B := by
    rw [hσ_prod]
    exact Nat.factorization_prod_apply fun r hr ↦
      (sigma_pp_pos_ufep7 (Nat.prime_of_mem_primeFactors hr) _).ne'
  have hb_le_B : b ≤ B := by
    rw [← hB_eq]
    exact (hq.pow_dvd_iff_le_factorization hσ_pos.ne').mp hqb_dvd
  have htr_pos : ∀ r ∈ m'.primeFactors,
      1 ≤ σ 1 (r ^ (2 * m'.factorization r)) /
            q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q := by
    intro r hr
    have hpos := sigma_pp_pos_ufep7 (Nat.prime_of_mem_primeFactors hr) (2 * m'.factorization r)
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd _ q)) (pow_pos hq.pos _)
  have hprod_eq : (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q)) * q ^ B = σ 1 (m' ^ 2) := by
    rw [hσ_prod, ← prod_pow_eq_pow_sum_ufep7, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ Nat.div_mul_cancel (Nat.ordProj_dvd _ q)
  have hprod_le_t : (∏ r ∈ m'.primeFactors,
      (σ 1 (r ^ (2 * m'.factorization r)) /
        q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q)) ≤ t := by
    have hσ_t : t * q ^ b = σ 1 (m' ^ 2) := Nat.div_mul_cancel hqb_dvd
    have hmul : (∏ r ∈ m'.primeFactors,
        (σ 1 (r ^ (2 * m'.factorization r)) /
          q ^ (σ 1 (r ^ (2 * m'.factorization r))).factorization q)) * q ^ b ≤ t * q ^ b := by
      rw [hσ_t, ← hprod_eq]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos hb_le_B)
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq.pos b)
  exact ⟨hb_le_B, htr_pos, hprod_le_t⟩

/-- **Part 1, Thm 4 (`odd_perfect_fermat_gen_breaks_one_third`)**:
If an `α = 1` Euler generator `q` is a Fermat prime (`q - 1 = 2 ^ s`), then every prime
`r ∈ m'.primeFactors` with `q ∣ σ 1 (r ^ (2 * a_r))` has `orderOf (r : ZMod q) = 1`, yielding
`P.p ^ 11 < 8748 * n ^ 2` unconditionally and `P.p ^ 6 < 162 * n` for `5 ≤ q`. -/
theorem odd_perfect_fermat_gen_breaks_one_third {n q s : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) (hferm : q - 1 = 2 ^ s) :
    P.p ^ 11 < 8748 * n ^ 2 ∧ (5 ≤ q → P.p ^ 6 < 162 * n) := by
  have hcore := euler_gen_qb_core_ufep7 hodd hperf P hα1 hq_mem hp_dvd
  set e := P.m.factorization q
  set h := (P.p + 1) / 2
  set f := h.factorization q
  set b := 2 * e - f
  set m' := P.m / q ^ e
  set t := σ 1 (m' ^ 2) / q ^ b
  have hq_pr : q.Prime := hcore.1
  have hq3 : 3 ≤ q := hcore.2.2.1
  have hm'_pos : 0 < m' := hcore.2.2.2.2.2.1
  have hm'_odd : Odd m' := hcore.2.2.2.2.2.2.1
  have hcop_qm' : Nat.Coprime q m' := hcore.2.2.2.2.2.2.2.1
  have hb1 : 1 ≤ b := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqb_dvd : q ^ b ∣ σ 1 (m' ^ 2) := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_lt_3qb : P.p < 3 * q ^ b :=
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htp3_6n : t * P.p ^ 3 < 6 * n :=
    hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hb_le_B, htr_pos, hprod_le_t⟩ := m'_cofactor_prod_le_t_ufep7 hq_pr hm'_pos hqb_dvd
  set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization q
  set t_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * m'.factorization r)) / q ^ b_fn r
  have hlocal_d1 : ∀ r ∈ m'.primeFactors, 1 ≤ b_fn r →
      q ^ (5 * b_fn r) < (t_fn r) ^ 2 ∧ (5 ≤ q → q ^ (3 * b_fn r) < t_fn r) := by
    intro r hr hbr1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_odd : Odd r := odd_of_dvd_odd_ufep7 hm'_odd (Nat.dvd_of_mem_primeFactors hr)
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨u, hu⟩; omega
    have hrq : r ≠ q := fun heq ↦
      (hq_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ Nat.dvd_of_mem_primeFactors hr)
    have ha1 : 1 ≤ m'.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    have hloc := local_order_tower_core_ufep7 hq_pr hq3 hr_pr hr3 hrq ha1 hbr1
    have hd_odd : Odd (orderOf (r : ZMod q)) := hloc.2.1
    have hd_dvd_2s : orderOf (r : ZMod q) ∣ 2 ^ s := hferm ▸ hloc.2.2.1
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_2s
    have hd1 : orderOf (r : ZMod q) = 1 := by
      cases j with
      | zero => simpa only [pow_zero] using hj_eq
      | succ k =>
        exfalso
        have hev : Even (orderOf (r : ZMod q)) := by
          rw [hj_eq, pow_succ']; exact ⟨2 ^ k, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hd_odd) hev
    have hd1b := local_d1_bounds_ufep7 hq_pr hq3 hr_pr hr3 hrq ha1 hbr1 hd1
    exact ⟨hd1b.2.1, hd1b.2.2⟩
  -- Global `q ^ (5 * b) ≤ t ^ 2`:
  have hq5b_le_t2 : q ^ (5 * b) ≤ t ^ 2 := by
    have hprod_le : ∏ r ∈ m'.primeFactors, q ^ (5 * b_fn r) ≤
        ∏ r ∈ m'.primeFactors, (t_fn r) ^ 2 := by
      refine Finset.prod_le_prod fun r hr ↦ ?_
      rcases Nat.eq_zero_or_pos (b_fn r) with h0 | h1
      · rw [h0, mul_zero, pow_zero]
        exact one_le_pow₀ (htr_pos r hr)
      · exact (hlocal_d1 r hr h1).1.le
    calc
      q ^ (5 * b) ≤ q ^ (5 * ∑ r ∈ m'.primeFactors, b_fn r) :=
        Nat.pow_le_pow_right hq_pr.pos (Nat.mul_le_mul_left 5 hb_le_B)
      _ = q ^ (∑ r ∈ m'.primeFactors, 5 * b_fn r) := by rw [Finset.mul_sum]
      _ = ∏ r ∈ m'.primeFactors, q ^ (5 * b_fn r) := (prod_pow_eq_pow_sum_ufep7 ..).symm
      _ ≤ ∏ r ∈ m'.primeFactors, (t_fn r) ^ 2 := hprod_le
      _ = (∏ r ∈ m'.primeFactors, t_fn r) ^ 2 := Finset.prod_pow m'.primeFactors 2 t_fn
      _ ≤ t ^ 2 := Nat.pow_le_pow_left hprod_le_t 2
  have hp11 : P.p ^ 11 < 8748 * n ^ 2 := by
    have hA : P.p ^ 5 < 243 * q ^ (5 * b) := by
      have h := Nat.pow_lt_pow_left hp_lt_3qb (by decide : 5 ≠ 0)
      rw [mul_pow, ← pow_mul, mul_comm b 5] at h
      exact h
    have hB : t ^ 2 * P.p ^ 6 < 36 * n ^ 2 := by
      have h := Nat.pow_lt_pow_left htp3_6n (by decide : 2 ≠ 0)
      have hL : (t * P.p ^ 3) ^ 2 = t ^ 2 * P.p ^ 6 := by ring
      have hR : (6 * n) ^ 2 = 36 * n ^ 2 := by ring
      rwa [hL, hR] at h
    calc
      P.p ^ 11 = P.p ^ 5 * P.p ^ 6 := by ring
      _ < (243 * q ^ (5 * b)) * P.p ^ 6 :=
        Nat.mul_lt_mul_of_pos_right hA (pow_pos P.hp_prime.pos 6)
      _ = 243 * (q ^ (5 * b) * P.p ^ 6) := by ring
      _ ≤ 243 * (t ^ 2 * P.p ^ 6) :=
        Nat.mul_le_mul_left 243 (Nat.mul_le_mul_right (P.p ^ 6) hq5b_le_t2)
      _ < 243 * (36 * n ^ 2) := Nat.mul_lt_mul_of_pos_left hB (by decide)
      _ = 8748 * n ^ 2 := by ring
  have hp6 : 5 ≤ q → P.p ^ 6 < 162 * n := by
    intro hq5
    have hq3b_le_t : q ^ (3 * b) ≤ t := by
      have hprod_le : ∏ r ∈ m'.primeFactors, q ^ (3 * b_fn r) ≤
          ∏ r ∈ m'.primeFactors, t_fn r := by
        refine Finset.prod_le_prod fun r hr ↦ ?_
        rcases Nat.eq_zero_or_pos (b_fn r) with h0 | h1
        · rw [h0, mul_zero, pow_zero]; exact htr_pos r hr
        · exact ((hlocal_d1 r hr h1).2 hq5).le
      calc
        q ^ (3 * b) ≤ q ^ (3 * ∑ r ∈ m'.primeFactors, b_fn r) :=
          Nat.pow_le_pow_right hq_pr.pos (Nat.mul_le_mul_left 3 hb_le_B)
        _ = q ^ (∑ r ∈ m'.primeFactors, 3 * b_fn r) := by rw [Finset.mul_sum]
        _ = ∏ r ∈ m'.primeFactors, q ^ (3 * b_fn r) := (prod_pow_eq_pow_sum_ufep7 ..).symm
        _ ≤ ∏ r ∈ m'.primeFactors, t_fn r := hprod_le
        _ ≤ t := hprod_le_t
    have hA : P.p ^ 3 < 27 * q ^ (3 * b) := by
      have h := Nat.pow_lt_pow_left hp_lt_3qb (by decide : 3 ≠ 0)
      rw [mul_pow, ← pow_mul, mul_comm b 3] at h
      exact h
    calc
      P.p ^ 6 = P.p ^ 3 * P.p ^ 3 := by ring
      _ < (27 * q ^ (3 * b)) * P.p ^ 3 :=
        Nat.mul_lt_mul_of_pos_right hA (pow_pos P.hp_prime.pos 3)
      _ = 27 * (q ^ (3 * b) * P.p ^ 3) := by ring
      _ ≤ 27 * (t * P.p ^ 3) :=
        Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right (P.p ^ 3) hq3b_le_t)
      _ < 27 * (6 * n) := Nat.mul_lt_mul_of_pos_left htp3_6n (by decide)
      _ = 162 * n := by ring
  exact ⟨hp11, hp6⟩

/-- **Part 1, Thm 5 (`odd_perfect_order_tower_three_tenths_dichotomy`)**:
For every `α = 1` Euler generator `q ∣ m` with `P.p ∣ σ 1 (q ^ (2 * e))`, either
`P.p ^ 10 < 648 * n ^ 3` (breaking `3 / 10 < 1 / 3`) or `5 * b_non < b`
(in fact even `6 * b_non < b`), where `b_non` sums `v_q(σ 1 (r ^ (2 * a_r)))` over all
non-locked `r ∈ m'.primeFactors`. -/
theorem odd_perfect_order_tower_three_tenths_dichotomy {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq_mem : q ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :
    let e := P.m.factorization q
    let f := ((P.p + 1) / 2).factorization q
    let b := 2 * e - f
    let m' := P.m / q ^ e
    let S_non := m'.primeFactors.filter (fun r : ℕ ↦
      orderOf (r : ZMod q) = 1 ∨ orderOf (r : ZMod q) < 2 * m'.factorization r + 1)
    let b_non := ∑ r ∈ S_non, (σ 1 (r ^ (2 * m'.factorization r))).factorization q
    P.p ^ 10 < 648 * n ^ 3 ∨ 5 * b_non < b := by
  intro e f b m' S_non b_non
  by_cases h5 : 5 * b_non < b
  · exact Or.inr h5
  · left
    have hcore := euler_gen_qb_core_ufep7 hodd hperf P hα1 hq_mem hp_dvd
    have hq_pr : q.Prime := hcore.1
    have hq3 : 3 ≤ q := hcore.2.2.1
    have hm'_pos : 0 < m' := hcore.2.2.2.2.2.1
    have hm'_odd : Odd m' := hcore.2.2.2.2.2.2.1
    have hcop_qm' : Nat.Coprime q m' := hcore.2.2.2.2.2.2.2.1
    have hqb_dvd : q ^ b ∣ σ 1 (m' ^ 2) := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hp_lt_3qb : P.p < 3 * q ^ b :=
      hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have htp3_6n : (σ 1 (m' ^ 2) / q ^ b) * P.p ^ 3 < 6 * n :=
      hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    set t := σ 1 (m' ^ 2) / q ^ b
    obtain ⟨_, htr_pos, hprod_le_t⟩ := m'_cofactor_prod_le_t_ufep7 hq_pr hm'_pos hqb_dvd
    set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization q
    set t_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * m'.factorization r)) / q ^ b_fn r
    have hq2bnon_le_t : q ^ (2 * b_non) ≤ t := by
      have hprod_non : ∏ r ∈ S_non, q ^ (2 * b_fn r) ≤ ∏ r ∈ S_non, t_fn r := by
        refine Finset.prod_le_prod fun r hr ↦ ?_
        have hrm : r ∈ m'.primeFactors := (Finset.mem_filter.mp hr).1
        have hnl : orderOf (r : ZMod q) = 1 ∨ orderOf (r : ZMod q) < 2 * m'.factorization r + 1 :=
          (Finset.mem_filter.mp hr).2
        rcases Nat.eq_zero_or_pos (b_fn r) with h0 | h1
        · rw [h0, mul_zero, pow_zero]; exact htr_pos r hrm
        · have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hrm
          have hr_odd : Odd r := odd_of_dvd_odd_ufep7 hm'_odd (Nat.dvd_of_mem_primeFactors hrm)
          have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨u, hu⟩; omega
          have hrq : r ≠ q := fun heq ↦
            (hq_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ Nat.dvd_of_mem_primeFactors hrm)
          have ha1 : 1 ≤ m'.factorization r :=
            (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hrm)
          exact (nonlocked_local_t_gt_q_pow_two_b hq_pr hq3 hr_pr hr3 hrq ha1 h1 hnl).le
      have hsub_le : ∏ r ∈ S_non, t_fn r ≤ ∏ r ∈ m'.primeFactors, t_fn r :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          fun r hr _ ↦ htr_pos r hr
      calc
        q ^ (2 * b_non) = q ^ (∑ r ∈ S_non, 2 * b_fn r) := by rw [Finset.mul_sum]
        _ = ∏ r ∈ S_non, q ^ (2 * b_fn r) := (prod_pow_eq_pow_sum_ufep7 ..).symm
        _ ≤ ∏ r ∈ S_non, t_fn r := hprod_non
        _ ≤ ∏ r ∈ m'.primeFactors, t_fn r := hsub_le
        _ ≤ t := hprod_le_t
    have hqb_le_t3 : q ^ b ≤ t ^ 3 := by
      calc
        q ^ b ≤ q ^ (6 * b_non) := Nat.pow_le_pow_right hq_pr.pos (by omega)
        _ = (q ^ (2 * b_non)) ^ 3 := by rw [← pow_mul, show 2 * b_non * 3 = 6 * b_non by ring]
        _ ≤ t ^ 3 := Nat.pow_le_pow_left hq2bnon_le_t 3
    have hB : t ^ 3 * P.p ^ 9 < 216 * n ^ 3 := by
      have h := Nat.pow_lt_pow_left htp3_6n (by decide : 3 ≠ 0)
      have hL : (t * P.p ^ 3) ^ 3 = t ^ 3 * P.p ^ 9 := by ring
      have hR : (6 * n) ^ 3 = 216 * n ^ 3 := by ring
      rwa [hL, hR] at h
    calc
      P.p ^ 10 = P.p * P.p ^ 9 := by ring
      _ < (3 * q ^ b) * P.p ^ 9 := Nat.mul_lt_mul_of_pos_right hp_lt_3qb (pow_pos P.hp_prime.pos 9)
      _ = 3 * (q ^ b * P.p ^ 9) := by ring
      _ ≤ 3 * (t ^ 3 * P.p ^ 9) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (P.p ^ 9) hqb_le_t3)
      _ < 3 * (216 * n ^ 3) := Nat.mul_lt_mul_of_pos_left hB (by decide)
      _ = 648 * n ^ 3 := by ring

/-! ### Part 2 — Unconditional Attack on the Pell-7 Wall (`q = 7`) -/

private theorem not_dvd_sq_add_add_one_of_zmod_ufep7 {m r : ℕ}
    (hz : ∀ x : ZMod m, x ^ 2 + x + 1 ≠ 0) : ¬ m ∣ r ^ 2 + r + 1 := by
  intro hd
  have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ m).mpr hd
  push_cast at h0
  exact hz (r : ZMod m) h0

private theorem not_sq_between_ufep7 {x k N : ℕ} (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) :
    x ^ 2 ≠ N := by
  intro h
  rcases le_or_gt x k with hle | hgt
  · have := Nat.pow_le_pow_left hle 2; omega
  · have := Nat.pow_le_pow_left (show k + 1 ≤ x by omega) 2; omega

/-- **Part 2, Thm 6 (`pell7_locked_t_ge_13`)**:
For every odd prime `r`, `b ≥ 1`, and `t` with `r ^ 2 + r + 1 = t * 7 ^ b` and `¬ 7 ∣ t`,
we have `13 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t` (using the complete 3-adic Skolem solution
`pell_tower_q7_no_odd_prime_t_in_1_3_7_9`). -/
theorem pell7_locked_t_ge_13 {r b t : ℕ} (hr : r.Prime) (hr_odd : Odd r) (_hb : 1 ≤ b)
    (heq : r ^ 2 + r + 1 = t * 7 ^ b) (_h7t : ¬ 7 ∣ t) :
    13 ≤ t ∧ Odd t ∧ ¬ 9 ∣ t := by
  have hsum_odd : Odd (r ^ 2 + r + 1) := by
    rcases hr_odd with ⟨u, hu⟩
    exact ⟨2 * u ^ 2 + 3 * u + 1, by rw [hu]; ring⟩
  have ht_odd : Odd t := odd_of_dvd_odd_ufep7 hsum_odd ⟨7 ^ b, heq⟩
  have hnot9 : ¬ 9 ∣ t := fun h9 ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 9) (r := r) (by decide)
      (dvd_trans h9 ⟨7 ^ b, heq⟩)
  have hnot5 : ¬ 5 ∣ t := fun h5 ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 5) (r := r) (by decide)
      (dvd_trans h5 ⟨7 ^ b, heq⟩)
  have hnot11 : ¬ 11 ∣ t := fun h11 ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 11) (r := r) (by decide)
      (dvd_trans h11 ⟨7 ^ b, heq⟩)
  have h4eq : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ b := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  have hge13 : 13 ≤ t := by
    by_contra hlt
    rcases ht_odd with ⟨u, hu⟩
    have hcases : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pell_tower_q7_no_odd_prime_t_in_1_3_7_9 r b 1 hr hr_odd (by decide) h4eq
    · exact pell_tower_q7_no_odd_prime_t_in_1_3_7_9 r b 3 hr hr_odd (by decide) h4eq
    · exact hnot5 dvd_rfl
    · exact pell_tower_q7_no_odd_prime_t_in_1_3_7_9 r b 7 hr hr_odd (by decide) h4eq
    · exact pell_tower_q7_no_odd_prime_t_in_1_3_7_9 r b 9 hr hr_odd (by decide) h4eq
    · exact hnot11 dvd_rfl
  exact ⟨hge13, ht_odd, hnot9⟩

/-- Shared local classification for `q = 7` and `r ∈ m'.primeFactors`: either `b_r = 0`,
or `r` is non-locked (`7 ^ (2 * b_r) < t_r`), or `r` is Pell-7 locked (`a_r = 1`, `13 ≤ t_r`). -/
private theorem pell7_local_trichotomy_ufep7 {n r : ℕ}
    (P : OddPerfectParams n) (hm_eq : P.m = 7 ^ P.m.factorization 7 * (P.m / 7 ^ P.m.factorization 7))
    (hm'_pos : 0 < P.m / 7 ^ P.m.factorization 7)
    (hm'_odd : Odd (P.m / 7 ^ P.m.factorization 7))
    (hcop_7m' : Nat.Coprime 7 (P.m / 7 ^ P.m.factorization 7))
    (hr : r ∈ (P.m / 7 ^ P.m.factorization 7).primeFactors) :
    let m' := P.m / 7 ^ P.m.factorization 7
    let a_r := m'.factorization r
    let b_r := (σ 1 (r ^ (2 * a_r))).factorization 7
    let t_r := σ 1 (r ^ (2 * a_r)) / 7 ^ b_r
    r ∈ P.m.primeFactors ∧ r ≠ 7 ∧ r.Prime ∧ Odd r ∧ P.m.factorization r = a_r ∧ 1 ≤ a_r ∧
    (b_r = 0 ∨
     (1 ≤ b_r ∧ 7 ^ (2 * b_r) < t_r) ∨
     (a_r = 1 ∧ 1 ≤ b_r ∧
       b_r = (r ^ 2 + r + 1).factorization 7 ∧
       t_r = (r ^ 2 + r + 1) / 7 ^ b_r ∧
       r ^ 2 + r + 1 = t_r * 7 ^ b_r ∧ ¬ 7 ∣ t_r ∧ 13 ≤ t_r ∧ Odd t_r ∧ ¬ 9 ∣ t_r)) := by
  intro m' a_r b_r t_r
  have h7_pr : Nat.Prime 7 := by decide
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
  have hr_odd : Odd r := odd_of_dvd_odd_ufep7 hm'_odd hr_dvd_m'
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨u, hu⟩; omega
  have hr7 : r ≠ 7 := fun heq ↦
    (h7_pr.coprime_iff_not_dvd.mp hcop_7m') (dvd_trans (dvd_of_eq heq.symm) hr_dvd_m')
  have hm_pos : 0 < P.m := m_pos_ufep7 P
  have hr_m : r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, hm_eq ▸ dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
  have h7_fac_r : (7 : ℕ).factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hr7 ((Nat.prime_dvd_prime_iff_eq hr_pr h7_pr).mp hd)
  have hfac_eq : P.m.factorization r = a_r := by
    conv_lhs => rw [hm_eq]
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hm'_pos.ne', add_apply,
      Nat.factorization_pow, smul_apply, h7_fac_r, smul_zero, zero_add]
  have ha1 : 1 ≤ a_r := (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
  refine ⟨hr_m, hr7, hr_pr, hr_odd, hfac_eq, ha1, ?_⟩
  rcases Nat.eq_zero_or_pos b_r with hb0 | hb1
  · exact Or.inl hb0
  · by_cases hnl : orderOf (r : ZMod 7) = 1 ∨ orderOf (r : ZMod 7) < 2 * a_r + 1
    · right; left
      exact ⟨hb1, nonlocked_local_t_gt_q_pow_two_b h7_pr (by decide) hr_pr hr3 hr7 ha1 hb1 hnl⟩
    · right; right
      have hloc := local_order_tower_core_ufep7 h7_pr (by decide) hr_pr hr3 hr7 ha1 hb1
      set d := orderOf (r : ZMod 7)
      have hd_ne1 : d ≠ 1 := fun h ↦ hnl (Or.inl h)
      have hd_ge : 2 * a_r + 1 ≤ d := by
        by_contra hlt; exact hnl (Or.inr (by omega))
      have hd_dvd_6 : d ∣ 6 := hloc.2.2.1
      have hd_odd : Odd d := hloc.2.1
      have hd_le_6 : d ≤ 6 := Nat.le_of_dvd (by decide) hd_dvd_6
      have hd_eq3 : d = 3 := by
        rcases hd_odd with ⟨u, hu⟩
        have hcases : d = 1 ∨ d = 3 ∨ d = 5 := by omega
        rcases hcases with h1 | h3 | h5
        · exact absurd h1 hd_ne1
        · exact h3
        · rw [h5] at hd_dvd_6; exact absurd hd_dvd_6 (by decide)
      have ha_eq1 : a_r = 1 := by omega
      have hσ_eq_poly : σ 1 (r ^ (2 * a_r)) = r ^ 2 + r + 1 := by
        rw [ha_eq1, mul_one, sigma_one_prime_pow hr_pr, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        ring
      have hbr_poly : b_r = (r ^ 2 + r + 1).factorization 7 := by dsimp only [b_r]; rw [hσ_eq_poly]
      have htr_poly : t_r = (r ^ 2 + r + 1) / 7 ^ b_r := by dsimp only [t_r]; rw [hσ_eq_poly]
      have hmul_eq : r ^ 2 + r + 1 = t_r * 7 ^ b_r := by
        rw [← hσ_eq_poly]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd _ 7)).symm
      have h7_ndvd_tr : ¬ 7 ∣ t_r := by
        dsimp only [t_r, b_r]
        exact Nat.not_dvd_ordCompl h7_pr (sigma_pp_pos_ufep7 hr_pr _).ne'
      obtain ⟨h13, hodd_t, hnot9⟩ := pell7_locked_t_ge_13 hr_pr hr_odd hb1 hmul_eq h7_ndvd_tr
      exact ⟨ha_eq1, hb1, hbr_poly, htr_poly, hmul_eq, h7_ndvd_tr, h13, hodd_t, hnot9⟩

/-- **Part 2, Thm 7 (`pell7_bounded_local_val_breaks_one_third`)**:
If `q = 7` is an `α = 1` Euler generator and every Pell-7 locked prime `r ∈ P.m.primeFactors`
(`r ≠ 7`, `v_r(m) = 1`) satisfies `v_7(r^2 + r + 1) ≤ B₀` (`1 ≤ B₀`), then
`15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5) < 7 ^ (8 * B₀ + 5) * n ^ (4 * B₀)`
(strictly breaking `1/3` for ALL `B₀ ≥ 1`, using `13 ^ 4 = 28561 > 16807 = 7 ^ 5`). -/
theorem pell7_bounded_local_val_breaks_one_third {n B₀ : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h7_mem : 7 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7))) (hB₀ : 1 ≤ B₀)
    (hbound : ∀ r ∈ P.m.primeFactors, r ≠ 7 → P.m.factorization r = 1 →
      (r ^ 2 + r + 1).factorization 7 ≤ B₀) :
    15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5) < 7 ^ (8 * B₀ + 5) * n ^ (4 * B₀) := by
  have hcore := euler_gen_qb_core_ufep7 hodd hperf P hα1 h7_mem hp_dvd
  set e := P.m.factorization 7
  set f := ((P.p + 1) / 2).factorization 7
  set b := 2 * e - f
  set m' := P.m / 7 ^ e
  set t := σ 1 (m' ^ 2) / 7 ^ b
  have h7_pr : Nat.Prime 7 := hcore.1
  have hm_eq : P.m = 7 ^ e * m' := hcore.2.2.2.2.1
  have hm'_pos : 0 < m' := hcore.2.2.2.2.2.1
  have hm'_odd : Odd m' := hcore.2.2.2.2.2.2.1
  have hcop_7m' : Nat.Coprime 7 m' := hcore.2.2.2.2.2.2.2.1
  have hqb_dvd : 7 ^ b ∣ σ 1 (m' ^ 2) := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h5p_lt : 5 * P.p < 7 * 7 ^ b := by
    have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa only [show (7 : ℕ) - 2 = 5 by decide] using h
  have h15_lt : 15 * t * P.p ^ 3 < 49 * n := by
    have h : (7 - 1) * (7 - 2) * t * P.p ^ 3 < 2 * 7 ^ 2 * n :=
      hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 2 * (15 * t * P.p ^ 3) < 2 * (49 * n) := by
      have hL : 2 * (15 * t * P.p ^ 3) = (7 - 1) * (7 - 2) * t * P.p ^ 3 := by ring
      have hR : 2 * (49 * n) = 2 * 7 ^ 2 * n := by ring
      rwa [hL, hR]
    exact Nat.lt_of_mul_lt_mul_left h2
  obtain ⟨hb_le_B, htr_pos, hprod_le_t⟩ := m'_cofactor_prod_le_t_ufep7 h7_pr hm'_pos hqb_dvd
  set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7
  set t_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * m'.factorization r)) / 7 ^ b_fn r
  have hlocal_pow : ∀ r ∈ m'.primeFactors, 7 ^ (5 * b_fn r) ≤ (t_fn r) ^ (4 * B₀) := by
    intro r hr
    obtain ⟨hr_m, hr7, _, _, hfac_eq, _, htri⟩ :=
      pell7_local_trichotomy_ufep7 P hm_eq hm'_pos hm'_odd hcop_7m' hr
    rcases htri with hb0 | ⟨_, hnl⟩ | ⟨ha1, _, hbr_poly, _, _, _, h13, _, _⟩
    · change b_fn r = 0 at hb0
      rw [hb0, mul_zero, pow_zero]; exact one_le_pow₀ (htr_pos r hr)
    · change 7 ^ (2 * b_fn r) < t_fn r at hnl
      have hexp : 5 * b_fn r ≤ 2 * b_fn r * (4 * B₀) := by nlinarith
      calc
        7 ^ (5 * b_fn r) ≤ 7 ^ (2 * b_fn r * (4 * B₀)) := Nat.pow_le_pow_right (by decide) hexp
        _ = (7 ^ (2 * b_fn r)) ^ (4 * B₀) := by rw [pow_mul]
        _ ≤ (t_fn r) ^ (4 * B₀) := Nat.pow_le_pow_left hnl.le (4 * B₀)
    · change b_fn r = (r ^ 2 + r + 1).factorization 7 at hbr_poly
      change 13 ≤ t_fn r at h13
      have hbr_le_B0 : b_fn r ≤ B₀ := by
        rw [hbr_poly]
        exact hbound r hr_m hr7 (hfac_eq.trans ha1)
      have h75_134 : 7 ^ 5 ≤ 13 ^ 4 := by decide
      calc
        7 ^ (5 * b_fn r) ≤ 7 ^ (5 * B₀) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 hbr_le_B0)
        _ = (7 ^ 5) ^ B₀ := by rw [pow_mul]
        _ ≤ (13 ^ 4) ^ B₀ := Nat.pow_le_pow_left h75_134 B₀
        _ = 13 ^ (4 * B₀) := by rw [← pow_mul]
        _ ≤ (t_fn r) ^ (4 * B₀) := Nat.pow_le_pow_left h13 (4 * B₀)
  have h75b_le : 7 ^ (5 * b) ≤ t ^ (4 * B₀) := by
    calc
      7 ^ (5 * b) ≤ 7 ^ (5 * ∑ r ∈ m'.primeFactors, b_fn r) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 hb_le_B)
      _ = 7 ^ (∑ r ∈ m'.primeFactors, 5 * b_fn r) := by rw [Finset.mul_sum]
      _ = ∏ r ∈ m'.primeFactors, 7 ^ (5 * b_fn r) := (prod_pow_eq_pow_sum_ufep7 ..).symm
      _ ≤ ∏ r ∈ m'.primeFactors, (t_fn r) ^ (4 * B₀) := Finset.prod_le_prod hlocal_pow
      _ = (∏ r ∈ m'.primeFactors, t_fn r) ^ (4 * B₀) := Finset.prod_pow m'.primeFactors (4 * B₀) t_fn
      _ ≤ t ^ (4 * B₀) := Nat.pow_le_pow_left hprod_le_t (4 * B₀)
  have hA : (15 * t * P.p ^ 3) ^ (4 * B₀) < (49 * n) ^ (4 * B₀) :=
    Nat.pow_lt_pow_left h15_lt (by omega)
  have hB : (5 * P.p) ^ 5 < (7 * 7 ^ b) ^ 5 := Nat.pow_lt_pow_left h5p_lt (by decide)
  have hmul : 7 ^ (5 * b) * (15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5)) <
      7 ^ (5 * b) * (7 ^ (8 * B₀ + 5) * n ^ (4 * B₀)) := by
    have hL : t ^ (4 * B₀) * (15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5)) =
        (15 * t * P.p ^ 3) ^ (4 * B₀) * (5 * P.p) ^ 5 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, show 3 * (4 * B₀) = 12 * B₀ by ring, pow_add]
      ring
    have hR : (49 * n) ^ (4 * B₀) * (7 * 7 ^ b) ^ 5 =
        7 ^ (5 * b) * (7 ^ (8 * B₀ + 5) * n ^ (4 * B₀)) := by
      have h49 : (49 : ℕ) ^ (4 * B₀) = 7 ^ (8 * B₀) := by
        rw [show (49 : ℕ) = 7 ^ 2 by decide, ← pow_mul, show 2 * (4 * B₀) = 8 * B₀ by ring]
      rw [mul_pow, mul_pow, h49, ← pow_mul, mul_comm b 5, pow_add 7 (8 * B₀) 5]
      ring
    calc
      7 ^ (5 * b) * (15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5))
          ≤ t ^ (4 * B₀) * (15 ^ (4 * B₀) * 5 ^ 5 * P.p ^ (12 * B₀ + 5)) :=
            Nat.mul_le_mul_right _ h75b_le
      _ = (15 * t * P.p ^ 3) ^ (4 * B₀) * (5 * P.p) ^ 5 := hL
      _ < (49 * n) ^ (4 * B₀) * (7 * 7 ^ b) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt hA hB
      _ = 7 ^ (5 * b) * (7 ^ (8 * B₀ + 5) * n ^ (4 * B₀)) := hR
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Finite verification ruling out `t ^ 3 ≤ 7 ^ b` for all `1 ≤ b ≤ 6` in Pell-7 locked triples. -/
private theorem pell7_no_small_b_cube_le_ufep7 {r b t : ℕ}
    (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (h13 : 13 ≤ t) (ht_odd : Odd t)
    (h7t : ¬ 7 ∣ t) (h9t : ¬ 9 ∣ t) (heq : r ^ 2 + r + 1 = t * 7 ^ b) :
    ¬ (t ^ 3 ≤ 7 ^ b) := by
  intro hcube
  have hnot5 : ¬ 5 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 5) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot11 : ¬ 11 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 11) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot17 : ¬ 17 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 17) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot23 : ¬ 23 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 23) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot29 : ¬ 29 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 29) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot41 : ¬ 41 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 41) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hnot47 : ¬ 47 ∣ t := fun h ↦
    not_dvd_sq_add_add_one_of_zmod_ufep7 (m := 47) (r := r) (by decide) (dvd_trans h ⟨7 ^ b, heq⟩)
  have hsq_eq : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ b := by
    have : (2 * r + 1) ^ 2 + 3 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  have ht_le47 : t ≤ 47 := by
    have h7b_le : 7 ^ b ≤ 7 ^ 6 := Nat.pow_le_pow_right (by decide) hb6
    have ht3_le : t ^ 3 ≤ 49 ^ 3 := le_trans hcube (le_trans h7b_le (by decide : 7 ^ 6 ≤ 49 ^ 3))
    have ht_le49 : t ≤ 49 := by
      by_contra hgt
      have := Nat.pow_le_pow_left (show 50 ≤ t by omega) 3
      omega
    rcases ht_odd with ⟨u, hu⟩
    have hne49 : t ≠ 49 := fun h ↦ h7t (by rw [h]; decide)
    omega
  have ht_odd_cases : t = 13 ∨ t = 15 ∨ t = 17 ∨ t = 19 ∨ t = 21 ∨ t = 23 ∨ t = 25 ∨ t = 27 ∨
      t = 29 ∨ t = 31 ∨ t = 33 ∨ t = 35 ∨ t = 37 ∨ t = 39 ∨ t = 41 ∨ t = 43 ∨ t = 45 ∨ t = 47 := by
    rcases ht_odd with ⟨u, hu⟩; omega
  have ht_cases : t = 13 ∨ t = 19 ∨ t = 31 ∨ t = 37 ∨ t = 39 ∨ t = 43 := by
    rcases ht_odd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd (by decide) hnot5
    · exact absurd (by decide) hnot17
    · exact Or.inr (Or.inl rfl)
    · exact absurd (by decide) h7t
    · exact absurd (by decide) hnot23
    · exact absurd (by decide) hnot5
    · exact absurd (by decide) h9t
    · exact absurd (by decide) hnot29
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (by decide) hnot11
    · exact absurd (by decide) hnot5
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd (by decide) hnot41
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd (by decide) hnot5
    · exact absurd (by decide) hnot47
  have hb_cases : b ≤ 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases hb_cases with hb3 | rfl | rfl | rfl
  · have h1 : 13 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left h13 3
    have h2 : 7 ^ b ≤ 7 ^ 3 := Nat.pow_le_pow_right (by decide) hb3
    omega
  · rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 353) (N := 124849)
        (by decide) (by decide) (by omega)
    all_goals omega
  · rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 934) (N := 873961)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 1130) (N := 1277329)
        (by decide) (by decide) (by omega)
    all_goals omega
  · rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 2473) (N := 6117745)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 2990) (N := 8941321)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 3819) (N := 14588473)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 4172) (N := 17412049)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 4284) (N := 18353241)
        (by decide) (by decide) (by omega)
    · exact not_sq_between_ufep7 (x := 2 * r + 1) (k := 4498) (N := 20235625)
        (by decide) (by decide) (by omega)

/-- **Part 2, Thm 8 (`pell7_unconditional_three_tenths_dichotomy`)**:
Unconditionally (zero `B₀`, arbitrary `e ≥ 1`), for an `α = 1` Euler generator `q = 7`, either
`16875 * P.p ^ 10 < 823543 * n ^ 3` (breaking `3 / 10 < 1 / 3`), or there exists a Pell-7 locked
prime `r ∈ P.m.primeFactors` (`r ≠ 7`, `v_r(m) = 1`) with `7 ≤ b_r`, `13 ≤ t_r`, and
`t_r ^ 3 ≤ 7 ^ b_r`. -/
theorem pell7_unconditional_three_tenths_dichotomy {n : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h7_mem : 7 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7))) :
    16875 * P.p ^ 10 < 823543 * n ^ 3 ∨
    ∃ r ∈ P.m.primeFactors, r ≠ 7 ∧ P.m.factorization r = 1 ∧
      let b_r := (r ^ 2 + r + 1).factorization 7
      let t_r := (r ^ 2 + r + 1) / 7 ^ b_r
      7 ≤ b_r ∧ 13 ≤ t_r ∧ t_r ^ 3 ≤ 7 ^ b_r := by
  by_cases hex : ∃ r ∈ P.m.primeFactors, r ≠ 7 ∧ P.m.factorization r = 1 ∧
      let b_r := (r ^ 2 + r + 1).factorization 7
      let t_r := (r ^ 2 + r + 1) / 7 ^ b_r
      7 ≤ b_r ∧ 13 ≤ t_r ∧ t_r ^ 3 ≤ 7 ^ b_r
  · exact Or.inr hex
  · left
    have hcore := euler_gen_qb_core_ufep7 hodd hperf P hα1 h7_mem hp_dvd
    set e := P.m.factorization 7
    set f := ((P.p + 1) / 2).factorization 7
    set b := 2 * e - f
    set m' := P.m / 7 ^ e
    set t := σ 1 (m' ^ 2) / 7 ^ b
    have h7_pr : Nat.Prime 7 := hcore.1
    have hm_eq : P.m = 7 ^ e * m' := hcore.2.2.2.2.1
    have hm'_pos : 0 < m' := hcore.2.2.2.2.2.1
    have hm'_odd : Odd m' := hcore.2.2.2.2.2.2.1
    have hcop_7m' : Nat.Coprime 7 m' := hcore.2.2.2.2.2.2.2.1
    have hqb_dvd : 7 ^ b ∣ σ 1 (m' ^ 2) := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h5p_lt : 5 * P.p < 7 * 7 ^ b := by
      have h := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simpa only [show (7 : ℕ) - 2 = 5 by decide] using h
    have h15_lt : 15 * t * P.p ^ 3 < 49 * n := by
      have h : (7 - 1) * (7 - 2) * t * P.p ^ 3 < 2 * 7 ^ 2 * n :=
        hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : 2 * (15 * t * P.p ^ 3) < 2 * (49 * n) := by
        have hL : 2 * (15 * t * P.p ^ 3) = (7 - 1) * (7 - 2) * t * P.p ^ 3 := by ring
        have hR : 2 * (49 * n) = 2 * 7 ^ 2 * n := by ring
        rwa [hL, hR]
      exact Nat.lt_of_mul_lt_mul_left h2
    obtain ⟨hb_le_B, htr_pos, hprod_le_t⟩ := m'_cofactor_prod_le_t_ufep7 h7_pr hm'_pos hqb_dvd
    set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization 7
    set t_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * m'.factorization r)) / 7 ^ b_fn r
    have hlocal_cube : ∀ r ∈ m'.primeFactors, 7 ^ b_fn r ≤ (t_fn r) ^ 3 := by
      intro r hr
      obtain ⟨hr_m, hr7, _, _, hfac_eq, _, htri⟩ :=
        pell7_local_trichotomy_ufep7 P hm_eq hm'_pos hm'_odd hcop_7m' hr
      rcases htri with hb0 | ⟨_, hnl⟩ |
          ⟨ha1, hb1, hbr_poly, htr_poly, hmul_eq, h7t, h13, ht_odd, h9t⟩
      · change b_fn r = 0 at hb0
        rw [hb0, pow_zero]; exact one_le_pow₀ (htr_pos r hr)
      · change 7 ^ (2 * b_fn r) < t_fn r at hnl
        calc
          7 ^ b_fn r ≤ 7 ^ (2 * b_fn r * 3) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = (7 ^ (2 * b_fn r)) ^ 3 := by rw [pow_mul]
          _ ≤ (t_fn r) ^ 3 := Nat.pow_le_pow_left hnl.le 3
      · change 1 ≤ b_fn r at hb1
        change b_fn r = (r ^ 2 + r + 1).factorization 7 at hbr_poly
        change t_fn r = (r ^ 2 + r + 1) / 7 ^ b_fn r at htr_poly
        change r ^ 2 + r + 1 = t_fn r * 7 ^ b_fn r at hmul_eq
        change ¬ 7 ∣ t_fn r at h7t
        change 13 ≤ t_fn r at h13
        change Odd (t_fn r) at ht_odd
        change ¬ 9 ∣ t_fn r at h9t
        by_contra hlt
        have hcube : (t_fn r) ^ 3 ≤ 7 ^ b_fn r := by omega
        by_cases hb7 : 7 ≤ b_fn r
        · apply hex
          refine ⟨r, hr_m, hr7, hfac_eq.trans ha1, ?_⟩
          change 7 ≤ (r ^ 2 + r + 1).factorization 7 ∧
            13 ≤ (r ^ 2 + r + 1) / 7 ^ (r ^ 2 + r + 1).factorization 7 ∧
            ((r ^ 2 + r + 1) / 7 ^ (r ^ 2 + r + 1).factorization 7) ^ 3 ≤
              7 ^ (r ^ 2 + r + 1).factorization 7
          rw [← hbr_poly, ← htr_poly]
          exact ⟨hb7, h13, hcube⟩
        · exact pell7_no_small_b_cube_le_ufep7 hb1 (by omega) h13 ht_odd h7t h9t hmul_eq hcube
    have h7b_le_t3 : 7 ^ b ≤ t ^ 3 := by
      calc
        7 ^ b ≤ 7 ^ (∑ r ∈ m'.primeFactors, b_fn r) := Nat.pow_le_pow_right (by decide) hb_le_B
        _ = ∏ r ∈ m'.primeFactors, 7 ^ b_fn r := (prod_pow_eq_pow_sum_ufep7 ..).symm
        _ ≤ ∏ r ∈ m'.primeFactors, (t_fn r) ^ 3 := Finset.prod_le_prod hlocal_cube
        _ = (∏ r ∈ m'.primeFactors, t_fn r) ^ 3 := Finset.prod_pow m'.primeFactors 3 t_fn
        _ ≤ t ^ 3 := Nat.pow_le_pow_left hprod_le_t 3
    have hA : (15 * t * P.p ^ 3) ^ 3 < (49 * n) ^ 3 := Nat.pow_lt_pow_left h15_lt (by decide)
    have hmul : 7 ^ b * (16875 * P.p ^ 10) < 7 ^ b * (823543 * n ^ 3) := by
      calc
        7 ^ b * (16875 * P.p ^ 10)
            ≤ t ^ 3 * (16875 * P.p ^ 10) := Nat.mul_le_mul_right _ h7b_le_t3
        _ = (15 * t * P.p ^ 3) ^ 3 * (5 * P.p) := by ring
        _ < (49 * n) ^ 3 * (7 * 7 ^ b) := Nat.mul_lt_mul_of_lt_of_lt hA h5p_lt
        _ = 7 ^ b * (823543 * n ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

end Strategy.Proofs
