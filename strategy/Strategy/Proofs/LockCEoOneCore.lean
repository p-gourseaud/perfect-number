module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.NagellLjunggren
public import Strategy.Proofs.LockCOmegaTwoDeep

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Foundation for Lock C (`e₀ = 1`) — `Φ₃`, `T17-B`, Complete Goormaghtigh, and Case A (`T17-D`)

Collects the atomic building blocks reused by the complete closures of `e₀ = 1`
(`LockCEoOneAllKComplete`, `LockCEoOneGOneVoletADeep`, `LockCEoOneOmegaThree*`,
`CyclotomicReciprocityAndPurePower`) and by the `AssemblyStatus` synthesis:

1. `not_dvd_phi3_of_prime_mod_three_eq_two` and `alpha_one_e0_one_v_index_eq_two` (`v_{q₀}(d) = 2`);
2. `alpha_one_omega_le_bigOmega_index_add_two` (unconditional `T17-B`: `ω(n) + Ω(g) ≤ Ω(d) + 2`);
3. `modular_bound_of_dvd_phi3_add_cofactor_a1`, `modular_bound_of_dvd_phi3_and_phi3_eq_mul`, and
   `goormaghtigh_complete_abc_bound`;
4. `lock_c_any_k_e0_one_extra_v_prime_of_joint_radical` (complete Case A `T17-D`, all `k ≥ 1`, all `g ≥ 1`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

/-! ### Block 0: Shared utilities (`_e1`) -/

private theorem m_pos_e1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_e1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_e1 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_mem_m_of_mem_index_e1 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_e1 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp hq_m⟩

private theorem bound_n_of_rad_bound_e1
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

private theorem dvd_sigma_lt_two_mul_pow_e1 {a qj ej : ℕ} (hqj : qj.Prime)
    (hdvd : a ∣ σ 1 (qj ^ (2 * ej))) : a < 2 * qj ^ (2 * ej) := by
  have hσ_lt : σ 1 (qj ^ (2 * ej)) < 2 * qj ^ (2 * ej) := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hqj (2 * ej)
    have hqj2 := hqj.two_le
    have hmul : (qj - 1) * σ 1 (qj ^ (2 * ej)) < (qj - 1) * (2 * qj ^ (2 * ej)) := by
      have hL : (qj - 1) * σ 1 (qj ^ (2 * ej)) = qj ^ (2 * ej + 1) - 1 := by omega
      rw [hL, pow_succ]
      have hqle : qj ≤ 2 * (qj - 1) := by omega
      calc
        qj ^ (2 * ej) * qj - 1 < qj ^ (2 * ej) * qj :=
            Nat.sub_lt (Nat.mul_pos (pow_pos hqj.pos _) hqj.pos) Nat.zero_lt_one
        _ ≤ qj ^ (2 * ej) * (2 * (qj - 1)) := Nat.mul_le_mul_left _ hqle
        _ = (qj - 1) * (2 * qj ^ (2 * ej)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e1 hqj (2 * ej)) hdvd) hσ_lt

private theorem sigma_prod_prime_pows_e1 (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    σ 1 (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, σ 1 (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact ArithmeticFunction.isMultiplicative_sigma.1
  | @insert a s ha ih =>
    have hap : a.Prime := hs a (Finset.mem_insert_self a s)
    have hsp : ∀ p ∈ s, p.Prime := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ e a) (∏ p ∈ s, p ^ e p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      exact ((Nat.coprime_primes hap (hsp p hp)).mpr (fun heq ↦ ha (heq ▸ hp))).pow _ _
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      Finset.prod_insert ha, ih hsp]

private theorem factorization_prod_apply_e1 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Nat.factorization_mul hfa (Finset.prod_ne_zero_iff.mpr hfs),
      add_apply, Finset.sum_insert ha, ih hfs]

private theorem radical_le_of_prime_dvd_e1 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc
      ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
        Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
        have hne : M.factorization p ≠ 0 :=
          Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
        exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem bigOmega_mul_e1 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prod_e1 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    bigOmega (∏ i ∈ s, f i) = ∑ i ∈ s, bigOmega (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold bigOmega; rw [Nat.primeFactorsList_one]; rfl
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, bigOmega_mul_e1 hfa (Finset.prod_ne_zero_iff.mpr hfs),
      Finset.sum_insert ha, ih hfs]

private theorem bigOmega_prime_pow_e1 {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => simp only [pow_zero]; unfold bigOmega; rw [Nat.primeFactorsList_one]; rfl
  | succ k ih =>
    rw [pow_succ, bigOmega_mul_e1 (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih]
    unfold bigOmega; rw [Nat.primeFactorsList_prime hp]; rfl

private theorem bigOmega_eq_sum_factorization_e1 {a : ℕ} (ha : a ≠ 0) :
    bigOmega a = ∑ p ∈ a.primeFactors, a.factorization p := by
  have hprod : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a := by
    rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self ha
  conv_lhs => rw [← hprod]
  rw [bigOmega_prod_e1 _ _ (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Finset.sum_congr rfl fun p hp ↦ bigOmega_prime_pow_e1 (Nat.prime_of_mem_primeFactors hp) _

private theorem one_le_bigOmega_of_two_le_e1 {a : ℕ} (ha : 2 ≤ a) : 1 ≤ bigOmega a := by
  unfold bigOmega
  have hne : a.primeFactorsList ≠ [] := by
    intro h0
    have h1 := Nat.prod_primeFactorsList (by omega : a ≠ 0)
    rw [h0, List.prod_nil] at h1; omega
  exact List.length_pos_of_ne_nil hne

/-! ### Block 1: Pure `ℕ` foundation, `T17-B`, modular bounds, and complete Goormaghtigh -/

/-- 1. Pure `ℕ` vacuity: `q₀` prime, `q₀ % 3 = 2` ⇒ `∀ r, ¬ (q₀ ∣ r^2 + r + 1)`. -/
theorem not_dvd_phi3_of_prime_mod_three_eq_two {q₀ : ℕ} (hq₀ : q₀.Prime) (hmod : q₀ % 3 = 2)
    (r : ℕ) : ¬ (q₀ ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q₀.Prime := ⟨hq₀⟩
  have hr3 : (r : ZMod q₀) ^ 3 = 1 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have hmul : ((r : ZMod q₀) - 1) * ((r : ZMod q₀) ^ 2 + (r : ZMod q₀) + 1) = 0 := by
      rw [h0, mul_zero]
    exact sub_eq_zero.mp (by linear_combination hmul)
  have hr_ne0 : (r : ZMod q₀) ≠ 0 := by
    intro hr0; rw [hr0, zero_pow (by decide : 3 ≠ 0)] at hr3; exact zero_ne_one hr3
  have hflt : (r : ZMod q₀) ^ (q₀ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
  have hq_div : q₀ - 1 = 3 * ((q₀ - 1) / 3) + 1 := by omega
  have hr_eq1 : (r : ZMod q₀) = 1 := by
    rw [hq_div, pow_add, pow_mul, hr3, one_pow, one_mul, pow_one] at hflt; exact hflt
  have h3_zero : (3 : ZMod q₀) = 0 := by
    have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0; rw [hr_eq1] at h0; linear_combination h0
  have hq_dvd3 : q₀ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q₀).mp (by simpa using h3_zero)
  have hq_eq3 : q₀ = 3 := (Nat.prime_three.eq_one_or_self_of_dvd q₀ hq_dvd3).resolve_left hq₀.ne_one
  omega

/-- 2. Exact `e₀ = 1` structure (all `g ≥ 1`): `q₀ ∤ P.s`, `q₀ ∤ P.v`, `v_{q₀}(P.index) = 2`,
`2 * g * P.s * P.v^2 = q₀^2 + q₀ + 1 + g < 2 * q₀^2`. -/
theorem alpha_one_e0_one_v_index_eq_two
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) :
    ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ P.index.factorization q₀ = 2 ∧
      2 * eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 =
        q₀ ^ 2 + q₀ + 1 + eulerGeneratorCofactor P q₀ ∧
      eulerGeneratorCofactor P q₀ * P.s * P.v ^ 2 < q₀ ^ 2 := by
  set g := eulerGeneratorCofactor P q₀
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
    exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq₀_m) hm_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have h3g_lt : 3 * g < q₀ ^ 2 := by
    have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
    have : g * (P.p + 1) = g * P.p + g := by ring
    rw [hp1, hpg] at this; linarith
  have hlt_2q2 : q₀ ^ 2 + q₀ + 1 + g < 2 * q₀ ^ 2 := by nlinarith
  have hgsv2_lt : g * P.s * P.v ^ 2 < q₀ ^ 2 := by
    have : 2 * (g * P.s * P.v ^ 2) < 2 * q₀ ^ 2 := by linarith
    omega
  have hq_ns : ¬ (q₀ ∣ P.s) := by
    intro hds
    have h2q := hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hds)
    have hge_g : 2 * q₀ ≤ g + 1 := Nat.le_of_dvd (by omega) h2q
    have hp_ge : 2 * q₀ ≤ P.p + 1 := by
      rw [hp1]
      have h1 : q₀ ≤ P.s := Nat.le_of_dvd P.hs_pos hds
      have h2 : 1 ≤ P.v ^ 2 := pow_pos P.hv_pos 2
      nlinarith
    have hgp_ge : (2 * q₀ - 1) * (2 * q₀ - 1) ≤ g * P.p :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : q₀ ^ 2 + q₀ + 1 < (2 * q₀ - 1) * (2 * q₀ - 1) := by
      zify [show 1 ≤ 2 * q₀ by omega]; nlinarith
    omega
  have hq_nv : ¬ (q₀ ∣ P.v) := by
    intro hdv
    have hq2_v2 : q₀ ^ 2 ≤ P.v ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hdv) 2
    have hp1_ge : 2 * q₀ ^ 2 ≤ P.p + 1 := by
      rw [hp1]; have := P.hs_pos; nlinarith
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by nlinarith
    nlinarith
  have hvs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_ns
  have hvv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hq_nv
  have hvm : P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ = 1 := by
    have h := he0; dsimp only [OddPerfectParams.m] at h
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at h; exact h
  have hvd : P.index.factorization q₀ = 2 := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  exact ⟨hq_ns, hq_nv, hvd, h2gsv2, hgsv2_lt⟩

/-- 3. **Breakthrough `T17-B` (`100% ℕ` — ZERO `abc`, ZERO `JRB`, ZERO `Poly = 0`)**:
For every odd perfect number with `P.α = 1`, `omega n + bigOmega g ≤ bigOmega P.index + 2`,
`bigOmega P.index ≤ 2 * ∑_{q ∈ d.pf} e_q`, and by Nielsen `n < 2 ^ (4 ^ (bigOmega P.index + 2))`! -/
theorem alpha_one_omega_le_bigOmega_index_add_two
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
      bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
      n < 2 ^ (4 ^ (bigOmega P.index + 2)) := by
  set g := eulerGeneratorCofactor P q₀
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
    have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
    conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
  have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [hm2_prod]
    exact sigma_prod_prime_pows_e1 P.m.primeFactors (fun r ↦ 2 * P.m.factorization r)
      (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  have hd_prod : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hmul : P.p * P.index =
        P.p * (g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) := by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ hq₀_m, hσ_eq_gp]; ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hne_prod : (∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦
      (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne'
  have hΩ_eq : bigOmega P.index =
      bigOmega g + ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
    rw [hd_prod, bigOmega_mul_e1 hg_pos.ne' hne_prod,
      bigOmega_prod_e1 _ _ (fun r hr ↦
        (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne')]
  have hsum_ge : (P.m.primeFactors.erase q₀).card ≤
      ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
    calc
      (P.m.primeFactors.erase q₀).card = ∑ _r ∈ P.m.primeFactors.erase q₀, 1 := by simp
      _ ≤ ∑ r ∈ P.m.primeFactors.erase q₀, bigOmega (σ 1 (r ^ (2 * P.m.factorization r))) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_m := Finset.mem_of_mem_erase hr
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
        have her : 1 ≤ P.m.factorization r :=
          (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
        refine one_le_bigOmega_of_two_le_e1 ?_
        have h1 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
          rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
          have hs : 0 < ∑ j ∈ Finset.range (2 * P.m.factorization r), r ^ j :=
            Finset.sum_pos (fun j _ ↦ pow_pos hr_p.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
          omega
        have h2 : 2 ≤ r ^ (2 * P.m.factorization r) :=
          le_trans hr_p.two_le (Nat.le_self_pow (by omega) r)
        omega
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
  have hcard_erase : (P.m.primeFactors.erase q₀).card + 1 = P.m.primeFactors.card :=
    Finset.card_erase_add_one hq₀_m
  have hbound1 : omega n + bigOmega g ≤ bigOmega P.index + 2 := by omega
  have hbound2 : bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q := by
    rw [bigOmega_eq_sum_factorization_e1 (index_pos_e1 P).ne', Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hd_f : P.index.factorization q = P.s.factorization q + 2 * P.u.factorization q := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hm_f : P.m.factorization q = P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have hn_lt : n < 2 ^ (4 ^ (bigOmega P.index + 2)) := by
    have hNiel := nielsen_upper_bound n hodd hperf
    have hω_le : omega n ≤ bigOmega P.index + 2 := by omega
    exact lt_of_lt_of_le hNiel
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hω_le))
  exact ⟨hbound1, hbound2, hn_lt⟩

/-- 4a. New `a = 1` modular bound: `r ∣ q₀^2 + q₀ + 1 + g ∧ r^2 + r + 1 = t * q₀`
⇒ `r ∣ (g + 1) * t^2 + t + 1` and `q₀ ^ 2 < 4 * (g + 3) * r ^ 3`. -/
theorem modular_bound_of_dvd_phi3_add_cofactor_a1
    {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀) :
    r ∣ (g + 1) * t ^ 2 + t + 1 ∧ q₀ ^ 2 < 4 * (g + 3) * r ^ 3 := by
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) =
      (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (((g : ℤ) + 1) * t ^ 2 + t + 1) := by ring
  have hr_dvd_tq : (r : ℤ) ∣ (t * q₀ : ℤ) - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly_z : (r : ℤ) ∣ ((g : ℤ) + 1) * t ^ 2 + t + 1 := by
    have h1 : (r : ℤ) ∣ (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) -
        ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) :=
      dvd_sub (dvd_mul_of_dvd_right hr_dvd_q _) (dvd_mul_of_dvd_left hr_dvd_tq _)
    have h2 : (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) -
        ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) = ((g : ℤ) + 1) * t ^ 2 + t + 1 := by linarith
    rwa [h2] at h1
  have hr_dvd_poly : r ∣ (g + 1) * t ^ 2 + t + 1 := by exact_mod_cast hr_dvd_poly_z
  have hr_le : r ≤ (g + 3) * t ^ 2 := by
    have h1 : r ≤ (g + 1) * t ^ 2 + t + 1 := Nat.le_of_dvd (by positivity) hr_dvd_poly
    have h2 : t + 1 ≤ 2 * t ^ 2 := by nlinarith
    nlinarith
  have htq_lt : t * q₀ < 2 * r ^ 2 := by nlinarith
  have hmul : r * q₀ ^ 2 < r * (4 * (g + 3) * r ^ 3) := by
    calc
      r * q₀ ^ 2 ≤ ((g + 3) * t ^ 2) * q₀ ^ 2 := Nat.mul_le_mul_right _ hr_le
      _ = (g + 3) * (t * q₀) ^ 2 := by ring
      _ < (g + 3) * (2 * r ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq_lt (by decide)) (by omega)
      _ = r * (4 * (g + 3) * r ^ 3) := by ring
  exact ⟨hr_dvd_poly, Nat.lt_of_mul_lt_mul_left hmul⟩


/-- 5. Modular bound `q_j ∣ Φ₃(q₀) ∧ q_j² + q_j + 1 = t * q₀`:
either `(q_j = 3 ∧ q₀ = 13 ∧ t = 1)` or `(2 ≤ t ∧ q₀ ^ 2 < 8 * q_j ^ 3)`. -/
theorem modular_bound_of_dvd_phi3_and_phi3_eq_mul
    {q₀ qj t : ℕ} (hqj : qj.Prime) (hqj_odd : Odd qj)
    (hqj_phi3 : qj ∣ q₀ ^ 2 + q₀ + 1) (hphi3 : qj ^ 2 + qj + 1 = t * q₀) :
    (qj = 3 ∧ q₀ = 13 ∧ t = 1) ∨ (2 ≤ t ∧ q₀ ^ 2 < 8 * qj ^ 3) := by
  have hqj_ge3 : 3 ≤ qj := by have := hqj.two_le; have := Nat.odd_iff.mp hqj_odd; omega
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : (t : ℤ) ^ 2 * ((q₀ : ℤ) ^ 2 + q₀ + 1) - ((t * q₀ : ℤ) - 1) * ((t * q₀ : ℤ) + t + 1) =
      (t : ℤ) ^ 2 + t + 1 := by ring
  have hqj_dvd_tq : (qj : ℤ) ∣ (t * q₀ : ℤ) - 1 := ⟨(qj : ℤ) + 1, by
    have h : ((qj ^ 2 + qj + 1 : ℕ) : ℤ) = ((t * q₀ : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hqj_dvd_q : (qj : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 := by exact_mod_cast hqj_phi3
  have hqj_dvd_t3_z : (qj : ℤ) ∣ (t : ℤ) ^ 2 + t + 1 := by
    rw [← hid]
    exact dvd_sub (dvd_mul_of_dvd_right hqj_dvd_q _) (dvd_mul_of_dvd_left hqj_dvd_tq _)
  have hqj_dvd_t3 : qj ∣ t ^ 2 + t + 1 := by exact_mod_cast hqj_dvd_t3_z
  rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
  · left
    have hqj_dvd3 : qj ∣ 3 := by simpa using hqj_dvd_t3
    have hqj3 : qj = 3 := (Nat.prime_three.eq_one_or_self_of_dvd qj hqj_dvd3).resolve_left hqj.ne_one
    subst hqj3
    exact ⟨rfl, by omega, rfl⟩
  · right
    have hqj_lt : qj < 2 * t ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hqj_dvd_t3) (by nlinarith)
    have htq_lt : t * q₀ < 2 * qj ^ 2 := by nlinarith
    have hmul : qj * q₀ ^ 2 < qj * (8 * qj ^ 3) := by
      calc
        qj * q₀ ^ 2 < (2 * t ^ 2) * q₀ ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hqj_lt (by
            rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
            · simp only [mul_zero] at hphi3; nlinarith
            · exact pow_pos hpos 2)
        _ = 2 * (t * q₀) ^ 2 := by ring
        _ < 2 * (2 * qj ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq_lt (by decide)) (by decide)
        _ = qj * (8 * qj ^ 3) := by ring
    exact ⟨ht2, Nat.lt_of_mul_lt_mul_left hmul⟩

private theorem goormaghtigh_ge5_e1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr_lt : r₁ < r₂)
    (hn₁_odd : Odd n₁) (hn₂_ge5 : 5 ≤ n₂) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16 := by
  set M : ℝ := max (K (1 / 24)) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hKM : K (1 / 24) ≤ M := le_max_left _ _
  have hpow_lt_sigma : ∀ {r k : ℕ}, r.Prime → 1 ≤ k → r ^ k < σ 1 (r ^ k) := by
    intro r k hr hk
    rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
    omega
  have hgeom₁ : 1 + (r₁ - 1) * q₁ = r₁ ^ n₁ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₁ (n₁ - 1)
    rwa [hσ₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at h
  have hgeom₂ : 1 + (r₂ - 1) * q₁ = r₂ ^ n₂ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₂ (n₂ - 1)
    rwa [hσ₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)] at h
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (pow_pos hr₁.pos _) (hσ₁ ▸ (hpow_lt_sigma hr₁ (by omega)).le)
  have hn₁_ge7 : 7 ≤ n₁ := by rcases hn₁_odd with ⟨b, hb⟩; omega
  set A : ℕ := r₂ ^ n₂ * (r₁ - 1)
  set B : ℕ := r₂ - r₁
  set C : ℕ := r₁ ^ n₁ * (r₂ - 1)
  have hABC_eq : A + B = C := by
    dsimp only [A, B, C]; rw [← hgeom₁, ← hgeom₂]
    zify [show 1 ≤ r₁ by omega, show r₁ ≤ r₂ by omega, show 1 ≤ r₂ by omega]; ring
  have hA_pos : 0 < A := Nat.mul_pos (pow_pos hr₂.pos n₂) (by omega)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  set G : ℕ := Nat.gcd A B
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
  have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
  have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
  have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
  have hcop_r2_B : Nat.Coprime r₂ B := by
    refine hr₂.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have hr2_dvd_r1 : r₂ ∣ r₁ := by
      have : r₁ + B = r₂ := by dsimp only [B]; omega
      exact (Nat.dvd_add_left hd).mp (this.symm ▸ dvd_rfl)
    have := Nat.le_of_dvd hr₁.pos hr2_dvd_r1; omega
  have hG_dvd_r1m : G ∣ r₁ - 1 := by
    have hcop_G_r2 : Nat.Coprime G r₂ := (hcop_r2_B.coprime_dvd_right hG_dvd_B).symm
    exact (hcop_G_r2.pow_right n₂).dvd_of_dvd_mul_left hG_dvd_A
  have hG_dvd_r2m : G ∣ r₂ - 1 := by
    have : (r₁ - 1) + B = r₂ - 1 := by dsimp only [B]; omega
    rw [← this]; exact dvd_add hG_dvd_r1m hG_dvd_B
  set a := A / G; set b := B / G; set c := C / G
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
  have hab_eq : a + b = c := Nat.mul_left_cancel hG_pos (by
    rw [mul_add, Nat.mul_div_cancel' hG_dvd_A, Nat.mul_div_cancel' hG_dvd_B,
      Nat.mul_div_cancel' hG_dvd_C, hABC_eq])
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
  have ha_eq : a = r₂ ^ n₂ * ((r₁ - 1) / G) := Nat.mul_div_assoc (r₂ ^ n₂) hG_dvd_r1m
  have hc_eq : c = r₁ ^ n₁ * ((r₂ - 1) / G) := Nat.mul_div_assoc (r₁ ^ n₁) hG_dvd_r2m
  set R_bnd : ℕ := r₁ * r₂ * ((r₁ - 1) / G) * (B / G) * ((r₂ - 1) / G)
  have hRbnd_pos : 0 < R_bnd :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos)
      (Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_r1m) hG_pos)) hb_pos)
      (Nat.div_pos (Nat.le_of_dvd (by omega) hG_dvd_r2m) hG_pos)
  have hrad_le : radical (a * b * c) ≤ R_bnd := by
    refine radical_le_of_prime_dvd_e1 hRbnd_pos fun p hp hpd ↦ ?_
    rw [ha_eq, hc_eq] at hpd
    dsimp only [R_bnd]
    rcases hp.dvd_mul.mp hpd with hpab | hpc
    · rcases hp.dvd_mul.mp hpab with hpa | hpb
      · rcases hp.dvd_mul.mp hpa with hpr2 | hpr1m
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr2) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpr1m _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb _) _
    · rcases hp.dvd_mul.mp hpc with hpr1 | hpr2m
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpr1) _) _) _) _
      · exact dvd_mul_of_dvd_right hpr2m _
  have hG3R_lt : G ^ 3 * R_bnd < r₁ ^ 2 * r₂ ^ 3 := by
    have h1 : G ^ 3 * R_bnd = r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) := by
      dsimp only [R_bnd]
      calc
        G ^ 3 * (r₁ * r₂ * ((r₁ - 1) / G) * (B / G) * ((r₂ - 1) / G))
            = r₁ * r₂ * (G * ((r₁ - 1) / G)) * (G * (B / G)) * (G * ((r₂ - 1) / G)) := by ring
        _ = r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) := by
            rw [Nat.mul_div_cancel' hG_dvd_r1m, Nat.mul_div_cancel' hG_dvd_B,
              Nat.mul_div_cancel' hG_dvd_r2m]
    rw [h1]
    have hlt1 : (r₁ - 1) * B < r₁ * r₂ := Nat.mul_lt_mul'' (by omega) (by dsimp only [B]; omega)
    have hlt2 : (r₁ - 1) * B * (r₂ - 1) < r₁ * r₂ * r₂ :=
      Nat.mul_lt_mul'' hlt1 (by omega)
    calc
      r₁ * r₂ * (r₁ - 1) * B * (r₂ - 1) = (r₁ * r₂) * ((r₁ - 1) * B * (r₂ - 1)) := by ring
      _ < (r₁ * r₂) * (r₁ * r₂ * r₂) := Nat.mul_lt_mul_of_pos_left hlt2 (Nat.mul_pos hr₁.pos hr₂.pos)
      _ = r₁ ^ 2 * r₂ ^ 3 := by ring
  have h4Gc : r₁ * r₂ * q₁ < 4 * G * c := by
    have hGc : G * c = r₁ ^ n₁ * (r₂ - 1) := Nat.mul_div_cancel' hG_dvd_C
    rw [mul_assoc 4 G c, hGc, ← hgeom₁]
    have h1 : r₁ ≤ 2 * (r₁ - 1) := by omega
    have h2 : r₂ ≤ 2 * (r₂ - 1) := by omega
    have h3 : r₁ * r₂ * q₁ ≤ 4 * ((r₁ - 1) * q₁ * (r₂ - 1)) := by
      calc
        r₁ * r₂ * q₁ ≤ (2 * (r₁ - 1)) * (2 * (r₂ - 1)) * q₁ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
        _ = 4 * ((r₁ - 1) * q₁ * (r₂ - 1)) := by ring
    have h4 : (r₁ - 1) * q₁ * (r₂ - 1) < (1 + (r₁ - 1) * q₁) * (r₂ - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have habc := (hABC (1 / 24) (by norm_num)).2 a b c ha_pos hb_pos hab_eq hcop
  have hc24 : (c : ℝ) ^ 24 < M ^ 24 * (R_bnd : ℝ) ^ 25 := by
    have h1 : (c : ℝ) < M * (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
      have hr2 : (radical (a * b * c) : ℝ) ^ (1 + 1 / 24 : ℝ) ≤ (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
        rw [show (1 : ℝ) + 1 / 24 = 25 / 24 by norm_num]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
      exact lt_of_lt_of_le habc (mul_le_mul hKM hr2 (by positivity) (by positivity))
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((R_bnd : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (25 / 24 : ℝ) * (24 : ℕ) = (25 : ℕ) by norm_num, Real.rpow_natCast] at h2
    exact h2
  have hq24 : (q₁ : ℝ) ^ 24 < (4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51 := by
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := Nat.one_le_cast.mpr hG_pos
    have hG_pow : (G : ℝ) ^ 24 ≤ (G : ℝ) ^ 75 := pow_le_pow_right₀ hG1 (by decide)
    have h1 : ((r₁ : ℝ) * (r₂ : ℝ) * (q₁ : ℝ)) ^ 24 < (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24 := by
      have hlt : (r₁ : ℝ) * (r₂ : ℝ) * (q₁ : ℝ) < 4 * (G : ℝ) * (c : ℝ) := by exact_mod_cast h4Gc
      have hp := pow_lt_pow_left₀ hlt (by positivity) (by decide : 24 ≠ 0)
      simpa only [mul_pow] using hp
    have h2 : (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24 <
        (4 : ℝ) ^ 24 * M ^ 24 * ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 := by
      calc
        (4 : ℝ) ^ 24 * (G : ℝ) ^ 24 * (c : ℝ) ^ 24
            ≤ (4 : ℝ) ^ 24 * (G : ℝ) ^ 75 * (c : ℝ) ^ 24 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG_pow (by positivity)) (by positivity)
        _ < (4 : ℝ) ^ 24 * (G : ℝ) ^ 75 * (M ^ 24 * (R_bnd : ℝ) ^ 25) :=
              mul_lt_mul_of_pos_left hc24 (by positivity)
        _ = (4 : ℝ) ^ 24 * M ^ 24 * ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 := by
              rw [mul_pow, ← pow_mul]; ring
    have h3 : ((G : ℝ) ^ 3 * (R_bnd : ℝ)) ^ 25 < ((r₁ : ℝ) ^ 2 * (r₂ : ℝ) ^ 3) ^ 25 := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by decide : 25 ≠ 0)
      exact_mod_cast hG3R_lt
    have h4 : ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * (q₁ : ℝ) ^ 24 <
        ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) := by
      have ht := lt_trans (lt_trans h1 h2) (mul_lt_mul_of_pos_left h3 (by positivity))
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at ht
      have hL : (r₁ : ℝ) ^ 24 * (r₂ : ℝ) ^ 24 * (q₁ : ℝ) ^ 24 = ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * (q₁ : ℝ) ^ 24 := by
        rw [mul_pow]
      have hR : (4 : ℝ) ^ 24 * M ^ 24 * ((r₁ : ℝ) ^ (2 * 25) * (r₂ : ℝ) ^ (3 * 25)) =
          ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 * ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) := by
        have hr1e : (r₁ : ℝ) ^ (2 * 25) = (r₁ : ℝ) ^ 24 * (r₁ : ℝ) ^ 26 := by rw [← pow_add]
        have hr2e : (r₂ : ℝ) ^ (3 * 25) = (r₂ : ℝ) ^ 24 * (r₂ : ℝ) ^ 51 := by rw [← pow_add]
        rw [hr1e, hr2e, mul_pow]; ring
      rw [hL, hR] at ht; exact ht
    have hr12_pos : (0 : ℝ) < ((r₁ : ℝ) * (r₂ : ℝ)) ^ 24 :=
      pow_pos (mul_pos (Nat.cast_pos.mpr hr₁.pos) (Nat.cast_pos.mpr hr₂.pos)) 24
    exact lt_of_mul_lt_mul_left h4 hr12_pos.le
  have hr1_6 : (r₁ : ℝ) ^ 6 < (q₁ : ℝ) := by
    have h1 : r₁ ^ 6 ≤ r₁ ^ (n₁ - 1) := Nat.pow_le_pow_right hr₁.pos (by omega)
    have h2 : r₁ ^ (n₁ - 1) < q₁ := hσ₁ ▸ hpow_lt_sigma hr₁ (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hr2_4 : (r₂ : ℝ) ^ 4 < (q₁ : ℝ) := by
    have h1 : r₂ ^ 4 ≤ r₂ ^ (n₂ - 1) := Nat.pow_le_pow_right hr₂.pos (by omega)
    have h2 : r₂ ^ (n₂ - 1) < q₁ := hσ₂ ▸ hpow_lt_sigma hr₂ (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hq83 : (q₁ : ℝ) ^ 83 < (128 * M ^ 4) ^ 83 := by
    have hp12 := pow_lt_pow_left₀ hq24 (by positivity) (by decide : 12 ≠ 0)
    have hr1_312 : (r₁ : ℝ) ^ 312 < (q₁ : ℝ) ^ 52 := by
      rw [show (312 : ℕ) = 6 * 52 by decide, pow_mul]
      exact pow_lt_pow_left₀ hr1_6 (by positivity) (by decide)
    have hr2_612 : (r₂ : ℝ) ^ 612 < (q₁ : ℝ) ^ 153 := by
      rw [show (612 : ℕ) = 4 * 153 by decide, pow_mul]
      exact pow_lt_pow_left₀ hr2_4 (by positivity) (by decide)
    have hprod_lt : (r₁ : ℝ) ^ 312 * (r₂ : ℝ) ^ 612 < (q₁ : ℝ) ^ 205 := by
      have h := mul_lt_mul'' hr1_312 hr2_612 (by positivity) (by positivity)
      rwa [← pow_add] at h
    have hq288 : (q₁ : ℝ) ^ 205 * (q₁ : ℝ) ^ 83 < (q₁ : ℝ) ^ 205 * ((4 : ℝ) ^ 288 * M ^ 288) := by
      rw [← pow_add]
      have hrew : ((4 : ℝ) ^ 24 * M ^ 24 * (r₁ : ℝ) ^ 26 * (r₂ : ℝ) ^ 51) ^ 12 =
          ((4 : ℝ) ^ 288 * M ^ 288) * ((r₁ : ℝ) ^ 312 * (r₂ : ℝ) ^ 612) := by
        simp only [mul_pow, ← pow_mul]
        rw [mul_assoc ((4 : ℝ) ^ 288 * M ^ 288)]
      rw [← pow_mul, hrew] at hp12
      have hstep := lt_trans hp12 (mul_lt_mul_of_pos_left hprod_lt (by positivity))
      rwa [mul_comm ((4 : ℝ) ^ 288 * M ^ 288) ((q₁ : ℝ) ^ 205)] at hstep
    have hq205_pos : (0 : ℝ) < (q₁ : ℝ) ^ 205 := pow_pos (Nat.cast_pos.mpr hq₁_pos) 205
    have hq83_raw : (q₁ : ℝ) ^ 83 < (4 : ℝ) ^ 288 * M ^ 288 :=
      lt_of_mul_lt_mul_left hq288 hq205_pos.le
    have h4le : (4 : ℝ) ^ 288 ≤ (128 : ℝ) ^ 83 := by
      have h1 : (4 : ℝ) ^ 288 = (2 : ℝ) ^ 576 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have h128 : (128 : ℝ) ^ 83 = (2 : ℝ) ^ 581 := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_mul]
      rw [h1, h128]; exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hMle : M ^ 288 ≤ (M ^ 4) ^ 83 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
    calc
      (q₁ : ℝ) ^ 83 < (4 : ℝ) ^ 288 * M ^ 288 := hq83_raw
      _ ≤ (128 : ℝ) ^ 83 * (M ^ 4) ^ 83 := mul_le_mul h4le hMle (by positivity) (by positivity)
      _ = (128 * M ^ 4) ^ 83 := by rw [← mul_pow]
  have hq_lt1 : (q₁ : ℝ) < 128 * M ^ 4 := lt_of_pow_lt_pow_left₀ 83 (by positivity) hq83
  have hc_le : (128 : ℝ) ≤ (24 : ℝ) ^ 17 := by
    have h1 : (128 : ℝ) ≤ (24 : ℝ) ^ 2 := by norm_num
    exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by decide))
  have hm_le : M ^ 4 ≤ M ^ 16 := pow_le_pow_right₀ hM1 (by decide)
  exact lt_of_lt_of_le hq_lt1 (mul_le_mul hc_le hm_le (by positivity) (by positivity))

/-- 6. **Complete Goormaghtigh (`3 ≤ n₂ < n₁` odd)** under `EffectiveABC` alone:
if `r₁, r₂` are primes `≥ 3`, `3 ≤ n₂ < n₁` are odd, and `σ(r₁^(n₁-1)) = σ(r₂^(n₂-1)) = q₁`,
then `(q₁ : ℝ) < 24 ^ 17 * max (K (1 / 24)) 1 ^ 16`. -/
theorem goormaghtigh_complete_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr₂_ge3 : 3 ≤ r₂)
    (hn₂_odd : Odd n₂) (hn₁_odd : Odd n₁) (hn₂_ge3 : 3 ≤ n₂) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16 := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  set M : ℝ := max (K (1 / 24)) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hKM : K (1 / 24) ≤ M := le_max_left _ _
  have hpow_lt_sigma : ∀ {r k : ℕ}, r.Prime → 1 ≤ k → r ^ k < σ 1 (r ^ k) := by
    intro r k hr hk
    rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
    omega
  have hr_lt : r₁ < r₂ := by
    by_contra hlt
    have hge : r₂ ≤ r₁ := Nat.le_of_not_lt hlt
    have hle_sum : ∑ i ∈ Finset.range n₂, r₂ ^ i ≤ ∑ i ∈ Finset.range n₂, r₁ ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hge i
    have hlt_sum : ∑ i ∈ Finset.range n₂, r₁ ^ i < ∑ i ∈ Finset.range n₁, r₁ ^ i :=
      Finset.sum_lt_sum_of_subset (Finset.range_mono hn_lt.le)
        (Finset.mem_range.mpr (by omega : n₂ < n₁))
        (Finset.mem_range.not.mpr (by omega : ¬ (n₂ < n₂)))
        (pow_pos hr₁.pos n₂) (fun _ _ _ ↦ Nat.zero_le _)
    have h1 : σ 1 (r₁ ^ (n₁ - 1)) = ∑ i ∈ Finset.range n₁, r₁ ^ i := by
      rw [sigma_one_prime_pow hr₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    have h2 : σ 1 (r₂ ^ (n₂ - 1)) = ∑ i ∈ Finset.range n₂, r₂ ^ i := by
      rw [sigma_one_prime_pow hr₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)]
    omega
  have hgeom₁ : 1 + (r₁ - 1) * q₁ = r₁ ^ n₁ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₁ (n₁ - 1)
    rwa [hσ₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at h
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (pow_pos hr₁.pos _) (hσ₁ ▸ (hpow_lt_sigma hr₁ (by omega)).le)
  rcases (by rcases hn₂_odd with ⟨a, ha⟩; omega : n₂ = 3 ∨ 5 ≤ n₂) with rfl | hn₂_ge5
  · have hq₁_eq2 : q₁ = r₂ ^ 2 + r₂ + 1 := by
      rw [← hσ₂, show (3 : ℕ) - 1 = 2 by decide, sigma_one_prime_pow hr₂]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rcases (by rcases hn₁_odd with ⟨b, hb⟩; omega : n₁ = 5 ∨ 7 ≤ n₁) with rfl | hn₁_ge7
    · exfalso
      have hq₁_eq4 : q₁ = r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1 := by
        rw [← hσ₁, show (5 : ℕ) - 1 = 4 by decide, sigma_one_prime_pow hr₁]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hsq : (2 * r₂ + 1) ^ 2 = 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) - 3 := by
        have h4 : (2 * r₂ + 1) ^ 2 + 3 = 4 * (r₂ ^ 2 + r₂ + 1) := by ring
        rw [← hq₁_eq2, hq₁_eq4] at h4; omega
      have hlo : (2 * r₁ ^ 2 + r₁) ^ 2 < (2 * r₂ + 1) ^ 2 := by
        have : (2 * r₁ ^ 2 + r₁) ^ 2 + 3 < 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) := by nlinarith
        omega
      have hhi : (2 * r₂ + 1) ^ 2 < (2 * r₁ ^ 2 + r₁ + 1) ^ 2 := by
        have : 4 * (r₁ ^ 4 + r₁ ^ 3 + r₁ ^ 2 + r₁ + 1) < (2 * r₁ ^ 2 + r₁ + 1) ^ 2 + 3 := by nlinarith
        omega
      have h1 : 2 * r₁ ^ 2 + r₁ < 2 * r₂ + 1 := by nlinarith
      have h2 : 2 * r₂ + 1 < 2 * r₁ ^ 2 + r₁ + 1 := by nlinarith
      omega
    · set A : ℕ := (r₁ - 1) * (2 * r₂ + 1) ^ 2
      set B : ℕ := 3 * r₁ + 1
      set C : ℕ := 4 * r₁ ^ n₁
      have hABC_eq : A + B = C := by
        have h4 : 4 * (r₁ - 1) * q₁ + 4 = 4 * r₁ ^ n₁ := by linarith
        have hsq : 4 * (r₁ - 1) * (r₂ ^ 2 + r₂ + 1) + 4 =
            (r₁ - 1) * (2 * r₂ + 1) ^ 2 + (3 * r₁ + 1) := by zify [show 1 ≤ r₁ by omega]; ring
        rw [← hq₁_eq2] at hsq
        dsimp only [A, B, C]; linarith
      have hA_pos : 0 < A := Nat.mul_pos (by omega) (by positivity)
      have hB_pos : 0 < B := by omega
      set G : ℕ := Nat.gcd A B
      have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
      have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
      have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
      have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
      have hcop_G_r1 : Nat.Coprime G r₁ := by
        refine hr₁.coprime_iff_not_dvd.mpr (fun hd ↦ ?_) |>.symm
        have hr1_dvd_B : r₁ ∣ 3 * r₁ + 1 := dvd_trans hd hG_dvd_B
        have hr1_dvd_1 : r₁ ∣ 1 := (Nat.dvd_add_right (dvd_mul_left r₁ 3)).mp hr1_dvd_B
        exact hr₁.not_dvd_one hr1_dvd_1
      have hG_dvd_4 : G ∣ 4 := (hcop_G_r1.pow_right n₁).dvd_of_dvd_mul_right hG_dvd_C
      have hG_le4 : G ≤ 4 := Nat.le_of_dvd (by decide) hG_dvd_4
      set a := A / G; set b := B / G; set c := C / G
      have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
      have hab_eq : a + b = c := Nat.mul_left_cancel hG_pos (by
        rw [mul_add, Nat.mul_div_cancel' hG_dvd_A, Nat.mul_div_cancel' hG_dvd_B,
          Nat.mul_div_cancel' hG_dvd_C, hABC_eq])
      have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
      have hc_ge : r₁ ^ n₁ ≤ c := by
        have h1 : G * r₁ ^ n₁ ≤ C := by dsimp only [C]; exact Nat.mul_le_mul_right _ hG_le4
        rw [← Nat.mul_div_cancel' hG_dvd_C] at h1
        exact Nat.le_of_mul_le_mul_left h1 hG_pos
      set R_bnd : ℕ := 2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) * (2 * r₂ + 1)
      have hRbnd_pos : 0 < R_bnd :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hr₁.pos) (by omega)) (by omega)) (by omega)
      have hrad_le : radical (a * b * c) ≤ R_bnd := by
        have habc_dvd : a * b * c ∣ A * B * C :=
          mul_dvd_mul (mul_dvd_mul ⟨G, (Nat.mul_div_cancel' hG_dvd_A).symm.trans (mul_comm _ _)⟩
            ⟨G, (Nat.mul_div_cancel' hG_dvd_B).symm.trans (mul_comm _ _)⟩)
            ⟨G, (Nat.mul_div_cancel' hG_dvd_C).symm.trans (mul_comm _ _)⟩
        refine radical_le_of_prime_dvd_e1 hRbnd_pos fun p hp hpd ↦ ?_
        have hpABC := dvd_trans hpd habc_dvd
        dsimp only [A, B, C, R_bnd] at hpABC ⊢
        rcases hp.dvd_mul.mp hpABC with hpAB | hpC
        · rcases hp.dvd_mul.mp hpAB with hpA | hpB
          · rcases hp.dvd_mul.mp hpA with hpr1 | hpr2
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpr1 _) _) _
            · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr2) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpB _) _
        · rcases hp.dvd_mul.mp hpC with hp4 | hpr1p
          · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp4)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left hp2 _) _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr1p) _) _) _) _
      have h2r2_sq : (2 * r₂ + 1) ^ 2 < 9 * r₁ ^ (n₁ - 1) := by
        have h1 : (2 * r₂ + 1) ^ 2 < 4 * q₁ := by
          have : (2 * r₂ + 1) ^ 2 + 3 = 4 * (r₂ ^ 2 + r₂ + 1) := by ring
          rw [← hq₁_eq2] at this; omega
        have h2 : q₁ < 2 * r₁ ^ (n₁ - 1) := by
          have : (r₁ - 1) * q₁ < r₁ ^ n₁ := by omega
          have hle : r₁ ≤ 2 * (r₁ - 1) := by omega
          have : r₁ ^ n₁ = r₁ ^ (n₁ - 1) * r₁ := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
          nlinarith
        omega
      have hRbnd_sq : R_bnd ^ 2 < 576 * r₁ ^ (n₁ + 5) := by
        have h1 : 2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) < 8 * r₁ ^ 3 := by
          have ha : r₁ - 1 < r₁ := by omega
          have hb : 3 * r₁ + 1 < 4 * r₁ := by omega
          have hc : (r₁ - 1) * (3 * r₁ + 1) < r₁ * (4 * r₁) := Nat.mul_lt_mul'' ha hb
          calc
            2 * r₁ * (r₁ - 1) * (3 * r₁ + 1) = (2 * r₁) * ((r₁ - 1) * (3 * r₁ + 1)) := by ring
            _ < (2 * r₁) * (r₁ * (4 * r₁)) := Nat.mul_lt_mul_of_pos_left hc (by omega)
            _ = 8 * r₁ ^ 3 := by ring
        have hsq1 : (2 * r₁ * (r₁ - 1) * (3 * r₁ + 1)) ^ 2 < (8 * r₁ ^ 3) ^ 2 :=
          Nat.pow_lt_pow_left h1 (by decide)
        calc
          R_bnd ^ 2 = (2 * r₁ * (r₁ - 1) * (3 * r₁ + 1)) ^ 2 * (2 * r₂ + 1) ^ 2 := by
            dsimp only [R_bnd]; ring
          _ < (8 * r₁ ^ 3) ^ 2 * (9 * r₁ ^ (n₁ - 1)) :=
              Nat.mul_lt_mul'' hsq1 h2r2_sq
          _ = 576 * (r₁ ^ 6 * r₁ ^ (n₁ - 1)) := by ring
          _ = 576 * r₁ ^ (n₁ + 5) := by rw [← pow_add, show 6 + (n₁ - 1) = n₁ + 5 by omega]
      have habc := (hABC (1 / 24) (by norm_num)).2 a b c ha_pos hb_pos hab_eq hcop
      have hc_lt : (r₁ : ℝ) ^ n₁ < M * (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
        have h1 : (r₁ : ℝ) ^ n₁ ≤ (c : ℝ) := by exact_mod_cast hc_ge
        have h2 : (radical (a * b * c) : ℝ) ^ (1 + 1 / 24 : ℝ) ≤ (R_bnd : ℝ) ^ (25 / 24 : ℝ) := by
          rw [show (1 : ℝ) + 1 / 24 = 25 / 24 by norm_num]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le habc (mul_le_mul hKM h2 (by positivity) (by positivity)))
      have hpow48 := pow_lt_pow_left₀ hc_lt (by positivity) (by decide : 48 ≠ 0)
      have h48_rhs : (M * (R_bnd : ℝ) ^ (25 / 24 : ℝ)) ^ 48 = M ^ 48 * ((R_bnd : ℝ) ^ 2) ^ 25 := by
        rw [mul_pow, ← Real.rpow_natCast ((R_bnd : ℝ) ^ _) 48, ← Real.rpow_mul (Nat.cast_nonneg _),
          show (25 / 24 : ℝ) * (48 : ℕ) = (50 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [← pow_mul, h48_rhs] at hpow48
      have hR_pow : ((R_bnd : ℝ) ^ 2) ^ 25 < ((24 : ℝ) ^ 2 * (r₁ : ℝ) ^ (n₁ + 5)) ^ 25 := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by decide : 25 ≠ 0)
        have hcast : ((R_bnd ^ 2 : ℕ) : ℝ) < ((576 * r₁ ^ (n₁ + 5) : ℕ) : ℝ) := by exact_mod_cast hRbnd_sq
        push_cast at hcast
        rwa [show (576 : ℝ) = (24 : ℝ) ^ 2 by norm_num] at hcast
      have h48_bound : (r₁ : ℝ) ^ (48 * n₁) < (24 : ℝ) ^ 50 * M ^ 48 * (r₁ : ℝ) ^ (25 * n₁ + 125) := by
        have h1 := lt_trans hpow48 (mul_lt_mul_of_pos_left hR_pow (by positivity))
        rw [mul_pow, ← pow_mul, ← pow_mul] at h1
        have he1 : n₁ * 48 = 48 * n₁ := Nat.mul_comm n₁ 48
        have he2 : 2 * 25 = 50 := rfl
        have he3 : (n₁ + 5) * 25 = 25 * n₁ + 125 := by ring
        rw [he1, he2, he3] at h1
        have hrew : M ^ 48 * ((24 : ℝ) ^ 50 * (r₁ : ℝ) ^ (25 * n₁ + 125)) =
            (24 : ℝ) ^ 50 * M ^ 48 * (r₁ : ℝ) ^ (25 * n₁ + 125) := by
          rw [← mul_assoc, mul_comm (M ^ 48) ((24 : ℝ) ^ 50)]
        rwa [hrew] at h1
      have hq1_lt_rn : q₁ < r₁ ^ n₁ := by
        have : (r₁ - 1) * q₁ < r₁ ^ n₁ := by omega
        have : 1 ≤ r₁ - 1 := by omega
        nlinarith
      have h3n_le : 3 * n₁ + (25 * n₁ + 125) ≤ 48 * n₁ := by omega
      have hq1_3 : (q₁ : ℝ) ^ 3 < ((24 : ℝ) ^ 17 * M ^ 16) ^ 3 := by
        have hr_pos : (0 : ℝ) < (r₁ : ℝ) ^ (25 * n₁ + 125) := pow_pos (Nat.cast_pos.mpr hr₁.pos) _
        have hle_r : (r₁ : ℝ) ^ (3 * n₁) * (r₁ : ℝ) ^ (25 * n₁ + 125) ≤ (r₁ : ℝ) ^ (48 * n₁) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hr₁.one_le) h3n_le
        have hlt_r3 : (r₁ : ℝ) ^ (3 * n₁) < (24 : ℝ) ^ 50 * M ^ 48 :=
          lt_of_mul_lt_mul_right (lt_of_le_of_lt hle_r h48_bound) hr_pos.le
        have hq3_r : (q₁ : ℝ) ^ 3 < (r₁ : ℝ) ^ (3 * n₁) := by
          rw [show 3 * n₁ = n₁ * 3 by ring, pow_mul]
          exact pow_lt_pow_left₀ (by exact_mod_cast hq1_lt_rn) (Nat.cast_nonneg _) (by decide)
        have h24le : (24 : ℝ) ^ 50 ≤ ((24 : ℝ) ^ 17) ^ 3 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMeq : M ^ 48 = (M ^ 16) ^ 3 := by rw [← pow_mul]
        calc
          (q₁ : ℝ) ^ 3 < (r₁ : ℝ) ^ (3 * n₁) := hq3_r
          _ < (24 : ℝ) ^ 50 * M ^ 48 := hlt_r3
          _ ≤ ((24 : ℝ) ^ 17) ^ 3 * (M ^ 16) ^ 3 := by
              rw [hMeq]; exact mul_le_mul_of_nonneg_right h24le (by positivity)
          _ = ((24 : ℝ) ^ 17 * M ^ 16) ^ 3 := by rw [← mul_pow]
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hq1_3
  · exact goormaghtigh_ge5_e1 K hABC hr₁ hr₂ hr₁_ge3 hr_lt hn₁_odd hn₂_ge5 hn_lt hσ₁ hσ₂


/-! ### Block 3: Breakthrough `T17-D` — COMPLETE Case A (`e₀ = 1`, all `k ≥ 1`, all `g ≥ 1`, `N = 96`) -/

private theorem v_fact_of_not_mem_index_casA {n : ℕ} (P : OddPerfectParams n) {r : ℕ}
    (hr_m : r ∈ P.m.primeFactors) (hr_nd : r ∉ P.index.primeFactors) :
    P.v.factorization r = P.m.factorization r ∧ r ^ (2 * P.m.factorization r) ∣ P.v ^ 2 := by
  have hr_p := Nat.prime_of_mem_primeFactors hr_m
  have hr_ns : P.s.factorization r = 0 := by
    by_contra hne0
    exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
      dvd_mul_of_dvd_left ((hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)) _,
      (index_pos_e1 P).ne'⟩)
  have hr_nu : P.u.factorization r = 0 := by
    by_contra hne0
    exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
      dvd_mul_of_dvd_right (dvd_pow ((hr_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega))
        (by decide)) _,
      (index_pos_e1 P).ne'⟩)
  have hm_f : P.m.factorization r = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
  have hveq : P.v.factorization r = P.m.factorization r := by omega
  have hpow : r ^ P.m.factorization r ∣ P.v :=
    (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hveq.ge
  refine ⟨hveq, ?_⟩
  rw [show 2 * P.m.factorization r = P.m.factorization r * 2 by ring, pow_mul]
  exact pow_dvd_pow_of_dvd hpow 2

private theorem rad_lt_2_52_M_22_of_pow_casA {q₀ R' D e2 : ℕ} {M : ℝ}
    (hM1 : 1 ≤ M) (he2 : e2 ≤ 52 * D) (h192 : 192 ≤ 22 * D)
    (hpow : ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * M ^ 192) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h2le : (2 : ℝ) ^ e2 ≤ ((2 : ℝ) ^ 52) ^ D := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) he2
  have hMle : M ^ 192 ≤ (M ^ 22) ^ D := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hM1 h192
  have hltD : ((q₀ : ℝ) * (R' : ℝ)) ^ D < ((2 : ℝ) ^ 52 * M ^ 22) ^ D := by
    calc
      ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * M ^ 192 := hpow
      _ ≤ ((2 : ℝ) ^ 52) ^ D * (M ^ 22) ^ D :=
          mul_le_mul h2le hMle (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ 52 * M ^ 22) ^ D := by rw [← mul_pow]
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hltD

private theorem cancel_rad_pow_casA {q₀ R' B D e2 : ℕ} {M : ℝ}
    (hq₀ : 0 < q₀) (hR' : 0 < R')
    (hlt : (q₀ : ℝ) ^ (B + D) * (R' : ℝ) ^ (384 + D) <
      (2 : ℝ) ^ e2 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ B) :
    ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * M ^ 192 := by
  have hpos : (0 : ℝ) < (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ B :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hR') 384) (pow_pos (Nat.cast_pos.mpr hq₀) B)
  have hL : ((q₀ : ℝ) * (R' : ℝ)) ^ D * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ B) =
      (q₀ : ℝ) ^ (B + D) * (R' : ℝ) ^ (384 + D) := by
    rw [mul_pow, pow_add, pow_add]; simp only [mul_assoc, mul_left_comm, mul_comm]
  have hR : ((2 : ℝ) ^ e2 * M ^ 192) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ B) =
      (2 : ℝ) ^ e2 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ B := by simp only [mul_assoc]
  exact lt_of_mul_lt_mul_right (by rwa [hL, hR]) hpos.le

private theorem rpow_le_prest_casA {k : ℕ} (q : Fin k → ℕ) (e : Fin k → ℕ) (i₀ : Fin k)
    (hq_p : ∀ i, (q i).Prime) (he_pos : ∀ i, 1 ≤ e i) (D : ℕ) (hD : D ≤ 186) :
    ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ (384 + D) ≤
      (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)) ^ 190 := by
  push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)

private theorem rpow_split1_prest_casA {k : ℕ} (q : Fin k → ℕ) (e : Fin k → ℕ) (i₀ j : Fin k)
    (hq_p : ∀ i, (q i).Prime) (he_pos : ∀ i, 1 ≤ e i)
    (hj : j ≠ i₀) (a D : ℕ) (hD : D ≤ 186) (ha : a + 384 + D ≤ 190 * (2 * e j + 1)) :
    (q j : ℝ) ^ a * ((∏ x ∈ Finset.univ.erase i₀, q x : ℕ) : ℝ) ^ (384 + D) ≤
      (∏ x ∈ Finset.univ.erase i₀, (q x : ℝ) ^ (2 * e x + 1)) ^ 190 := by
  have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (384 + D)) hjm,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 190) hjm,
    ← mul_assoc]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
  · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)

private theorem rpow_split2_prest_casA {k : ℕ} (q : Fin k → ℕ) (e : Fin k → ℕ) (i₀ j l : Fin k)
    (hq_p : ∀ i, (q i).Prime) (he_pos : ∀ i, 1 ≤ e i)
    (hj : j ≠ i₀) (hl : l ≠ i₀) (hjl : j ≠ l) (aj al D : ℕ) (hD : D ≤ 186)
    (haj : aj + 384 + D ≤ 190 * (2 * e j + 1))
    (hal : al + 384 + D ≤ 190 * (2 * e l + 1)) :
    (q j : ℝ) ^ aj * (q l : ℝ) ^ al *
        ((∏ x ∈ Finset.univ.erase i₀, q x : ℕ) : ℝ) ^ (384 + D) ≤
      (∏ x ∈ Finset.univ.erase i₀, (q x : ℝ) ^ (2 * e x + 1)) ^ 190 := by
  have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hlm : l ∈ (Finset.univ.erase i₀).erase j :=
    Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩⟩
  push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (384 + D)) hjm,
    ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j) (fun x ↦ (q x : ℝ) ^ (384 + D)) hlm,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 190) hjm,
    ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j)
      (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 190) hlm]
  have hj_le : (q j : ℝ) ^ aj * (q j : ℝ) ^ (384 + D) ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 190 := by
    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
  have hl_le : (q l : ℝ) ^ al * (q l : ℝ) ^ (384 + D) ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 190 := by
    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p l).one_le) (by omega)
  have hrest : ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (384 + D) ≤
      ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 190 := by
    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
  calc
    (q j : ℝ) ^ aj * (q l : ℝ) ^ al *
        ((q j : ℝ) ^ (384 + D) * ((q l : ℝ) ^ (384 + D) *
          ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (384 + D)))
        = ((q j : ℝ) ^ aj * (q j : ℝ) ^ (384 + D)) *
            (((q l : ℝ) ^ al * (q l : ℝ) ^ (384 + D)) *
              ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (384 + D)) := by
          simp only [mul_assoc, mul_left_comm]
    _ ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 190 *
          (((q l : ℝ) ^ (2 * e l + 1)) ^ 190 *
            ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 190) :=
        mul_le_mul hj_le (mul_le_mul hl_le hrest (by positivity) (by positivity))
          (by positivity) (by positivity)

private theorem casA_subcase_A1 {q₀ r er R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M) (her : 1 ≤ er)
    (hq0_sq : q₀ ^ 2 < 2 * r ^ (2 * er))
    (hR1 : (R' : ℝ) ^ (384 + 180) ≤ P_rest ^ 190)
    (hStarA : P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have hq0_570 : (q₀ : ℝ) ^ 570 < (2 : ℝ) ^ 285 * (r : ℝ) ^ (764 * er - 194) := by
    have h1 : (q₀ : ℝ) ^ 2 < 2 * (r : ℝ) ^ (2 * er) := by exact_mod_cast hq0_sq
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 285 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul] at h2
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)) (by positivity))
  refine rad_lt_2_52_M_22_of_pow_casA (D := 180) (e2 := 285) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 180) (e2 := 285) ?_
  have h1 := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hq0_570 (pow_pos (Nat.cast_pos.mpr hR'_pos) (384 + 180)))
    (mul_le_mul_of_nonneg_left hR1 (by positivity))
  have h2 : (2 : ℝ) ^ 285 * (r : ℝ) ^ (764 * er - 194) * P_rest ^ 190 =
      (2 : ℝ) ^ 285 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := by
    rw [mul_assoc, mul_comm ((r : ℝ) ^ (764 * er - 194)) (P_rest ^ 190)]
  have h3 := mul_lt_mul_of_pos_left hStarA (by positivity : (0 : ℝ) < (2 : ℝ) ^ 285)
  have h4 : (2 : ℝ) ^ 285 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 285 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
    simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 180) * (R' : ℝ) ^ (384 + 180)
        < (2 : ℝ) ^ 285 * (r : ℝ) ^ (764 * er - 194) * P_rest ^ 190 := h1
    _ = (2 : ℝ) ^ 285 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := h2
    _ < (2 : ℝ) ^ 285 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := h3
    _ = (2 : ℝ) ^ 285 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3a {q₀ qj r er ej R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M) (her2 : 2 ≤ er)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er))
    (hq0_j_lt : (q₀ : ℝ) < 2 * (qj : ℝ) ^ (2 * ej))
    (hP : (qj : ℝ) ^ (168 * ej) * (R' : ℝ) ^ (384 + 18) ≤ P_rest ^ 190)
    (hStarA : P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h1 : (q₀ : ℝ) ^ 333 < (2 : ℝ) ^ 333 * (r : ℝ) ^ (764 * er - 194) := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 333 ≠ 0)
    rw [mul_pow, ← pow_mul] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)) (by positivity))
  have h2 : (q₀ : ℝ) ^ 84 < (2 : ℝ) ^ 84 * (qj : ℝ) ^ (168 * ej) := by
    have hp := pow_lt_pow_left₀ hq0_j_lt (Nat.cast_nonneg _) (by decide : 84 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * ej * 84 = 168 * ej by ring] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 18) (e2 := 417) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 18) (e2 := 417) ?_
  have hq_le : (q₀ : ℝ) ^ 408 ≤ (q₀ : ℝ) ^ 417 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 417 < (2 : ℝ) ^ 417 * ((qj : ℝ) ^ (168 * ej) * (r : ℝ) ^ (764 * er - 194)) := by
    have hp := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 333 * (q₀ : ℝ) ^ 84 = (q₀ : ℝ) ^ 417 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 333 * (2 : ℝ) ^ 84 = (2 : ℝ) ^ 417 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p, mul_comm ((r : ℝ) ^ (764 * er - 194))] at hp
    exact hp
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 402))
  have hstep2 : (2 : ℝ) ^ 417 * ((qj : ℝ) ^ (168 * ej) * (r : ℝ) ^ (764 * er - 194)) * (R' : ℝ) ^ 402 ≤
      (2 : ℝ) ^ 417 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := by
    have hsw : (2 : ℝ) ^ 417 * ((qj : ℝ) ^ (168 * ej) * (r : ℝ) ^ (764 * er - 194)) * (R' : ℝ) ^ 402 =
        (2 : ℝ) ^ 417 * (((qj : ℝ) ^ (168 * ej) * (R' : ℝ) ^ (384 + 18)) * (r : ℝ) ^ (764 * er - 194)) := by
      generalize (2 : ℝ) ^ 417 = A2
      generalize (qj : ℝ) ^ (168 * ej) = X
      generalize (r : ℝ) ^ (764 * er - 194) = Y
      generalize (R' : ℝ) = Z
      ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarA (by positivity : (0 : ℝ) < (2 : ℝ) ^ 417)
  have h4 : (2 : ℝ) ^ 417 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 417 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 18) * (R' : ℝ) ^ (384 + 18)
        < (2 : ℝ) ^ 417 * ((qj : ℝ) ^ (168 * ej) * (r : ℝ) ^ (764 * er - 194)) * (R' : ℝ) ^ 402 := hstep1
    _ ≤ (2 : ℝ) ^ 417 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := hstep2
    _ < (2 : ℝ) ^ 417 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := hstep3
    _ = (2 : ℝ) ^ 417 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3b {q₀ qj r ej R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2)
    (hq0_j_lt : (q₀ : ℝ) < 2 * (qj : ℝ) ^ (2 * ej))
    (hP : (qj : ℝ) ^ (274 * ej) * (R' : ℝ) ^ (384 + 18) ≤ P_rest ^ 190)
    (hStarA1 : P_rest ^ 190 * (r : ℝ) ^ 570 < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h1 : (q₀ : ℝ) ^ 285 < (2 : ℝ) ^ 285 * (r : ℝ) ^ 570 := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 285 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have h2 : (q₀ : ℝ) ^ 137 < (2 : ℝ) ^ 137 * (qj : ℝ) ^ (274 * ej) := by
    have hp := pow_lt_pow_left₀ hq0_j_lt (Nat.cast_nonneg _) (by decide : 137 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * ej * 137 = 274 * ej by ring] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 18) (e2 := 422) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 18) (e2 := 422) ?_
  have hq_le : (q₀ : ℝ) ^ 408 ≤ (q₀ : ℝ) ^ 422 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 422 < (2 : ℝ) ^ 422 * ((qj : ℝ) ^ (274 * ej) * (r : ℝ) ^ 570) := by
    have hp := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 285 * (q₀ : ℝ) ^ 137 = (q₀ : ℝ) ^ 422 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 285 * (2 : ℝ) ^ 137 = (2 : ℝ) ^ 422 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p, mul_comm ((r : ℝ) ^ 570)] at hp
    exact hp
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 402))
  have hstep2 : (2 : ℝ) ^ 422 * ((qj : ℝ) ^ (274 * ej) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 ≤
      (2 : ℝ) ^ 422 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    have hsw : (2 : ℝ) ^ 422 * ((qj : ℝ) ^ (274 * ej) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 =
        (2 : ℝ) ^ 422 * (((qj : ℝ) ^ (274 * ej) * (R' : ℝ) ^ (384 + 18)) * (r : ℝ) ^ 570) := by
      generalize (2 : ℝ) ^ 422 = A2
      generalize (qj : ℝ) ^ (274 * ej) = X
      generalize (r : ℝ) ^ 570 = Y
      generalize (R' : ℝ) = Z
      ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarA1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 422)
  have h4 : (2 : ℝ) ^ 422 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 422 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 18) * (R' : ℝ) ^ (384 + 18)
        < (2 : ℝ) ^ 422 * ((qj : ℝ) ^ (274 * ej) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 := hstep1
    _ ≤ (2 : ℝ) ^ 422 * (P_rest ^ 190 * (r : ℝ) ^ 570) := hstep2
    _ < (2 : ℝ) ^ 422 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := hstep3
    _ = (2 : ℝ) ^ 422 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3c1 {n q₀ qj r g R' : ℕ} {P_rest M : ℝ}
    (P : OddPerfectParams n) (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hqj_odd : Odd qj)
    (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M)
    (hpg : g * P.p = q₀ ^ 2 + q₀ + 1) (hp1 : P.p + 1 = 2 * P.s * P.v ^ 2)
    (hr2_dvd_v2 : r ^ 2 ∣ P.v ^ 2) (hqj_g : qj ∣ g) (hq0_dvd_j : q₀ ∣ σ 1 (qj ^ 2))
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2)
    (hP : (qj : ℝ) ^ 177 * (R' : ℝ) ^ (384 + 9) ≤ P_rest ^ 190)
    (hStarA1 : P_rest ^ 190 * (r : ℝ) ^ 570 < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h1_r : (q₀ : ℝ) ^ 285 < (2 : ℝ) ^ 285 * (r : ℝ) ^ 570 := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 285 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hqj_phi3 : qj ∣ q₀ ^ 2 + q₀ + 1 := dvd_trans hqj_g ⟨P.p, by linarith⟩
  have hphi3_j : σ 1 (qj ^ 2) = qj ^ 2 + qj + 1 := by
    rw [sigma_one_prime_pow hqj_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  have hq0_dvd_phi3 : q₀ ∣ qj ^ 2 + qj + 1 := hphi3_j ▸ hq0_dvd_j
  obtain ⟨tj, htj⟩ := hq0_dvd_phi3
  have hmod := modular_bound_of_dvd_phi3_and_phi3_eq_mul hqj_p hqj_odd hqj_phi3 (by linarith)
  have hq02_lt : q₀ ^ 2 < 8 * qj ^ 3 := by
    rcases hmod with ⟨_, hq13, _⟩ | ⟨_, hlt⟩
    · exfalso
      have h183 : g * P.p = 183 := by rw [hq13] at hpg; exact hpg
      have hp_dvd183 : P.p ∣ 183 := ⟨g, by linarith⟩
      have hp_eq61 : P.p = 61 := by
        have h3_61 : 183 = 3 * 61 := by decide
        rw [h3_61] at hp_dvd183
        rcases P.hp_prime.dvd_mul.mp hp_dvd183 with h3 | h61
        · have hp3 : P.p = 3 :=
            (Nat.prime_three.eq_one_or_self_of_dvd _ h3).resolve_left P.hp_prime.ne_one
          have := P.hp4; omega
        · exact ((by norm_num : Nat.Prime 61).eq_one_or_self_of_dvd _ h61).resolve_left P.hp_prime.ne_one
      have hv2_dvd31 : P.v ^ 2 ∣ 31 := ⟨P.s, by rw [hp_eq61] at hp1; linarith⟩
      have hr2_dvd31 : r ^ 2 ∣ 31 := dvd_trans hr2_dvd_v2 hv2_dvd31
      have : r ^ 2 ≤ 31 := Nat.le_of_dvd (by decide) hr2_dvd31
      have hr31 : r = 31 := ((by norm_num : Nat.Prime 31).eq_one_or_self_of_dvd r
        (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_dvd31)).resolve_left hr_p.ne_one
      nlinarith
    · exact hlt
  have h2_j : (q₀ : ℝ) ^ 118 < (2 : ℝ) ^ 177 * (qj : ℝ) ^ 177 := by
    have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 3 * (qj : ℝ) ^ 3 := by
      have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((8 * qj ^ 3 : ℕ) : ℝ) := by exact_mod_cast hq02_lt
      push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 59 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 9) (e2 := 462) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 9) (e2 := 462) ?_
  have hq_le : (q₀ : ℝ) ^ 399 ≤ (q₀ : ℝ) ^ 403 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 403 < (2 : ℝ) ^ 462 * ((qj : ℝ) ^ 177 * (r : ℝ) ^ 570) := by
    have hp := mul_lt_mul'' h1_r h2_j (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 285 * (q₀ : ℝ) ^ 118 = (q₀ : ℝ) ^ 403 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 285 * (2 : ℝ) ^ 177 = (2 : ℝ) ^ 462 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p, mul_comm ((r : ℝ) ^ 570)] at hp
    exact hp
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 393))
  have hstep2 : (2 : ℝ) ^ 462 * ((qj : ℝ) ^ 177 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 393 ≤
      (2 : ℝ) ^ 462 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    have hsw : (2 : ℝ) ^ 462 * ((qj : ℝ) ^ 177 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 393 =
        (2 : ℝ) ^ 462 * (((qj : ℝ) ^ 177 * (R' : ℝ) ^ (384 + 9)) * (r : ℝ) ^ 570) := by
      generalize (2 : ℝ) ^ 462 = A2; generalize (qj : ℝ) ^ 177 = X
      generalize (r : ℝ) ^ 570 = Y; generalize (R' : ℝ) = Z; ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarA1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 462)
  have h4 : (2 : ℝ) ^ 462 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 462 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 9) * (R' : ℝ) ^ (384 + 9)
        < (2 : ℝ) ^ 462 * ((qj : ℝ) ^ 177 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 393 := hstep1
    _ ≤ (2 : ℝ) ^ 462 * (P_rest ^ 190 * (r : ℝ) ^ 570) := hstep2
    _ < (2 : ℝ) ^ 462 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := hstep3
    _ = (2 : ℝ) ^ 462 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3c2 {q₀ qj r g s v R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M)
    (hs_pos : 0 < s) (hgsv2_lt : g * s * v ^ 2 < q₀ ^ 2) (hr2_le_v2 : r ^ 2 ≤ v ^ 2)
    (hqj_s : qj ∣ s)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2) (hq0_j_lt : (q₀ : ℝ) < 2 * (qj : ℝ) ^ 2)
    (hP : (qj : ℝ) ^ 168 * (R' : ℝ) ^ (384 + 18) ≤ P_rest ^ 190)
    (hBase1 : P_rest ^ 190 * (r : ℝ) ^ 378 < M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have hgqr_lt : g * qj * r ^ 2 < q₀ ^ 2 := by
    calc
      g * qj * r ^ 2 ≤ g * s * v ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left g (Nat.le_of_dvd hs_pos hqj_s)) hr2_le_v2
      _ < q₀ ^ 2 := hgsv2_lt
  have hStarS : P_rest ^ 190 * (qj : ℝ) ^ 96 * (r : ℝ) ^ 570 <
      M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
    have h96 : (g : ℝ) ^ 96 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192) < (q₀ : ℝ) ^ 192 := by
      have h1 : ((g * qj * r ^ 2 : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgqr_lt
      push_cast at h1
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
      simpa only [mul_pow, ← pow_mul, mul_assoc] using h2
    have hpos_qr : (0 : ℝ) < (qj : ℝ) ^ 96 * (r : ℝ) ^ 192 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hqj_p.pos) 96) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 192)
    have hmul := mul_lt_mul_of_pos_right hBase1 hpos_qr
    have hL : P_rest ^ 190 * (r : ℝ) ^ 378 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192) =
        P_rest ^ 190 * (qj : ℝ) ^ 96 * (r : ℝ) ^ 570 := by
      have hr : (r : ℝ) ^ 378 * (r : ℝ) ^ 192 = (r : ℝ) ^ 570 := by rw [← pow_add]
      have hassoc : P_rest ^ 190 * (r : ℝ) ^ 378 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192) =
          P_rest ^ 190 * (qj : ℝ) ^ 96 * ((r : ℝ) ^ 378 * (r : ℝ) ^ 192) := by
        generalize P_rest ^ 190 = A; generalize (qj : ℝ) ^ 96 = B
        generalize (r : ℝ) ^ 378 = R1; generalize (r : ℝ) ^ 192 = R2; ring
      rw [hassoc, hr]
    have hR : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192) <
        M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
      have hs1 : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192) =
          M ^ 192 * ((g : ℝ) ^ 96 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 192)) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) := by
        generalize M ^ 192 = A; generalize (g : ℝ) ^ 96 = B
        generalize (R' : ℝ) ^ 384 = C; generalize (q₀ : ℝ) ^ 198 = D
        generalize (qj : ℝ) ^ 96 * (r : ℝ) ^ 192 = E; ring
      have hs2 : M ^ 192 * (q₀ : ℝ) ^ 192 * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) =
          M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
        have hq : (q₀ : ℝ) ^ 192 * (q₀ : ℝ) ^ 198 = (q₀ : ℝ) ^ 390 := by rw [← pow_add]
        generalize M ^ 192 = A; generalize (R' : ℝ) ^ 384 = C
        calc
          A * (q₀ : ℝ) ^ 192 * (C * (q₀ : ℝ) ^ 198) = A * C * ((q₀ : ℝ) ^ 192 * (q₀ : ℝ) ^ 198) := by ring
          _ = A * C * (q₀ : ℝ) ^ 390 := by rw [hq]
      have hRp : (0 : ℝ) < (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 384) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 198)
      rw [hs1, ← hs2]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h96 (by positivity)) hRp
    rw [hL] at hmul
    exact lt_trans hmul hR
  have h1_r : (q₀ : ℝ) ^ 285 < (2 : ℝ) ^ 285 * (r : ℝ) ^ 570 := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 285 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have h2_j : (q₀ : ℝ) ^ 132 < (2 : ℝ) ^ 132 * (qj : ℝ) ^ 264 := by
    have hp := pow_lt_pow_left₀ hq0_j_lt (Nat.cast_nonneg _) (by decide : 132 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 18) (e2 := 417) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 18) (e2 := 417) ?_
  have hq_le : (q₀ : ℝ) ^ 408 ≤ (q₀ : ℝ) ^ 417 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 417 < (2 : ℝ) ^ 417 * ((qj : ℝ) ^ 264 * (r : ℝ) ^ 570) := by
    have hp := mul_lt_mul'' h1_r h2_j (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 285 * (q₀ : ℝ) ^ 132 = (q₀ : ℝ) ^ 417 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 285 * (2 : ℝ) ^ 132 = (2 : ℝ) ^ 417 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p, mul_comm ((r : ℝ) ^ 570)] at hp
    exact hp
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 402))
  have hstep2 : (2 : ℝ) ^ 417 * ((qj : ℝ) ^ 264 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 ≤
      (2 : ℝ) ^ 417 * (P_rest ^ 190 * (qj : ℝ) ^ 96 * (r : ℝ) ^ 570) := by
    have hq264 : (qj : ℝ) ^ 264 = (qj : ℝ) ^ 168 * (qj : ℝ) ^ 96 := by rw [← pow_add]
    have hsw : (2 : ℝ) ^ 417 * ((qj : ℝ) ^ 264 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 =
        (2 : ℝ) ^ 417 * (((qj : ℝ) ^ 168 * (R' : ℝ) ^ (384 + 18)) * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 570)) := by
      rw [hq264]
      generalize (2 : ℝ) ^ 417 = A2; generalize (qj : ℝ) ^ 168 = X
      generalize (qj : ℝ) ^ 96 = X2; generalize (r : ℝ) ^ 570 = Y; generalize (R' : ℝ) = Z; ring
    have hsw2 : (2 : ℝ) ^ 417 * (P_rest ^ 190 * (qj : ℝ) ^ 96 * (r : ℝ) ^ 570) =
        (2 : ℝ) ^ 417 * (P_rest ^ 190 * ((qj : ℝ) ^ 96 * (r : ℝ) ^ 570)) := by simp only [mul_assoc]
    rw [hsw, hsw2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarS (by positivity : (0 : ℝ) < (2 : ℝ) ^ 417)
  have h4 : (2 : ℝ) ^ 417 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 417 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 18) * (R' : ℝ) ^ (384 + 18)
        < (2 : ℝ) ^ 417 * ((qj : ℝ) ^ 264 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 := hstep1
    _ ≤ (2 : ℝ) ^ 417 * (P_rest ^ 190 * (qj : ℝ) ^ 96 * (r : ℝ) ^ 570) := hstep2
    _ < (2 : ℝ) ^ 417 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := hstep3
    _ = (2 : ℝ) ^ 417 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3c3i {q₀ qj r R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M)
    (hqj_ne_q0 : qj ≠ q₀) (hq0_dvd_r : q₀ ∣ σ 1 (r ^ 2)) (hqj_dvd_r : qj ∣ σ 1 (r ^ 2))
    (hq0_dvd_j : q₀ ∣ σ 1 (qj ^ 2))
    (hR1 : (R' : ℝ) ^ (384 + 36) ≤ P_rest ^ 190)
    (hStarA1 : P_rest ^ 190 * (r : ℝ) ^ 570 < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have hcop_q0_qj : Nat.Coprime q₀ qj := (Nat.coprime_primes hq₀_p hqj_p).mpr hqj_ne_q0.symm
  have hmul_dvd : q₀ * qj ∣ σ 1 (r ^ 2) := hcop_q0_qj.mul_dvd_of_dvd_of_dvd hq0_dvd_r hqj_dvd_r
  have hq0qj_lt : q₀ * qj < 2 * r ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hr_p (by simpa only [mul_one] using hmul_dvd)
  have hq0_lt_j : q₀ < 2 * qj ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hqj_p (by simpa only [mul_one] using hq0_dvd_j)
  have hq03_lt : q₀ ^ 3 < 8 * r ^ 4 := by
    have hmul : q₀ ^ 3 * qj ^ 2 < (8 * r ^ 4) * qj ^ 2 := by
      calc
        q₀ ^ 3 * qj ^ 2 = (q₀ * qj) ^ 2 * q₀ := by ring
        _ < (2 * r ^ 2) ^ 2 * (2 * qj ^ 2) :=
            Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hq0qj_lt (by decide)) hq0_lt_j
        _ = (8 * r ^ 4) * qj ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq0_426 : (q₀ : ℝ) ^ 426 < (2 : ℝ) ^ 426 * (r : ℝ) ^ 570 := by
    have hc : (q₀ : ℝ) ^ 3 < (2 : ℝ) ^ 3 * (r : ℝ) ^ 4 := by
      have h : ((q₀ ^ 3 : ℕ) : ℝ) < ((8 * r ^ 4 : ℕ) : ℝ) := by exact_mod_cast hq03_lt
      push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 142 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
      show 3 * 142 = 426 by decide, show 4 * 142 = 568 by decide] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by decide : 568 ≤ 570)) (by positivity))
  refine rad_lt_2_52_M_22_of_pow_casA (D := 36) (e2 := 426) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 36) (e2 := 426) ?_
  have h1 := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hq0_426 (pow_pos (Nat.cast_pos.mpr hR'_pos) (384 + 36)))
    (mul_le_mul_of_nonneg_left hR1 (by positivity))
  have h2 : (2 : ℝ) ^ 426 * (r : ℝ) ^ 570 * P_rest ^ 190 =
      (2 : ℝ) ^ 426 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    rw [mul_assoc, mul_comm ((r : ℝ) ^ 570)]
  have h3 := mul_lt_mul_of_pos_left hStarA1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 426)
  have h4 : (2 : ℝ) ^ 426 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 426 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 36) * (R' : ℝ) ^ (384 + 36)
        < (2 : ℝ) ^ 426 * (r : ℝ) ^ 570 * P_rest ^ 190 := h1
    _ = (2 : ℝ) ^ 426 * (P_rest ^ 190 * (r : ℝ) ^ 570) := h2
    _ < (2 : ℝ) ^ 426 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := h3
    _ = (2 : ℝ) ^ 426 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3c3ii {q₀ qj ql r el R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hql_p : ql.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2) (hq0_j_lt : (q₀ : ℝ) < 2 * (qj : ℝ) ^ 2)
    (hq0_dvd_j : q₀ ∣ σ 1 (qj ^ 2)) (hqj_dvd_l : qj ∣ σ 1 (ql ^ (2 * el)))
    (hP : (qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (R' : ℝ) ^ (384 + 18) ≤ P_rest ^ 190)
    (hStarA1 : P_rest ^ 190 * (r : ℝ) ^ 570 < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h1_r : (q₀ : ℝ) ^ 285 < (2 : ℝ) ^ 285 * (r : ℝ) ^ 570 := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 285 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hqj_lt_l : qj < 2 * ql ^ (2 * el) := dvd_sigma_lt_two_mul_pow_e1 hql_p hqj_dvd_l
  have hq0_lt_j : q₀ < 2 * qj ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hqj_p (by simpa only [mul_one] using hq0_dvd_j)
  have hq0_lt_l : q₀ < 8 * ql ^ (4 * el) := by
    calc
      q₀ < 2 * qj ^ 2 := hq0_lt_j
      _ < 2 * (2 * ql ^ (2 * el)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqj_lt_l (by decide)) (by decide)
      _ = 8 * ql ^ (4 * el) := by rw [mul_pow, ← pow_mul]; ring
  have h2_j : (q₀ : ℝ) ^ 84 < (2 : ℝ) ^ 84 * (qj : ℝ) ^ 168 := by
    have hp := pow_lt_pow_left₀ hq0_j_lt (Nat.cast_nonneg _) (by decide : 84 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have h3_l : (q₀ : ℝ) ^ 42 < (2 : ℝ) ^ 126 * (ql : ℝ) ^ (168 * el) := by
    have hc : (q₀ : ℝ) < (2 : ℝ) ^ 3 * (ql : ℝ) ^ (4 * el) := by
      have h : ((q₀ : ℕ) : ℝ) < ((8 * ql ^ (4 * el) : ℕ) : ℝ) := by exact_mod_cast hq0_lt_l
      push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 42 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 4 * el * 42 = 168 * el by ring] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 18) (e2 := 495) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 390) (D := 18) (e2 := 495) ?_
  have hq_le : (q₀ : ℝ) ^ 408 ≤ (q₀ : ℝ) ^ 411 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 411 <
      (2 : ℝ) ^ 495 * ((qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (r : ℝ) ^ 570) := by
    have hp12 := mul_lt_mul'' h1_r h2_j (by positivity) (by positivity)
    have hp123 := mul_lt_mul'' hp12 h3_l (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 285 * (q₀ : ℝ) ^ 84 * (q₀ : ℝ) ^ 42 = (q₀ : ℝ) ^ 411 := by
      rw [← pow_add, ← pow_add]
    have h2p : (2 : ℝ) ^ 285 * (2 : ℝ) ^ 84 * (2 : ℝ) ^ 126 = (2 : ℝ) ^ 495 := by
      rw [← pow_add, ← pow_add]
    rw [hq] at hp123; rw [← h2p]
    generalize (2 : ℝ) ^ 285 = A1 at hp123 ⊢; generalize (2 : ℝ) ^ 84 = A2 at hp123 ⊢
    generalize (2 : ℝ) ^ 126 = A3 at hp123 ⊢; generalize (qj : ℝ) ^ 168 = X at hp123 ⊢
    generalize (ql : ℝ) ^ (168 * el) = Z at hp123 ⊢; generalize (r : ℝ) ^ 570 = Y at hp123 ⊢
    calc
      (q₀ : ℝ) ^ 411 < (A1 * Y * (A2 * X)) * (A3 * Z) := hp123
      _ = A1 * A2 * A3 * (X * Z * Y) := by ring
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 402))
  have hstep2 : (2 : ℝ) ^ 495 * ((qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 ≤
      (2 : ℝ) ^ 495 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    have hsw : (2 : ℝ) ^ 495 * ((qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 =
        (2 : ℝ) ^ 495 * (((qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (R' : ℝ) ^ (384 + 18)) * (r : ℝ) ^ 570) := by
      generalize (2 : ℝ) ^ 495 = A2; generalize (qj : ℝ) ^ 168 = X
      generalize (ql : ℝ) ^ (168 * el) = W; generalize (r : ℝ) ^ 570 = Y; generalize (R' : ℝ) = Z; ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarA1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 495)
  have h4 : (2 : ℝ) ^ 495 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) =
      (2 : ℝ) ^ 495 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by simp only [mul_assoc]
  calc
    (q₀ : ℝ) ^ (390 + 18) * (R' : ℝ) ^ (384 + 18)
        < (2 : ℝ) ^ 495 * ((qj : ℝ) ^ 168 * (ql : ℝ) ^ (168 * el) * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 := hstep1
    _ ≤ (2 : ℝ) ^ 495 * (P_rest ^ 190 * (r : ℝ) ^ 570) := hstep2
    _ < (2 : ℝ) ^ 495 * (M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390) := hstep3
    _ = (2 : ℝ) ^ 495 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := h4

private theorem casA_subcase_A3c3iii {q₀ qj r t et g v R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hr_p : r.Prime) (ht_p : t.Prime)
    (hR'_pos : 0 < R') (hM1 : 1 ≤ M) (hg_pos : 0 < g) (hv_pos : 0 < v) (ht_ne_r : t ≠ r)
    (hgv2_lt : g * v ^ 2 < q₀ ^ 2)
    (hr2_dvd_v2 : r ^ 2 ∣ v ^ 2) (ht2_dvd_v2 : t ^ (2 * et) ∣ v ^ 2)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2) (hq0_j_lt : (q₀ : ℝ) < 2 * (qj : ℝ) ^ 2)
    (hq0_dvd_j : q₀ ∣ σ 1 (qj ^ 2)) (hqj_dvd_t : qj ∣ σ 1 (t ^ (2 * et)))
    (hP : (qj : ℝ) ^ 168 * (R' : ℝ) ^ (384 + 18) ≤ P_rest ^ 190)
    (hBase1 : P_rest ^ 190 * (r : ℝ) ^ 378 < M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have h1_r : (q₀ : ℝ) ^ 285 < (2 : ℝ) ^ 285 * (r : ℝ) ^ 570 := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 285 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hcop_rt : Nat.Coprime (r ^ 2) (t ^ (2 * et)) :=
    ((Nat.coprime_primes hr_p ht_p).mpr (Ne.symm ht_ne_r)).pow _ _
  have hrt_dvd : r ^ 2 * t ^ (2 * et) ∣ v ^ 2 :=
    hcop_rt.mul_dvd_of_dvd_of_dvd hr2_dvd_v2 ht2_dvd_v2
  have hgrt_lt : g * r ^ 2 * t ^ (2 * et) < q₀ ^ 2 := by
    have hle : r ^ 2 * t ^ (2 * et) ≤ v ^ 2 := Nat.le_of_dvd (pow_pos hv_pos 2) hrt_dvd
    calc
      g * r ^ 2 * t ^ (2 * et) = g * (r ^ 2 * t ^ (2 * et)) := by ring
      _ ≤ g * v ^ 2 := Nat.mul_le_mul_left g hle
      _ < q₀ ^ 2 := hgv2_lt
  have hqj_lt_t : qj < 2 * t ^ (2 * et) := dvd_sigma_lt_two_mul_pow_e1 ht_p hqj_dvd_t
  have hq0_lt_j : q₀ < 2 * qj ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hqj_p (by simpa only [mul_one] using hq0_dvd_j)
  have hq0_lt_t : q₀ < 8 * t ^ (4 * et) := by
    calc
      q₀ < 2 * qj ^ 2 := hq0_lt_j
      _ < 2 * (2 * t ^ (2 * et)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hqj_lt_t (by decide)) (by decide)
      _ = 8 * t ^ (4 * et) := by rw [mul_pow, ← pow_mul]; ring
  have hg2r4_lt : g ^ 2 * r ^ 4 < 8 * q₀ ^ 3 := by
    have hsq : (g * r ^ 2 * t ^ (2 * et)) ^ 2 < (q₀ ^ 2) ^ 2 := Nat.pow_lt_pow_left hgrt_lt (by decide)
    have hmul : g ^ 2 * r ^ 4 * q₀ < 8 * q₀ ^ 4 := by
      calc
        g ^ 2 * r ^ 4 * q₀ < g ^ 2 * r ^ 4 * (8 * t ^ (4 * et)) :=
            Nat.mul_lt_mul_of_pos_left hq0_lt_t (Nat.mul_pos (pow_pos hg_pos 2) (pow_pos hr_p.pos 4))
        _ = 8 * (g * r ^ 2 * t ^ (2 * et)) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
        _ < 8 * (q₀ ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
        _ = 8 * q₀ ^ 4 := by rw [← pow_mul]
    have hmul' : g ^ 2 * r ^ 4 * q₀ < (8 * q₀ ^ 3) * q₀ := by
      simpa only [show 8 * q₀ ^ 4 = (8 * q₀ ^ 3) * q₀ by ring] using hmul
    exact Nat.lt_of_mul_lt_mul_right hmul'
  have hStar3 : P_rest ^ 190 * (r : ℝ) ^ 570 < (2 : ℝ) ^ 144 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342 := by
    have h48 : (g : ℝ) ^ 96 * (r : ℝ) ^ 192 < (2 : ℝ) ^ 144 * (q₀ : ℝ) ^ 144 := by
      have h1 : (g : ℝ) ^ 2 * (r : ℝ) ^ 4 < (2 : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by
        have h : ((g ^ 2 * r ^ 4 : ℕ) : ℝ) < ((8 * q₀ ^ 3 : ℕ) : ℝ) := by exact_mod_cast hg2r4_lt
        push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
      have hp := pow_lt_pow_left₀ h1 (by positivity) (by decide : 48 ≠ 0)
      simpa only [mul_pow, ← pow_mul] using hp
    have hmul := mul_lt_mul_of_pos_right hBase1 (pow_pos (Nat.cast_pos.mpr hr_p.pos) 192)
    have hL : P_rest ^ 190 * (r : ℝ) ^ 378 * (r : ℝ) ^ 192 = P_rest ^ 190 * (r : ℝ) ^ 570 := by
      rw [mul_assoc, ← pow_add]
    have hR : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ 192 <
        (2 : ℝ) ^ 144 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342 := by
      have hs1 : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ 192 =
          M ^ 192 * ((g : ℝ) ^ 96 * (r : ℝ) ^ 192) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) := by
        generalize M ^ 192 = A; generalize (g : ℝ) ^ 96 = B; generalize (R' : ℝ) ^ 384 = C
        generalize (q₀ : ℝ) ^ 198 = D; generalize (r : ℝ) ^ 192 = E; ring
      have hs2 : M ^ 192 * ((2 : ℝ) ^ 144 * (q₀ : ℝ) ^ 144) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) =
          (2 : ℝ) ^ 144 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342 := by
        have hq : (q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 198 = (q₀ : ℝ) ^ 342 := by rw [← pow_add]
        generalize M ^ 192 = A; generalize (2 : ℝ) ^ 144 = B; generalize (R' : ℝ) ^ 384 = C
        calc
          A * (B * (q₀ : ℝ) ^ 144) * (C * (q₀ : ℝ) ^ 198)
              = B * A * C * ((q₀ : ℝ) ^ 144 * (q₀ : ℝ) ^ 198) := by ring
          _ = B * A * C * (q₀ : ℝ) ^ 342 := by rw [hq]
      have hRp : (0 : ℝ) < (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 384) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 198)
      rw [hs1, ← hs2]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h48 (by positivity)) hRp
    rw [hL] at hmul
    exact lt_trans hmul hR
  have h2_j : (q₀ : ℝ) ^ 84 < (2 : ℝ) ^ 84 * (qj : ℝ) ^ 168 := by
    have hp := pow_lt_pow_left₀ hq0_j_lt (Nat.cast_nonneg _) (by decide : 84 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 18) (e2 := 513) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 342) (D := 18) (e2 := 513) ?_
  have hq_le : (q₀ : ℝ) ^ 360 ≤ (q₀ : ℝ) ^ 369 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 369 < (2 : ℝ) ^ 369 * ((qj : ℝ) ^ 168 * (r : ℝ) ^ 570) := by
    have hp := mul_lt_mul'' h1_r h2_j (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 285 * (q₀ : ℝ) ^ 84 = (q₀ : ℝ) ^ 369 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 285 * (2 : ℝ) ^ 84 = (2 : ℝ) ^ 369 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p, mul_comm ((r : ℝ) ^ 570)] at hp
    exact hp
  have hstep1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 402))
  have hstep2 : (2 : ℝ) ^ 369 * ((qj : ℝ) ^ 168 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 ≤
      (2 : ℝ) ^ 369 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    have hsw : (2 : ℝ) ^ 369 * ((qj : ℝ) ^ 168 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 =
        (2 : ℝ) ^ 369 * (((qj : ℝ) ^ 168 * (R' : ℝ) ^ (384 + 18)) * (r : ℝ) ^ 570) := by
      generalize (2 : ℝ) ^ 369 = A2; generalize (qj : ℝ) ^ 168 = X
      generalize (r : ℝ) ^ 570 = Y; generalize (R' : ℝ) = Z; ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStar3 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 369)
  have h4 : (2 : ℝ) ^ 369 * ((2 : ℝ) ^ 144 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342) =
      (2 : ℝ) ^ 513 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342 := by
    have h2p : (2 : ℝ) ^ 369 * (2 : ℝ) ^ 144 = (2 : ℝ) ^ 513 := by rw [← pow_add]
    generalize M ^ 192 = A; generalize (R' : ℝ) ^ 384 = C; generalize (q₀ : ℝ) ^ 342 = D
    have hassoc : (2 : ℝ) ^ 369 * ((2 : ℝ) ^ 144 * A * C * D) =
        ((2 : ℝ) ^ 369 * (2 : ℝ) ^ 144) * A * C * D := by
      generalize (2 : ℝ) ^ 369 = E1; generalize (2 : ℝ) ^ 144 = E2; ring
    rw [hassoc, h2p]
  calc
    (q₀ : ℝ) ^ (342 + 18) * (R' : ℝ) ^ (384 + 18)
        < (2 : ℝ) ^ 369 * ((qj : ℝ) ^ 168 * (r : ℝ) ^ 570) * (R' : ℝ) ^ 402 := hstep1
    _ ≤ (2 : ℝ) ^ 369 * (P_rest ^ 190 * (r : ℝ) ^ 570) := hstep2
    _ < (2 : ℝ) ^ 369 * ((2 : ℝ) ^ 144 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342) := hstep3
    _ = (2 : ℝ) ^ 513 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 342 := h4

private theorem casA_subcase_A2a {q₀ r er R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M) (her2 : 2 ≤ er)
    (hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er))
    (hR1 : (R' : ℝ) ^ (384 + 39) ≤ P_rest ^ 190)
    (hStarA2 : P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) <
      (2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have hq0_333 : (q₀ : ℝ) ^ 333 < (2 : ℝ) ^ 333 * (r : ℝ) ^ (764 * er - 194) := by
    have hp := pow_lt_pow_left₀ hq0_r_lt (Nat.cast_nonneg _) (by decide : 333 ≠ 0)
    rw [mul_pow, ← pow_mul] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) (by omega)) (by positivity))
  refine rad_lt_2_52_M_22_of_pow_casA (D := 39) (e2 := 429) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 294) (D := 39) (e2 := 429) ?_
  have h1 := lt_of_lt_of_le
    (mul_lt_mul_of_pos_right hq0_333 (pow_pos (Nat.cast_pos.mpr hR'_pos) (384 + 39)))
    (mul_le_mul_of_nonneg_left hR1 (by positivity))
  have h2 : (2 : ℝ) ^ 333 * (r : ℝ) ^ (764 * er - 194) * P_rest ^ 190 =
      (2 : ℝ) ^ 333 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := by
    rw [mul_assoc, mul_comm ((r : ℝ) ^ (764 * er - 194))]
  have h3 := mul_lt_mul_of_pos_left hStarA2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 333)
  have h4 : (2 : ℝ) ^ 333 * ((2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) =
      (2 : ℝ) ^ 429 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := by
    have h2p : (2 : ℝ) ^ 333 * (2 : ℝ) ^ 96 = (2 : ℝ) ^ 429 := by rw [← pow_add]
    generalize M ^ 192 = A; generalize (R' : ℝ) ^ 384 = C; generalize (q₀ : ℝ) ^ 294 = D
    have hassoc : (2 : ℝ) ^ 333 * ((2 : ℝ) ^ 96 * A * C * D) =
        ((2 : ℝ) ^ 333 * (2 : ℝ) ^ 96) * A * C * D := by
      generalize (2 : ℝ) ^ 333 = E1; generalize (2 : ℝ) ^ 96 = E2; ring
    rw [hassoc, h2p]
  calc
    (q₀ : ℝ) ^ (294 + 39) * (R' : ℝ) ^ (384 + 39)
        < (2 : ℝ) ^ 333 * (r : ℝ) ^ (764 * er - 194) * P_rest ^ 190 := h1
    _ = (2 : ℝ) ^ 333 * (P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194)) := h2
    _ < (2 : ℝ) ^ 333 * ((2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) := h3
    _ = (2 : ℝ) ^ 429 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := h4

private theorem casA_subcase_A2b {q₀ r g s v R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hr_p : r.Prime) (hR'_pos : 0 < R') (hM1 : 1 ≤ M) (hg_pos : 0 < g)
    (h2gsv2 : 2 * g * s * v ^ 2 = q₀ ^ 2 + q₀ + 1 + g)
    (hr_dvd_v : r ∣ v) (hgr_lt_2q0 : g * r ^ 2 < 2 * q₀) (hq0_dvd_r : q₀ ∣ σ 1 (r ^ 2))
    (hR1 : (R' : ℝ) ^ (384 + 186) ≤ P_rest ^ 190)
    (hStarA2 : P_rest ^ 190 * (r : ℝ) ^ 570 <
      (2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
  have hr_dvd_sum : r ∣ q₀ ^ 2 + q₀ + 1 + g := by
    rw [← h2gsv2]; exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_v (by decide)) _
  have hphi3_r : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
    rw [sigma_one_prime_pow hr_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  obtain ⟨tr, htr⟩ : q₀ ∣ r ^ 2 + r + 1 := hphi3_r ▸ hq0_dvd_r
  have hq02_lt : q₀ ^ 2 < 4 * (g + 3) * r ^ 3 :=
    (modular_bound_of_dvd_phi3_add_cofactor_a1 hr_p.two_le hg_pos hr_dvd_sum (by linarith)).2
  have hq0_lt_32r : q₀ < 32 * r := by
    have hmul : q₀ * q₀ < (32 * r) * q₀ := by
      have hg4 : g + 3 ≤ 4 * g := by omega
      calc
        q₀ * q₀ = q₀ ^ 2 := by ring
        _ < 4 * (g + 3) * r ^ 3 := hq02_lt
        _ ≤ 4 * (4 * g) * r ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hg4)
        _ = 16 * r * (g * r ^ 2) := by ring
        _ < 16 * r * (2 * q₀) := Nat.mul_lt_mul_of_pos_left hgr_lt_2q0 (Nat.mul_pos (by decide) hr_p.pos)
        _ = (32 * r) * q₀ := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq0_570 : (q₀ : ℝ) ^ 570 < (2 : ℝ) ^ 2850 * (r : ℝ) ^ 570 := by
    have hc : (q₀ : ℝ) < (2 : ℝ) ^ 5 * (r : ℝ) := by
      have h : ((q₀ : ℕ) : ℝ) < ((32 * r : ℕ) : ℝ) := by exact_mod_cast hq0_lt_32r
      push_cast at h; rwa [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 570 ≠ 0)
    rw [mul_pow, ← pow_mul, show 5 * 570 = 2850 by decide] at hp
    exact hp
  refine rad_lt_2_52_M_22_of_pow_casA (D := 186) (e2 := 2946) hM1 (by decide) (by decide) ?_
  refine cancel_rad_pow_casA hq₀_p.pos hR'_pos (B := 294) (D := 186) (e2 := 2946) ?_
  have hq_le : (q₀ : ℝ) ^ 480 ≤ (q₀ : ℝ) ^ 570 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_570 (pow_pos (Nat.cast_pos.mpr hR'_pos) (384 + 186)))
      (mul_le_mul_of_nonneg_left hR1 (by positivity)))
  have h2 : (2 : ℝ) ^ 2850 * (r : ℝ) ^ 570 * P_rest ^ 190 =
      (2 : ℝ) ^ 2850 * (P_rest ^ 190 * (r : ℝ) ^ 570) := by
    rw [mul_assoc, mul_comm ((r : ℝ) ^ 570)]
  have h3 := mul_lt_mul_of_pos_left hStarA2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2850)
  have h4 : (2 : ℝ) ^ 2850 * ((2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) =
      (2 : ℝ) ^ 2946 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := by
    have h2p : (2 : ℝ) ^ 2850 * (2 : ℝ) ^ 96 = (2 : ℝ) ^ 2946 := by rw [← pow_add]
    generalize M ^ 192 = A; generalize (R' : ℝ) ^ 384 = C; generalize (q₀ : ℝ) ^ 294 = D
    have hassoc : (2 : ℝ) ^ 2850 * ((2 : ℝ) ^ 96 * A * C * D) =
        ((2 : ℝ) ^ 2850 * (2 : ℝ) ^ 96) * A * C * D := by
      generalize (2 : ℝ) ^ 2850 = E1; generalize (2 : ℝ) ^ 96 = E2; ring
    rw [hassoc, h2p]
  calc
    (q₀ : ℝ) ^ (294 + 186) * (R' : ℝ) ^ (384 + 186)
        < (2 : ℝ) ^ 2850 * (r : ℝ) ^ 570 * P_rest ^ 190 := h1
    _ = (2 : ℝ) ^ 2850 * (P_rest ^ 190 * (r : ℝ) ^ 570) := h2
    _ < (2 : ℝ) ^ 2850 * ((2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294) := h3
    _ = (2 : ℝ) ^ 2946 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := h4

/-- **Breakthrough `T17-D` — COMPLETE Case A for `e₀ = 1` (ALL `k ≥ 1`, ALL `g ≥ 1`, ALL `e_j, e_r ≥ 1`, `N = 96`)**:
10/10 subcases (`A.1`, `A.2a`, `A.2b`, `A.3a`, `A.3b`, `A.3c1`, `A.3c2`, `A.3c3i`, `A.3c3ii`, `A.3c3iii`)
closed in A SINGLE theorem with unified bound `(radical P.index : ℝ) < 2 ^ 52 * M ^ 22 ∧ n < B_fin`! -/
theorem lock_c_any_k_e0_one_extra_v_prime_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ), Poly_A ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ : Fin k) (r : ℕ),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        r ∈ P.m.primeFactors → r ∉ P.index.primeFactors →
        q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_A, C, hPA_ne, hC_pos, hmasterA⟩ :=
    lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 96 (by decide)
  set M : ℝ := max C 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 52 * M ^ 22))
  refine ⟨Poly_A, M, B_fin, hPA_ne, hM1,
    fun n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hr_m hr_nd hq0_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set er : ℕ := P.m.factorization r
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_ge1 : 1 ≤ er :=
    (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hodd_m : ∀ x ∈ P.m.primeFactors, Odd x := fun x hx ↦ by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
    exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hm_n)
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hstr_e1 := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0
  have hg_pos : 0 < g := hstruct.1
  have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1; rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  have hvd2 : P.index.factorization q₀ = 2 := hstr_e1.2.2.1
  have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := hstr_e1.2.2.2.1
  have hgsv2_lt : g * P.s * P.v ^ 2 < q₀ ^ 2 := hstr_e1.2.2.2.2
  have hgv2_lt : g * P.v ^ 2 < q₀ ^ 2 := by
    have : g * P.v ^ 2 ≤ g * P.s * P.v ^ 2 := by have := P.hs_pos; nlinarith
    omega
  have hd_prod : P.index = g * ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hm2_prod : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [hm2_prod]; exact sigma_prod_prime_pows_e1 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0_eq : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
      have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0_eq]; ring)
  have hrv := v_fact_of_not_mem_index_casA P hr_m hr_nd
  have hr2_le_v2 : r ^ (2 * er) ≤ P.v ^ 2 := Nat.le_of_dvd (pow_pos P.hv_pos 2) hrv.2
  have hgr2_lt : g * r ^ (2 * er) < q₀ ^ 2 := lt_of_le_of_lt (Nat.mul_le_mul_left g hr2_le_v2) hgv2_lt
  have hraw := hmasterA n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hraw
  have hBase : P_rest ^ 190 * (r : ℝ) ^ (572 * er - 194) <
      M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have hC192 : C ^ 192 ≤ M ^ 192 := pow_le_pow_left₀ hC_pos.le hCM 192
    have hpos_c : (0 : ℝ) < (q₀ : ℝ) ^ 570 * (r : ℝ) ^ 384 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 570) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 384)
    have hL : (q₀ : ℝ) ^ ((2 * 96 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 96 - 2) *
          (r : ℝ) ^ ((2 * 96 - 2) * (2 * er + 1) + 2 * 96 * er) =
        ((q₀ : ℝ) ^ 570 * (r : ℝ) ^ 384) * (P_rest ^ 190 * (r : ℝ) ^ (572 * er - 194)) := by
      have hr_e : (r : ℝ) ^ 384 * (r : ℝ) ^ (572 * er - 194) =
          (r : ℝ) ^ ((2 * 96 - 2) * (2 * er + 1) + 2 * 96 * er) := by
        rw [← pow_add, show 384 + (572 * er - 194) = (2 * 96 - 2) * (2 * er + 1) + 2 * 96 * er by omega]
      have h1 : (q₀ : ℝ) ^ 570 * P_rest ^ 190 * ((r : ℝ) ^ 384 * (r : ℝ) ^ (572 * er - 194)) =
          ((q₀ : ℝ) ^ 570 * (r : ℝ) ^ 384) * (P_rest ^ 190 * (r : ℝ) ^ (572 * er - 194)) := by
        generalize (q₀ : ℝ) ^ 570 = Q; generalize P_rest ^ 190 = Pr
        generalize (r : ℝ) ^ 384 = R1; generalize (r : ℝ) ^ (572 * er - 194) = R2; ring
      rw [← hr_e]; exact h1
    have hR : C ^ (2 * 96) * (g : ℝ) ^ 96 * (R' : ℝ) ^ (4 * 96) * (q₀ : ℝ) ^ (96 * (2 * 1 + 6)) * (r : ℝ) ^ (4 * 96) ≤
        ((q₀ : ℝ) ^ 570 * (r : ℝ) ^ 384) * (M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) := by
      have hq_e : (q₀ : ℝ) ^ 570 * (q₀ : ℝ) ^ 198 = (q₀ : ℝ) ^ 768 := by rw [← pow_add]
      have hrew : ((q₀ : ℝ) ^ 570 * (r : ℝ) ^ 384) * (M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) =
          M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 768 * (r : ℝ) ^ 384 := by
        rw [← hq_e]
        generalize M ^ 192 = A; generalize (g : ℝ) ^ 96 = B; generalize (R' : ℝ) ^ 384 = D
        generalize (q₀ : ℝ) ^ 570 = Q1; generalize (q₀ : ℝ) ^ 198 = Q2; generalize (r : ℝ) ^ 384 = R1
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC192 (by positivity)) (by positivity)) (by positivity)) (by positivity)
    rw [hL] at hraw
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hraw hR) hpos_c.le
  have hStarA : P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
    have hgr96 : (g : ℝ) ^ 96 * (r : ℝ) ^ (192 * er) < (q₀ : ℝ) ^ 192 := by
      have h1 : ((g * r ^ (2 * er) : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgr2_lt
      push_cast at h1
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
      simpa only [mul_pow, ← pow_mul, show 2 * er * 96 = 192 * er by ring] using h2
    have hmul := mul_lt_mul_of_pos_right hBase (pow_pos (Nat.cast_pos.mpr hr_p.pos) (192 * er))
    have hL : P_rest ^ 190 * (r : ℝ) ^ (572 * er - 194) * (r : ℝ) ^ (192 * er) =
        P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) := by
      rw [mul_assoc, ← pow_add, show 572 * er - 194 + 192 * er = 764 * er - 194 by omega]
    have hR : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ (192 * er) <
        M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
      have hs1 : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ (192 * er) =
          M ^ 192 * ((g : ℝ) ^ 96 * (r : ℝ) ^ (192 * er)) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) := by
        generalize M ^ 192 = A; generalize (g : ℝ) ^ 96 = B; generalize (R' : ℝ) ^ 384 = D
        generalize (q₀ : ℝ) ^ 198 = Q1; generalize (r : ℝ) ^ (192 * er) = R1; ring
      have hs2 : M ^ 192 * (q₀ : ℝ) ^ 192 * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) =
          M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
        have hq : (q₀ : ℝ) ^ 192 * (q₀ : ℝ) ^ 198 = (q₀ : ℝ) ^ 390 := by rw [← pow_add]
        generalize M ^ 192 = A; generalize (R' : ℝ) ^ 384 = D
        have hassoc : A * (q₀ : ℝ) ^ 192 * (D * (q₀ : ℝ) ^ 198) =
            A * D * ((q₀ : ℝ) ^ 192 * (q₀ : ℝ) ^ 198) := by
          generalize (q₀ : ℝ) ^ 192 = Q1; generalize (q₀ : ℝ) ^ 198 = Q2; ring
        rw [hassoc, hq]
      have hRpos : (0 : ℝ) < (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 384) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 198)
      rw [hs1, ← hs2]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgr96 (by positivity)) hRpos
    rw [hL] at hmul
    exact lt_trans hmul hR
  have hrad_lt : (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := by
    set ar : ℕ := (σ 1 (r ^ (2 * er))).factorization q₀
    have har_ge1 : 1 ≤ ar := (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1 hr_p _).ne').mp hq0_dvd
    by_cases har2 : 2 ≤ ar
    · exact casA_subcase_A1 hq₀_p hr_p hR'_pos hM1 her_ge1
        (dvd_sigma_lt_two_mul_pow_e1 hr_p
          ((hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1 hr_p _).ne').mpr har2))
        (rpow_le_prest_casA q e i₀ hq_p he_pos 180 (by decide)) hStarA
    · have har1 : ar = 1 := by omega
      have hcop_g_q0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
      have hvg0 : g.factorization q₀ = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hq₀_p.coprime_iff_not_dvd.mp hcop_g_q0.symm)
      have hne_prod : (∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t ht ↦
          (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne'
      have hr_mem_erase : r ∈ P.m.primeFactors.erase q₀ :=
        Finset.mem_erase.mpr ⟨fun h ↦ hr_nd (h ▸ hq_d i₀), hr_m⟩
      have hsum_er : ∑ t ∈ (P.m.primeFactors.erase q₀).erase r,
          (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ = 1 := by
        have h1 : P.index.factorization q₀ =
            g.factorization q₀ + ∑ t ∈ P.m.primeFactors.erase q₀,
              (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ := by
          rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_prod, add_apply,
            factorization_prod_apply_e1 _ _ (fun t ht ↦
              (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne') q₀]
        rw [← Finset.add_sum_erase _ _ hr_mem_erase] at h1
        have : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = ar := rfl
        omega
      obtain ⟨x, hx_mem, hx_pos⟩ : ∃ x ∈ (P.m.primeFactors.erase q₀).erase r,
          0 < (σ 1 (x ^ (2 * P.m.factorization x))).factorization q₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ t ∈ (P.m.primeFactors.erase q₀).erase r,
            (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ = 0 :=
          Finset.sum_eq_zero fun t ht ↦ Nat.eq_zero_of_le_zero (hall t ht)
        omega
      have hx_ne_r : x ≠ r := (Finset.mem_erase.mp hx_mem).1
      have hx_ne_q0 : x ≠ q₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
      have hx_m : x ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_mem)
      have hx_p : x.Prime := Nat.prime_of_mem_primeFactors hx_m
      have hq0_dvd_x : q₀ ∣ σ 1 (x ^ (2 * P.m.factorization x)) :=
        (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1 hx_p _).ne').mpr hx_pos
      have hq0_r_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 hr_p hq0_dvd
      by_cases hx_d : x ∈ P.index.primeFactors
      · rw [← hq_img, Finset.mem_image] at hx_d
        obtain ⟨j, _, rfl⟩ := hx_d
        have hj_ne : j ≠ i₀ := fun h ↦ hx_ne_q0 (congrArg q h)
        have hq0_j_lt : (q₀ : ℝ) < 2 * (q j : ℝ) ^ (2 * e j) := by
          exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (hq_p j) hq0_dvd_x
        by_cases her2 : 2 ≤ er
        · exact casA_subcase_A3a hq₀_p hr_p hR'_pos hM1 her2 hq0_r_lt hq0_j_lt
            (rpow_split1_prest_casA q e i₀ j hq_p he_pos hj_ne (168 * e j) 18 (by decide)
              (by have := he_pos j; omega)) hStarA
        · have her1 : er = 1 := by omega
          have her1' : P.m.factorization r = 1 := her1
          have hStarA1 : P_rest ^ 190 * (r : ℝ) ^ 570 < M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 390 := by
            simpa only [her1] using hStarA
          have hBase1 : P_rest ^ 190 * (r : ℝ) ^ 378 <
              M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 := by
            simpa only [her1] using hBase
          have hr2_dvd_v2 : r ^ 2 ∣ P.v ^ 2 := by simpa only [her1', mul_one] using hrv.2
          have hr2_le_v2_1 : r ^ 2 ≤ P.v ^ 2 := by simpa only [her1, mul_one] using hr2_le_v2
          have hq0_r_lt1 : (q₀ : ℝ) < 2 * (r : ℝ) ^ 2 := by simpa only [her1, mul_one] using hq0_r_lt
          have hq0_dvd_r1 : q₀ ∣ σ 1 (r ^ 2) := by simpa only [her1, mul_one] using hq0_dvd
          by_cases hej2 : 2 ≤ e j
          · exact casA_subcase_A3b hq₀_p hR'_pos hM1 hq0_r_lt1 hq0_j_lt
              (rpow_split1_prest_casA q e i₀ j hq_p he_pos hj_ne (274 * e j) 18 (by decide) (by omega))
              hStarA1
          · have hej1 : e j = 1 := by have := he_pos j; omega
            have hej1' : P.m.factorization (q j) = 1 := hej1
            have hq0_j_lt1 : (q₀ : ℝ) < 2 * (q j : ℝ) ^ 2 := by simpa only [hej1, mul_one] using hq0_j_lt
            have hq0_dvd_j1 : q₀ ∣ σ 1 ((q j) ^ 2) := by simpa only [hej1', mul_one] using hq0_dvd_x
            by_cases hqj_g : q j ∣ g
            · exact casA_subcase_A3c1 P hq₀_p (hq_p j) (hodd_m (q j) (hq_m j)) hr_p hR'_pos hM1
                hpg hp1 hr2_dvd_v2 hqj_g hq0_dvd_j1 hq0_r_lt1
                (rpow_split1_prest_casA q e i₀ j hq_p he_pos hj_ne 177 9 (by decide) (by omega))
                hStarA1
            · by_cases hqj_s : q j ∣ P.s
              · exact casA_subcase_A3c2 hq₀_p (hq_p j) hr_p hR'_pos hM1 P.hs_pos
                  hgsv2_lt hr2_le_v2_1 hqj_s hq0_r_lt1 hq0_j_lt1
                  (rpow_split1_prest_casA q e i₀ j hq_p he_pos hj_ne 168 18 (by decide) (by omega))
                  hBase1
              · have hqj_prod : q j ∣ ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
                  have hdvd := Nat.dvd_of_mem_primeFactors (hq_d j)
                  rw [hd_prod] at hdvd
                  exact (hq_p j).dvd_mul.mp hdvd |>.resolve_left hqj_g
                obtain ⟨t, ht_er, hqj_dvd_t⟩ := (Prime.dvd_finsetProd_iff (hq_p j).prime _).mp hqj_prod
                have ht_ne_q0 : t ≠ q₀ := (Finset.mem_erase.mp ht_er).1
                have ht_m : t ∈ P.m.primeFactors := Finset.mem_of_mem_erase ht_er
                have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_m
                have ht_ne_qj : t ≠ q j := by
                  intro heq; subst heq
                  have h1 := one_add_pred_mul_sigma_one_prime_pow (hq_p j) (2 * P.m.factorization (q j))
                  have hqj_dvd_pow : q j ∣ (q j) ^ (2 * P.m.factorization (q j) + 1) := dvd_pow_self _ (by omega)
                  have hqj_dvd_1 : q j ∣ 1 := by
                    have hsub := dvd_mul_of_dvd_right hqj_dvd_t (q j - 1)
                    exact (Nat.dvd_add_left hsub).mp (h1.symm ▸ hqj_dvd_pow)
                  exact (hq_p j).not_dvd_one hqj_dvd_1
                by_cases ht_r : t = r
                · rw [ht_r] at hqj_dvd_t
                  have hqj_dvd_r1 : q j ∣ σ 1 (r ^ 2) := by simpa only [her1', mul_one] using hqj_dvd_t
                  exact casA_subcase_A3c3i hq₀_p (hq_p j) hr_p hR'_pos hM1 hx_ne_q0
                    hq0_dvd_r1 hqj_dvd_r1 hq0_dvd_j1
                    (rpow_le_prest_casA q e i₀ hq_p he_pos 36 (by decide)) hStarA1
                · by_cases ht_d : t ∈ P.index.primeFactors
                  · rw [← hq_img, Finset.mem_image] at ht_d
                    obtain ⟨l, _, rfl⟩ := ht_d
                    have hl_ne : l ≠ i₀ := fun h ↦ ht_ne_q0 (congrArg q h)
                    have hjl : j ≠ l := fun h ↦ ht_ne_qj (congrArg q h).symm
                    exact casA_subcase_A3c3ii hq₀_p (hq_p j) (hq_p l) hR'_pos hM1
                      hq0_r_lt1 hq0_j_lt1 hq0_dvd_j1 hqj_dvd_t
                      (rpow_split2_prest_casA q e i₀ j l hq_p he_pos hj_ne hl_ne hjl 168 (168 * e l) 18
                        (by decide) (by omega) (by have := he_pos l; omega))
                      hStarA1
                  · have htv := v_fact_of_not_mem_index_casA P ht_m ht_d
                    exact casA_subcase_A3c3iii hq₀_p (hq_p j) hr_p ht_p hR'_pos hM1 hg_pos P.hv_pos ht_r
                      hgv2_lt hr2_dvd_v2 htv.2 hq0_r_lt1 hq0_j_lt1 hq0_dvd_j1 hqj_dvd_t
                      (rpow_split1_prest_casA q e i₀ j hq_p he_pos hj_ne 168 18 (by decide) (by omega))
                      hBase1
      · have hxv := v_fact_of_not_mem_index_casA P hx_m hx_d
        have hcop_rx : Nat.Coprime (r ^ (2 * er)) (x ^ (2 * P.m.factorization x)) :=
          ((Nat.coprime_primes hr_p hx_p).mpr (Ne.symm hx_ne_r)).pow _ _
        have hrx_dvd : r ^ (2 * er) * x ^ (2 * P.m.factorization x) ∣ P.v ^ 2 :=
          hcop_rx.mul_dvd_of_dvd_of_dvd hrv.2 hxv.2
        have hq0_lt_x : q₀ < 2 * x ^ (2 * P.m.factorization x) := dvd_sigma_lt_two_mul_pow_e1 hx_p hq0_dvd_x
        have hgr_lt_2q0 : g * r ^ (2 * er) < 2 * q₀ := by
          have hmul : g * r ^ (2 * er) * q₀ < (2 * q₀) * q₀ := by
            calc
              g * r ^ (2 * er) * q₀ < g * r ^ (2 * er) * (2 * x ^ (2 * P.m.factorization x)) :=
                  Nat.mul_lt_mul_of_pos_left hq0_lt_x (Nat.mul_pos hg_pos (pow_pos hr_p.pos _))
              _ = 2 * (g * (r ^ (2 * er) * x ^ (2 * P.m.factorization x))) := by ring
              _ ≤ 2 * (g * P.v ^ 2) :=
                  Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left g (Nat.le_of_dvd (pow_pos P.hv_pos 2) hrx_dvd))
              _ < 2 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_left hgv2_lt (by decide)
              _ = (2 * q₀) * q₀ := by ring
          exact Nat.lt_of_mul_lt_mul_right hmul
        have hStarA2 : P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) <
            (2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := by
          have hgr96 : (g : ℝ) ^ 96 * (r : ℝ) ^ (192 * er) < (2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 96 := by
            have h1 : ((g * r ^ (2 * er) : ℕ) : ℝ) < ((2 * q₀ : ℕ) : ℝ) := by exact_mod_cast hgr_lt_2q0
            push_cast at h1
            have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 96 ≠ 0)
            simpa only [mul_pow, ← pow_mul, show 2 * er * 96 = 192 * er by ring] using h2
          have hmul := mul_lt_mul_of_pos_right hBase (pow_pos (Nat.cast_pos.mpr hr_p.pos) (192 * er))
          have hL : P_rest ^ 190 * (r : ℝ) ^ (572 * er - 194) * (r : ℝ) ^ (192 * er) =
              P_rest ^ 190 * (r : ℝ) ^ (764 * er - 194) := by
            rw [mul_assoc, ← pow_add, show 572 * er - 194 + 192 * er = 764 * er - 194 by omega]
          have hR : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ (192 * er) <
              (2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := by
            have hs1 : M ^ 192 * (g : ℝ) ^ 96 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 * (r : ℝ) ^ (192 * er) =
                M ^ 192 * ((g : ℝ) ^ 96 * (r : ℝ) ^ (192 * er)) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) := by
              generalize M ^ 192 = A; generalize (g : ℝ) ^ 96 = B; generalize (R' : ℝ) ^ 384 = D
              generalize (q₀ : ℝ) ^ 198 = Q1; generalize (r : ℝ) ^ (192 * er) = R1; ring
            have hs2 : M ^ 192 * ((2 : ℝ) ^ 96 * (q₀ : ℝ) ^ 96) * ((R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198) =
                (2 : ℝ) ^ 96 * M ^ 192 * (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 294 := by
              have hq : (q₀ : ℝ) ^ 96 * (q₀ : ℝ) ^ 198 = (q₀ : ℝ) ^ 294 := by rw [← pow_add]
              generalize M ^ 192 = A; generalize (2 : ℝ) ^ 96 = B; generalize (R' : ℝ) ^ 384 = D
              have hassoc : A * (B * (q₀ : ℝ) ^ 96) * (D * (q₀ : ℝ) ^ 198) =
                  B * A * D * ((q₀ : ℝ) ^ 96 * (q₀ : ℝ) ^ 198) := by
                generalize (q₀ : ℝ) ^ 96 = Q1; generalize (q₀ : ℝ) ^ 198 = Q2; ring
              rw [hassoc, hq]
            have hRp : (0 : ℝ) < (R' : ℝ) ^ 384 * (q₀ : ℝ) ^ 198 :=
              mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 384) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 198)
            rw [hs1, ← hs2]
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgr96 (by positivity)) hRp
          rw [hL] at hmul
          exact lt_trans hmul hR
        by_cases her2 : 2 ≤ er
        · exact casA_subcase_A2a hq₀_p hr_p hR'_pos hM1 her2 hq0_r_lt
            (rpow_le_prest_casA q e i₀ hq_p he_pos 39 (by decide)) hStarA2
        · have her1 : er = 1 := by omega
          have her1' : P.m.factorization r = 1 := her1
          have hr_dvd_v : r ∣ P.v := by
            have h := hrv.2; rw [her1', mul_one] at h
            exact hr_p.dvd_of_dvd_pow (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) h)
          exact casA_subcase_A2b hq₀_p hr_p hR'_pos hM1 hg_pos h2gsv2 hr_dvd_v
            (by simpa only [her1] using hgr_lt_2q0) (by simpa only [her1, mul_one] using hq0_dvd)
            (rpow_le_prest_casA q e i₀ hq_p he_pos 186 (by decide))
            (by simpa only [her1] using hStarA2)
  have hrad_lt' : (radical P.index : ℝ) < (2 : ℝ) ^ 52 * M ^ 22 := hrad_r ▸ hrad_lt
  exact ⟨hrad_lt', hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt'.le (Nat.le_ceil _)))⟩


end Strategy.Proofs
