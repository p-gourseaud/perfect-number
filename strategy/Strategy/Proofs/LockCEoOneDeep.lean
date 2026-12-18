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

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

/-! ### Bloc 0 : Utilitaires partagés (`_e1`) -/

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

/-! ### Bloc 1 : Socle pur `ℕ`, `T17-B`, Modulaire et Goormaghtigh complet -/

/-- 1. Vacuité pure `ℕ` : `q₀` premier, `q₀ % 3 = 2` ⇒ `∀ r, ¬ (q₀ ∣ r^2 + r + 1)`. -/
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

/-- 2. Structure exacte `e₀ = 1` (tout `g ≥ 1`) : `q₀ ∤ P.s`, `q₀ ∤ P.v`, `v_{q₀}(P.index) = 2`,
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

/-- 3. **Percée `T17-B` (`100 % ℕ` — ZÉRO `abc`, ZÉRO `JRB`, ZÉRO `Poly = 0`)** :
Pour tout nombre parfait impair avec `P.α = 1`, `omega n + bigOmega g ≤ bigOmega P.index + 2`,
`bigOmega P.index ≤ 2 * ∑_{q ∈ d.pf} e_q`, et par Nielsen `n < 2 ^ (4 ^ (bigOmega P.index + 2))` ! -/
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

/-- 4a. Nouvelle borne modulaire `a = 1` : `r ∣ q₀^2 + q₀ + 1 + g ∧ r^2 + r + 1 = t * q₀`
⇒ `r ∣ (g + 1) * t^2 + t + 1` et `q₀ ^ 2 < 4 * (g + 3) * r ^ 3`. -/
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

/-- 4b. Nouvelle borne modulaire `a = 2` : `r ∣ q₀^2 + q₀ + 1 + g ∧ r^2 + r + 1 = t * q₀^2`
⇒ `r ∣ (g + 1)^2 * t^2 + (2 * g + 1) * t + 1` et `q₀ ^ 4 < 4 * (g + 3) ^ 2 * r ^ 3`. -/
theorem modular_bound_of_dvd_phi3_add_cofactor_a2
    {q₀ r t g : ℕ} (hr2 : 2 ≤ r) (hg1 : 1 ≤ g)
    (hdvd : r ∣ q₀ ^ 2 + q₀ + 1 + g) (hphi3 : r ^ 2 + r + 1 = t * q₀ ^ 2) :
    r ∣ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 ∧ q₀ ^ 4 < 4 * (g + 3) ^ 2 * r ^ 3 := by
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp only [zero_mul] at hphi3; nlinarith
    · exact hpos
  have hid : (((g : ℤ) + 1) * t + 1 - t * q₀) *
        ((t : ℤ) * ((q₀ : ℤ) ^ 2 + q₀ + 1 + g) - (t * (q₀ : ℤ) ^ 2 - 1)) +
      (t : ℤ) * (t * (q₀ : ℤ) ^ 2 - 1) =
      ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by ring
  have hr_dvd_tq2 : (r : ℤ) ∣ (t : ℤ) * (q₀ : ℤ) ^ 2 - 1 := ⟨(r : ℤ) + 1, by
    have h : ((r ^ 2 + r + 1 : ℕ) : ℤ) = ((t * q₀ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hphi3
    push_cast at h; linarith⟩
  have hr_dvd_q : (r : ℤ) ∣ (q₀ : ℤ) ^ 2 + q₀ + 1 + g := by exact_mod_cast hdvd
  have hr_dvd_poly_z : (r : ℤ) ∣ ((g : ℤ) + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by
    rw [← hid]
    exact dvd_add
      (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hr_dvd_q _) hr_dvd_tq2) _)
      (dvd_mul_of_dvd_right hr_dvd_tq2 _)
  have hr_dvd_poly : r ∣ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := by exact_mod_cast hr_dvd_poly_z
  have hr_le : r ≤ (g + 3) ^ 2 * t ^ 2 := by
    have h1 : r ≤ (g + 1) ^ 2 * t ^ 2 + (2 * g + 1) * t + 1 := Nat.le_of_dvd (by positivity) hr_dvd_poly
    have ht1 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    have h1t : 1 ≤ t ^ 2 := pow_pos ht_pos 2
    have h2 : (2 * g + 1) * t + 1 ≤ (4 * g + 8) * t ^ 2 := by nlinarith
    nlinarith
  have htq2_lt : t * q₀ ^ 2 < 2 * r ^ 2 := by nlinarith
  have hmul : r * q₀ ^ 4 < r * (4 * (g + 3) ^ 2 * r ^ 3) := by
    calc
      r * q₀ ^ 4 ≤ ((g + 3) ^ 2 * t ^ 2) * q₀ ^ 4 := Nat.mul_le_mul_right _ hr_le
      _ = (g + 3) ^ 2 * (t * q₀ ^ 2) ^ 2 := by ring
      _ < (g + 3) ^ 2 * (2 * r ^ 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left htq2_lt (by decide)) (by positivity)
      _ = r * (4 * (g + 3) ^ 2 * r ^ 3) := by ring
  exact ⟨hr_dvd_poly, Nat.lt_of_mul_lt_mul_left hmul⟩

/-- 5. Borne modulaire `q_j ∣ Φ₃(q₀) ∧ q_j² + q_j + 1 = t * q₀` :
soit `(q_j = 3 ∧ q₀ = 13 ∧ t = 1)`, soit `(2 ≤ t ∧ q₀ ^ 2 < 8 * q_j ^ 3)`. -/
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

/-- 6. **Goormaghtigh complet (`3 ≤ n₂ < n₁` impairs)** sous `EffectiveABC` seul :
si `r₁, r₂` sont premiers `≥ 3`, `3 ≤ n₂ < n₁` impairs et `σ(r₁^(n₁-1)) = σ(r₂^(n₂-1)) = q₁`,
alors `(q₁ : ℝ) < 24 ^ 17 * max (K (1 / 24)) 1 ^ 16`. -/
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

/-! ### Bloc 2 : Percée `T17-A1` — Fermeture 100 % de `e₀ = 1, g = 1` (tout `k ≥ 1`) -/

private theorem g1_casA_rad_e1 {q0 R' Pr r M_A : ℝ} {er : ℕ}
    (hq0_pos : 0 < q0) (hR'_pos : 0 < R') (hr1 : 1 ≤ r)
    (hMA1 : 1 ≤ M_A)
    (hEqA : Pr ^ 62 * r ^ (188 * er - 66) < M_A ^ 64 * R' ^ 128 * q0 ^ 70)
    (her : 2 ≤ er)
    (hq0_lt : q0 < 2 * r ^ (2 * er))
    (hR_le : R' ^ 7 * R' ^ 128 ≤ Pr ^ 62) :
    q0 * R' < (2 : ℝ) ^ 11 * M_A ^ 10 := by
  have hq0_77 : q0 ^ 77 < (2 : ℝ) ^ 77 * r ^ (154 * er) := by
    have h := pow_lt_pow_left₀ hq0_lt hq0_pos.le (by decide : 77 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * er * 77 = 154 * er by ring] using h
  have hr_le : r ^ (154 * er) ≤ r ^ (188 * er - 66) := pow_le_pow_right₀ hr1 (by omega)
  have h7 : (q0 * R') ^ 7 < ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 := by
    have hpos : 0 < R' ^ 128 * q0 ^ 70 := mul_pos (pow_pos hR'_pos 128) (pow_pos hq0_pos 70)
    have hR_pos : 0 < R' ^ 7 * R' ^ 128 := mul_pos (pow_pos hR'_pos 7) (pow_pos hR'_pos 128)
    have hmul : (q0 * R') ^ 7 * (R' ^ 128 * q0 ^ 70) < ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 * (R' ^ 128 * q0 ^ 70) := by
      have hstep1 : (q0 * R') ^ 7 * (R' ^ 128 * q0 ^ 70) = q0 ^ 77 * (R' ^ 7 * R' ^ 128) := by ring
      have hstep2 : q0 ^ 77 * (R' ^ 7 * R' ^ 128) < ((2 : ℝ) ^ 77 * r ^ (188 * er - 66)) * Pr ^ 62 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_of_lt_of_le hq0_77
          (mul_le_mul_of_nonneg_left hr_le (by positivity))) hR_pos)
          (mul_le_mul_of_nonneg_left hR_le (by positivity))
      have hstep3 : ((2 : ℝ) ^ 77 * r ^ (188 * er - 66)) * Pr ^ 62 <
          (2 : ℝ) ^ 77 * (M_A ^ 64 * R' ^ 128 * q0 ^ 70) := by
        rw [show ((2 : ℝ) ^ 77 * r ^ (188 * er - 66)) * Pr ^ 62 = (2 : ℝ) ^ 77 * (Pr ^ 62 * r ^ (188 * er - 66)) by ring]
        exact mul_lt_mul_of_pos_left hEqA (by positivity)
      have hMle : M_A ^ 64 ≤ (M_A ^ 10) ^ 7 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hMA1 (by decide)
      have hstep4 : (2 : ℝ) ^ 77 * (M_A ^ 64 * R' ^ 128 * q0 ^ 70) ≤
          ((2 : ℝ) ^ 11 * M_A ^ 10) ^ 7 * (R' ^ 128 * q0 ^ 70) := by
        have h2e : (2 : ℝ) ^ 77 = ((2 : ℝ) ^ 11) ^ 7 := by rw [← pow_mul]
        rw [mul_pow, ← h2e, show (2 : ℝ) ^ 77 * (M_A ^ 64 * R' ^ 128 * q0 ^ 70) =
            ((2 : ℝ) ^ 77 * M_A ^ 64) * (R' ^ 128 * q0 ^ 70) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
      exact lt_of_lt_of_le (lt_trans (hstep1.symm ▸ hstep2) hstep3) hstep4
    exact lt_of_mul_lt_mul_right hmul hpos.le
  exact lt_of_pow_lt_pow_left₀ 7 (by positivity) h7

private theorem g1_casB_rad_e1 {q0 R' Pr M_B : ℝ}
    (hq0_pos : 0 < q0) (hR'_pos : 0 < R')
    (hMB1 : 1 ≤ M_B)
    (hEqB : Pr ^ 62 < M_B ^ 64 * R' ^ 128 * q0 ^ 70)
    (h80_138 : q0 ^ 80 * R' ^ 138 < (4 : ℝ) ^ 40 * Pr ^ 62) :
    q0 * R' < (2 : ℝ) ^ 8 * M_B ^ 7 := by
  have h10 : (q0 * R') ^ 10 < ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 := by
    have hpos : 0 < R' ^ 128 * q0 ^ 70 := mul_pos (pow_pos hR'_pos 128) (pow_pos hq0_pos 70)
    have hmul : (q0 * R') ^ 10 * (R' ^ 128 * q0 ^ 70) < ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 * (R' ^ 128 * q0 ^ 70) := by
      have hstep1 : (q0 * R') ^ 10 * (R' ^ 128 * q0 ^ 70) = q0 ^ 80 * R' ^ 138 := by ring
      have hstep3 : (4 : ℝ) ^ 40 * Pr ^ 62 < (4 : ℝ) ^ 40 * (M_B ^ 64 * R' ^ 128 * q0 ^ 70) :=
        mul_lt_mul_of_pos_left hEqB (by positivity)
      have h4eq : (4 : ℝ) ^ 40 = ((2 : ℝ) ^ 8) ^ 10 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      have hMle : M_B ^ 64 ≤ (M_B ^ 7) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hMB1 (by decide)
      have hstep4 : (4 : ℝ) ^ 40 * (M_B ^ 64 * R' ^ 128 * q0 ^ 70) ≤
          ((2 : ℝ) ^ 8 * M_B ^ 7) ^ 10 * (R' ^ 128 * q0 ^ 70) := by
        rw [mul_pow, ← h4eq, show (4 : ℝ) ^ 40 * (M_B ^ 64 * R' ^ 128 * q0 ^ 70) =
            ((4 : ℝ) ^ 40 * M_B ^ 64) * (R' ^ 128 * q0 ^ 70) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (by positivity)) (by positivity)
      exact lt_of_lt_of_le (lt_trans (hstep1.symm ▸ h80_138) hstep3) hstep4
    exact lt_of_mul_lt_mul_right hmul hpos.le
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10

private theorem prod_lt_prod_nat_of_nonempty_e1 {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hs : s.Nonempty) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.prod_singleton] using hfg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact Nat.mul_lt_mul'' (hfg a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))

private theorem e0_one_g1_casB_bounds_e1
    {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k)
    (hα1 : P.α = 1) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (he0 : P.m.factorization (q i₀) = 1) (hg1 : eulerGeneratorCofactor P (q i₀) = 1)
    (hno_extra : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
      ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
    (hge2_of_dvd : ∀ {r er : ℕ}, r.Prime → 1 ≤ er → q i₀ ∣ σ 1 (r ^ (2 * er)) → 2 ≤ er) :
    (q i₀ : ℝ) ^ 80 * ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ 138 <
      (4 : ℝ) ^ 40 * (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ 62 := by
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hvd2 : P.index.factorization q₀ = 2 :=
    (alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0).2.2.1
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hvd_sum : 2 = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
    have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
      have hm_eq : ∏ r ∈ P.m.primeFactors, r ^ P.m.factorization r = P.m := by
        rw [← Nat.support_factorization]
        exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hm2_prod]
      exact sigma_prod_prime_pows_e1 P.m.primeFactors _ (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0_eq : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = P.p := by
      have := hstruct.2.1; rw [hg1, mul_one] at this; exact this.symm
    have hd_prod : P.index = ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
        rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0_eq])
    have h1 : P.index.factorization q₀ =
        ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      rw [hd_prod]
      exact factorization_prod_apply_e1 _ _ (fun r hr ↦
        (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) _).ne') q₀
    have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := fun r hr ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
        (prime_mem_m_of_mem_index_e1 P (Finset.mem_of_mem_erase hr)).1⟩
    have h2 : ∑ r ∈ P.m.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ := by
      symm
      refine Finset.sum_subset hsub fun r hr hr_nd ↦ Nat.factorization_eq_zero_of_not_dvd
        (hno_extra r (Finset.mem_of_mem_erase hr) fun hd ↦
          hr_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, hd⟩))
    have himg_erase : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
      rw [← hq_img]; ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨j, hj, hqj⟩ ↦ ⟨fun h ↦ hj (hq_inj (by rw [hqj, h])), ⟨j, hqj⟩⟩,
        fun ⟨hne_x, j, hqj⟩ ↦ ⟨j, fun h ↦ hne_x (by rw [← hqj, h]), hqj⟩⟩
    have h3 : ∑ r ∈ P.index.primeFactors.erase q₀, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ =
        ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      rw [← himg_erase, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have h4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
        ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_notJ ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hj_notJ (Finset.mem_filter.mpr ⟨hj, hd⟩)
    exact hvd2.symm.trans (h1.trans (h2.trans (h3.trans h4)))
  have hJ_card_le2 : J.card ≤ 2 := by
    have hle : J.card ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      calc
        J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hd := (Finset.mem_filter.mp hj).2
          exact (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1 (hq_p j) _).ne').mp hd
    omega
  have hJ_e_ge2 : ∀ j ∈ J, 2 ≤ e j := fun j hj ↦
    hge2_of_dvd (hq_p j) (he_pos j) (Finset.mem_filter.mp hj).2
  have hq0_sq_lt : q₀ ^ 2 < 4 * ∏ j ∈ J, (q j) ^ (2 * e j) := by
    have hdvd_prod : q₀ ^ 2 ∣ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) := by
      have hne : (∏ j ∈ J, σ 1 ((q j) ^ (2 * e j))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sigma_pp_pos_e1 (hq_p j) _).ne'
      refine (hq₀_p.pow_dvd_iff_le_factorization hne).mpr ?_
      rw [factorization_prod_apply_e1 _ _ (fun j _ ↦ (sigma_pp_pos_e1 (hq_p j) _).ne')]
      exact hvd_sum.le
    have hle_prod : q₀ ^ 2 ≤ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) :=
      Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ sigma_pp_pos_e1 (hq_p j) _) hdvd_prod
    have hJ_nonempty : J.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_sum; omega
    have hσ_lt : ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) < ∏ j ∈ J, (2 * (q j) ^ (2 * e j)) :=
      prod_lt_prod_nat_of_nonempty_e1 hJ_nonempty fun j _ ↦ dvd_sigma_lt_two_mul_pow_e1 (hq_p j) dvd_rfl
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hσ_lt
    have h2le4 : 2 ^ J.card ≤ 4 := le_trans (Nat.pow_le_pow_right (by decide) hJ_card_le2) (by decide)
    exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hσ_lt (Nat.mul_le_mul_right _ h2le4))
  have hq0_80 : (q₀ : ℝ) ^ 80 < (4 : ℝ) ^ 40 * (∏ j ∈ J, (q j : ℝ) ^ (80 * e j)) := by
    have hcast : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by
      exact_mod_cast hq0_sq_lt
    push_cast at hcast
    have h40 := pow_lt_pow_left₀ hcast (by positivity) (by decide : 40 ≠ 0)
    rw [← pow_mul, mul_pow, ← Finset.prod_pow] at h40
    have hprod_eq : (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j)) ^ 40) = ∏ j ∈ J, (q j : ℝ) ^ (80 * e j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]; congr 1; ring
    rwa [hprod_eq] at h40
  have hP_low : (∏ j ∈ J, (q j : ℝ) ^ (80 * e j)) * (R' : ℝ) ^ 138 ≤ P_rest ^ 62 := by
    have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
    have hR_split : (R' : ℝ) ^ 138 =
        (∏ j ∈ J, (q j : ℝ) ^ 138) * (∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 138) := by
      dsimp only [R']; push_cast; rw [← Finset.prod_pow]
      exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
    have hP_split : P_rest ^ 62 =
        (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 62) *
          (∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 62) := by
      dsimp only [P_rest]; rw [← Finset.prod_pow]
      exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
    rw [hR_split, hP_split, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := hJ_e_ge2 j hj; omega)
    · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
  have hR138_pos : (0 : ℝ) < (R' : ℝ) ^ 138 := pow_pos (Nat.cast_pos.mpr hR'_pos) 138
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_80 hR138_pos)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity))

/-- 8. **Percée `T17-A1` — Fermeture 100 % de `P.α = 1 ∧ e₀ = 1 ∧ g = 1` (TOUT `k ≥ 1`, `N = 32`)**
sous `JointRadicalBoundStmt` seul, réutilisant `mixedEq2EvalPoint` & `mixedEq2ExtraEvalPoint` ! -/
theorem lock_c_any_k_e0_one_g1_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (B_fin : ℕ),
      Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        n < B_fin := by
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_A, C_A, hPA_ne, hCA_pos, hmasterA⟩ :=
    lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 32 (by decide)
  obtain ⟨Poly_B, C_B, hPB_ne, hCB_pos, hmasterB⟩ :=
    lock_c_mixed_eq2_jrb_pow2N_master hJ k 32 (by decide)
  set M_A : ℝ := max C_A 1
  set M_B : ℝ := max C_B 1
  have hMA1 : (1 : ℝ) ≤ M_A := le_max_right _ _
  have hMB1 : (1 : ℝ) ≤ M_B := le_max_right _ _
  obtain ⟨B_A, hBA⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 11 * M_A ^ 10))
  obtain ⟨B_B, hBB⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 8 * M_B ^ 7))
  set B_Niel : ℕ := 2 ^ (4 ^ (k + 1))
  set B_fin : ℕ := max (max B_A B_B) B_Niel
  refine ⟨Poly_B, Poly_A, B_fin, hPB_ne, hPA_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1 hneB hneA ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hp_eq : P.p = q₀ ^ 2 + q₀ + 1 := by
    have h := hstruct.2.1
    rw [hg1, mul_one, he0, mul_one, sigma_one_prime_pow hq₀_p] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith [h]
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
  -- Cas `q₀ = 3` (100 % pur `ℕ` via Nielsen !)
  by_cases hq0_3 : q₀ = 3
  · have hp13 : P.p = 13 := by rw [hp_eq, hq0_3]; decide
    have hv1 : P.v = 1 := by
      have h14 : 2 * P.s * P.v ^ 2 = 14 := by rw [hp13] at hp1; exact hp1.symm
      have h7 : P.s * P.v ^ 2 = 7 := by
        have : 2 * (P.s * P.v ^ 2) = 2 * 7 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
      have hv_le : P.v ^ 2 ≤ 7 := by have := P.hs_pos; nlinarith
      have := P.hv_pos
      rcases (by omega : P.v = 1 ∨ 2 ≤ P.v) with h1 | h2
      · exact h1
      · have hvdvd : P.v ^ 2 ∣ 7 := ⟨P.s, by linarith⟩
        have h7eq : P.v ^ 2 = 7 := (Nat.prime_seven.eq_one_or_self_of_dvd _ hvdvd).resolve_left (by nlinarith)
        rcases (by omega : P.v = 2 ∨ 3 ≤ P.v) with h2v | h3v
        · rw [h2v] at h7eq; omega
        · have : 9 ≤ P.v ^ 2 := by nlinarith
          omega
    have hm_pf_eq : P.m.primeFactors = P.index.primeFactors := by
      have hm_su : P.m = P.s * P.u := by dsimp only [OddPerfectParams.m]; rw [hv1, mul_one]
      ext x; simp only [Nat.mem_primeFactors, ne_eq, (m_pos_e1 P).ne', (index_pos_e1 P).ne',
        not_false_eq_true, and_true]
      refine ⟨fun ⟨hx, hxm⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxd⟩ ↦ ⟨hx, ?_⟩⟩
      · rw [hm_su] at hxm; dsimp only [OddPerfectParams.index]
        rcases hx.dvd_mul.mp hxm with hxs | hxu
        · exact dvd_mul_of_dvd_left hxs _
        · exact dvd_mul_of_dvd_right (dvd_pow hxu (by decide)) _
      · dsimp only [OddPerfectParams.index] at hxd; rw [hm_su]
        rcases hx.dvd_mul.mp hxd with hxs | hxu
        · exact dvd_mul_of_dvd_left hxs _
        · exact dvd_mul_of_dvd_right (hx.dvd_of_dvd_pow hxu) _
    have hω_n : omega n = k + 1 := by
      unfold omega
      have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
        have hcop : Nat.Coprime P.p (P.m ^ 2) := P.hcop.pow_right 2
        have h1 : n = P.p * P.m ^ 2 := by simpa only [hα1, pow_one] using P.hn_eq
        conv_lhs => rw [h1]
        rw [hcop.primeFactors_mul, P.hp_prime.primeFactors,
          Nat.primeFactors_pow P.m (by decide : 2 ≠ 0), Finset.singleton_union]
      rw [hpf, Finset.card_insert_of_notMem, hm_pf_eq, ← hq_img,
        Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
      intro hp_m
      exact P.hp_prime.not_dvd_one
        (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hp_m))
    have hNiel := nielsen_upper_bound n hodd hperf
    rw [hω_n] at hNiel
    exact lt_of_lt_of_le hNiel (le_max_right _ _)
  · -- `q₀ > 3` ⇒ `q₀ % 3 = 2` ⇒ `∀ r, ¬ (q₀ ∣ r^2 + r + 1)` !
    have hq0_mod3 : q₀ % 3 = 2 := by
      have hne0 : q₀ % 3 ≠ 0 := by
        intro h0
        have h3d : 3 ∣ q₀ := Nat.dvd_iff_mod_eq_zero.mpr h0
        exact hq0_3 ((hq₀_p.eq_one_or_self_of_dvd 3 h3d).resolve_left (by decide)).symm
      have hne1 : q₀ % 3 ≠ 1 := by
        intro h1
        have h3p : 3 ∣ P.p := by
          rw [hp_eq]
          set m := q₀ / 3
          have hdiv : q₀ = 3 * m + 1 := by omega
          refine ⟨3 * m ^ 2 + 3 * m + 1, ?_⟩
          rw [hdiv]; ring
        have hp3 := (P.hp_prime.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide)
        have hgt : 3 < P.p := by rw [hp_eq]; nlinarith
        omega
      omega
    have hge2_of_dvd : ∀ {r er : ℕ}, r.Prime → 1 ≤ er → q₀ ∣ σ 1 (r ^ (2 * er)) → 2 ≤ er := by
      intro r er hr her hdvd
      by_contra hlt
      have her1 : er = 1 := by omega
      rw [her1, mul_one, sigma_one_prime_pow hr] at hdvd
      have hphi3 : q₀ ∣ r ^ 2 + r + 1 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_assoc, add_comm, add_left_comm] using hdvd
      exact not_dvd_phi3_of_prime_mod_three_eq_two hq₀_p hq0_mod3 r hphi3
    by_cases hEx : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧
        q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
    · obtain ⟨r, hr_m, hr_nd, hq0_dvd⟩ := hEx
      set er := P.m.factorization r
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have her_ge1 : 1 ≤ er :=
        (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      have her_ge2 : 2 ≤ er := hge2_of_dvd hr_p her_ge1 hq0_dvd
      have hraw := hmasterA n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd
        (hneA r hr_m hr_nd hq0_dvd)
      have he0' : P.m.factorization (q i₀) = 1 := he0
      have hg1' : eulerGeneratorCofactor P (q i₀) = 1 := hg1
      have hEqA : P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66) <
          M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 := by
        dsimp only at hraw
        simp only [he0', hg1', Nat.cast_one, one_pow, mul_one] at hraw
        have hC64 : C_A ^ 64 ≤ M_A ^ 64 := pow_le_pow_left₀ hCA_pos.le (le_max_left _ _) 64
        have hpos_qr : (0 : ℝ) < (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 186) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 128)
        have h1 : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66)) <
            (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
          have hr_exp : (r : ℝ) ^ 128 * (r : ℝ) ^ (188 * er - 66) =
              (r : ℝ) ^ ((2 * 32 - 2) * (2 * er + 1) + 2 * 32 * er) := by
            rw [← pow_add]; congr 1; omega
          have hL : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (P_rest ^ 62 * (r : ℝ) ^ (188 * er - 66)) =
              (q₀ : ℝ) ^ ((2 * 32 - 2) * (2 + 1)) * P_rest ^ (2 * 32 - 2) *
                (r : ℝ) ^ ((2 * 32 - 2) * (2 * er + 1) + 2 * 32 * er) := by
            rw [← hr_exp, show (2 * 32 - 2) * (2 + 1) = 186 by decide, show 2 * 32 - 2 = 62 by decide]
            generalize (q₀ : ℝ) ^ 186 = Q; generalize (r : ℝ) ^ 128 = R1; generalize P_rest ^ 62 = Pr
            generalize (r : ℝ) ^ (188 * er - 66) = R2; ring
          have hR : C_A ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 + 6)) *
                (r : ℝ) ^ (4 * 32) ≤
              (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            rw [show 2 * 32 = 64 by decide, show 4 * 32 = 128 by decide, show 32 * (2 + 6) = 256 by decide]
            have hq256 : (q₀ : ℝ) ^ 186 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 256 := by rw [← pow_add]
            have hsw : (q₀ : ℝ) ^ 186 * (r : ℝ) ^ 128 * (M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                M_A ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 256 * (r : ℝ) ^ 128 := by
              rw [← hq256]
              generalize (q₀ : ℝ) ^ 186 = Q1; generalize (q₀ : ℝ) ^ 70 = Q2
              generalize (r : ℝ) ^ 128 = Rr; generalize M_A ^ 64 = Ma; generalize (R' : ℝ) ^ 128 = R'r; ring
            rw [hsw]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC64 (by positivity)) (by positivity)) (by positivity)
          have hraw' : (q₀ : ℝ) ^ ((2 * 32 - 2) * (2 + 1)) * P_rest ^ (2 * 32 - 2) *
              (r : ℝ) ^ ((2 * 32 - 2) * (2 * er + 1) + 2 * 32 * er) <
              C_A ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 + 6)) * (r : ℝ) ^ (4 * 32) := by
            simpa only [q₀, R', P_rest, e, er] using hraw
          rw [hL]; exact lt_of_lt_of_le hraw' hR
        exact lt_of_mul_lt_mul_left h1 hpos_qr.le
      have hq0_lt : (q₀ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 hr_p hq0_dvd
      have hR_le : (R' : ℝ) ^ 7 * (R' : ℝ) ^ 128 ≤ P_rest ^ 62 := by
        rw [← pow_add]; dsimp only [R', P_rest]; push_cast
        rw [← Finset.prod_pow, ← Finset.prod_pow]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
      have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
      have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 11 * M_A ^ 10 := by
        rw [hrad_r]
        exact g1_casA_rad_e1 (Nat.cast_pos.mpr hq₀_p.pos) (Nat.cast_pos.mpr hR'_pos)
          (Nat.one_le_cast.mpr hr_p.one_le) hMA1 hEqA her_ge2 hq0_lt hR_le
      have hnA := hBA n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))
      exact lt_of_lt_of_le hnA (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hno_extra : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          ¬ (q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun r hrm hrnd hd ↦ hEx ⟨r, hrm, hrnd, hd⟩
      have hraw := hmasterB n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB
      have he0' : P.m.factorization (q i₀) = 1 := he0
      have hg1' : eulerGeneratorCofactor P (q i₀) = 1 := hg1
      have hEqB : P_rest ^ 62 < M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70 := by
        dsimp only at hraw
        simp only [he0', hg1', Nat.cast_one, one_pow, mul_one] at hraw
        have hC64 : C_B ^ 64 ≤ M_B ^ 64 := pow_le_pow_left₀ hCB_pos.le (le_max_left _ _) 64
        have hpos_q : (0 : ℝ) < (q₀ : ℝ) ^ 186 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 186
        have h1 : (q₀ : ℝ) ^ 186 * P_rest ^ 62 <
            (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
          have hL : (q₀ : ℝ) ^ 186 * P_rest ^ 62 =
              (q₀ : ℝ) ^ ((2 * 32 - 2) * (2 + 1)) * P_rest ^ (2 * 32 - 2) := rfl
          have hR : C_B ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 + 6)) ≤
              (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) := by
            rw [show 2 * 32 = 64 by decide, show 4 * 32 = 128 by decide, show 32 * (2 + 6) = 256 by decide]
            have hq256 : (q₀ : ℝ) ^ 186 * (q₀ : ℝ) ^ 70 = (q₀ : ℝ) ^ 256 := by rw [← pow_add]
            have hsw : (q₀ : ℝ) ^ 186 * (M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 70) =
                M_B ^ 64 * (R' : ℝ) ^ 128 * (q₀ : ℝ) ^ 256 := by
              rw [← hq256]
              generalize (q₀ : ℝ) ^ 186 = Q1; generalize (q₀ : ℝ) ^ 70 = Q2
              generalize M_B ^ 64 = Mb; generalize (R' : ℝ) ^ 128 = R'r; ring
            rw [hsw]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC64 (by positivity)) (by positivity)
          have hraw' : (q₀ : ℝ) ^ ((2 * 32 - 2) * (2 + 1)) * P_rest ^ (2 * 32 - 2) <
              C_B ^ (2 * 32) * (R' : ℝ) ^ (4 * 32) * (q₀ : ℝ) ^ (32 * (2 + 6)) := by
            simpa only [q₀, R', P_rest, e] using hraw
          rw [hL]; exact lt_of_lt_of_le hraw' hR
        exact lt_of_mul_lt_mul_left h1 hpos_q.le
      have h80_138 := e0_one_g1_casB_bounds_e1 hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1
        hno_extra hge2_of_dvd
      have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
      have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M_B ^ 7 := by
        rw [hrad_r]
        exact g1_casB_rad_e1 (Nat.cast_pos.mpr hq₀_p.pos) (Nat.cast_pos.mpr hR'_pos)
          hMB1 hEqB h80_138
      have hnB := hBB n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))
      exact lt_of_lt_of_le hnB (le_trans (le_max_right _ _) (le_max_left _ _))

/-- 9. Enveloppe uniforme `ω(d) ≤ K_d ∧ e₀ = 1 ∧ g = 1` sous `JointRadicalBoundStmt` seul. -/
theorem lock_c_bounded_omega_d_e0_one_g1_uniform_bound
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ) (B_J : ℕ),
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ)
        (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d →
        Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_J := by
  classical
  let Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose
  let Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose
  let B_fn : ℕ → ℕ :=
    fun k ↦ (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have hspec : ∀ k, Poly_B k ≠ 0 ∧ Poly_A k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        n < B_fn k := fun k ↦
    (lock_c_any_k_e0_one_g1_complete_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
  set B_J : ℕ := (Finset.range (K_d + 1)).sup B_fn
  refine ⟨Poly_B, Poly_A, B_J, fun k ↦ (hspec k).1, fun k ↦ (hspec k).2.1,
    fun n ho hp P k q i₀ hα1 hk hq_inj hq_img hp_dvd he0 hg1 hneB hneA ↦ ?_⟩
  have hlt := (hspec k).2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1 hneB hneA
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega)))

/-! ### Bloc 3 : Percée `T17-D` — Cas A COMPLET (`e₀ = 1`, tout `k ≥ 1`, tout `g ≥ 1`, `N = 96`) -/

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

/-- **Percée `T17-D` — Cas A COMPLET pour `e₀ = 1` (TOUT `k ≥ 1`, TOUT `g ≥ 1`, TOUS `e_j, e_r ≥ 1`, `N = 96`)** :
10/10 sous-cas (`A.1`, `A.2a`, `A.2b`, `A.3a`, `A.3b`, `A.3c1`, `A.3c2`, `A.3c3i`, `A.3c3ii`, `A.3c3iii`)
fermés en UN SEUL théorème avec borne unifiée `(radical P.index : ℝ) < 2 ^ 52 * M ^ 22 ∧ n < B_fin` ! -/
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

/-! ### Bloc 4 : Percées `T17-C` (exposants élevés dans `J`) & `T17-A2` (`g ≤ G₀`, incl. `g = 3`) -/

private theorem sigma_prime_dvd_index_e1 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    {q₀ qj : ℕ} (hq₀_m : q₀ ∈ P.m.primeFactors) (hqj_m : qj ∈ P.m.primeFactors) (hne : qj ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (qj ^ (2 * P.m.factorization qj)) ∣ P.index := by
  have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    rw [hm2]; exact sigma_prod_prime_pows_e1 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
  obtain ⟨g0, hg0⟩ := hp_dvd
  have hd_eq : P.index = g0 * ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ hq₀_m, hg0]; ring)
  rw [hd_eq]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, hqj_m⟩)) _

/-- 11. Borne par-composante `Eq_j` (`(q j)^((2 e_j - 1)*N - 2) < K(1/N)^N * q₀^(N+1) * (R' / q_j)^(N+1)`). -/
theorem alpha_one_per_component_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    {n q₀ qj ej R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hej : 1 ≤ ej) (hR'_pos : 0 < R')
    (hσ_dvd : σ 1 (qj ^ (2 * ej)) ∣ P.index)
    (hrad_d : radical P.index = q₀ * R') (hqj_dvd_R' : qj ∣ R') :
    (qj : ℝ) ^ ((2 * ej - 1) * N - 2) <
      K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ (N + 1) * ((R' / qj : ℕ) : ℝ) ^ (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / (N : ℝ)) (by positivity)
  set R_o : ℕ := R' / qj
  have hRo_mul : qj * R_o = R' := Nat.mul_div_cancel' hqj_dvd_R'
  have hRo_pos : 0 < R_o := Nat.div_pos (Nat.le_of_dvd hR'_pos hqj_dvd_R') hqj_p.pos
  have heq : 1 + (qj - 1) * σ 1 (qj ^ (2 * ej)) = qj ^ (2 * ej + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hqj_p (2 * ej)
  have hqj2 : 2 ≤ qj := hqj_p.two_le
  have habc := hABC_ineq 1 ((qj - 1) * σ 1 (qj ^ (2 * ej))) (qj ^ (2 * ej + 1))
    Nat.zero_lt_one (Nat.mul_pos (by omega) (sigma_pp_pos_e1 hqj_p _)) heq (Nat.coprime_one_left _)
  set Rb : ℕ := (qj - 1) * qj * q₀ * R_o
  have hRb_pos : 0 < Rb := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hqj_p.pos) hq₀_p.pos) hRo_pos
  have hrad_le : radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) ≤ Rb := by
    refine radical_le_of_prime_dvd_e1 hRb_pos fun r hr hrd ↦ ?_
    rw [one_mul] at hrd
    rcases hr.dvd_mul.mp hrd with hrb | hrc
    · rcases hr.dvd_mul.mp hrb with hr1 | hrσ
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 qj) q₀) R_o
      · have hrd_d : r ∣ P.index := dvd_trans hrσ hσ_dvd
        have hrrad : r ∣ q₀ * R' := hrad_d ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
          (Nat.mem_primeFactors.mpr ⟨hr, hrd_d, (index_pos_e1 P).ne'⟩)
        rw [← hRo_mul] at hrrad
        rcases hr.dvd_mul.mp hrrad with hrq0 | hrjRo
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq0 _) R_o
        · rcases hr.dvd_mul.mp hrjRo with hrj | hrRo
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrj _) q₀) R_o
          · exact dvd_mul_of_dvd_right hrRo _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrc) _) q₀) R_o
  have hRb_lt : Rb < qj ^ 2 * q₀ * R_o := by
    dsimp only [Rb]
    have h1 : (qj - 1) * qj < qj ^ 2 := by
      have ha : qj - 1 < qj := by omega
      calc (qj - 1) * qj < qj * qj := Nat.mul_lt_mul_of_pos_right ha hqj_p.pos
        _ = qj ^ 2 := by ring
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 hq₀_p.pos) hRo_pos
  have hc_lt : (qj : ℝ) ^ (2 * ej + 1) <
      K (1 / (N : ℝ)) * ((qj : ℝ) ^ 2 * (q₀ : ℝ) * (R_o : ℝ)) ^ (1 + 1 / (N : ℝ)) := by
    have h1 : (radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) : ℝ) ≤
        ((qj : ℝ) ^ 2 * (q₀ : ℝ) * (R_o : ℝ)) := by
      have : radical (1 * ((qj - 1) * σ 1 (qj ^ (2 * ej))) * qj ^ (2 * ej + 1)) ≤ qj ^ 2 * q₀ * R_o :=
        le_trans hrad_le hRb_lt.le
      exact_mod_cast this
    have h2 := lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)) hK_pos.le)
    simpa only [Nat.cast_pow] using h2
  have hN_pow := pow_lt_pow_left₀ hc_lt (by positivity) (by omega : N ≠ 0)
  rw [← pow_mul, mul_pow, ← Real.rpow_natCast (_ ^ _) N, ← Real.rpow_mul (by positivity)] at hN_pow
  have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hN_pos.ne']
  rw [hexp, Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul] at hN_pow
  have hpos : (0 : ℝ) < (qj : ℝ) ^ (2 * (N + 1)) := pow_pos (Nat.cast_pos.mpr hqj_p.pos) _
  have hexp_le : ((2 * ej - 1) * N - 2) + 2 * (N + 1) ≤ (2 * ej + 1) * N := by
    have h1 : (2 * ej - 1) * N + 2 * N = (2 * ej + 1) * N := by
      zify [show 1 ≤ 2 * ej by omega]; ring
    have h3 : 2 ≤ (2 * ej - 1) * N := by
      have : 1 ≤ 2 * ej - 1 := by omega
      calc
        2 = 1 * 2 := by decide
        _ ≤ (2 * ej - 1) * N := Nat.mul_le_mul this hN
    omega
  have hle_lhs : (qj : ℝ) ^ ((2 * ej - 1) * N - 2) * (qj : ℝ) ^ (2 * (N + 1)) ≤
      (qj : ℝ) ^ ((2 * ej + 1) * N) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hqj_p.one_le) hexp_le
  have hcomb := lt_of_le_of_lt hle_lhs hN_pow
  have hrew : K (1 / (N : ℝ)) ^ N * ((qj : ℝ) ^ (2 * (N + 1)) * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) =
      (K (1 / (N : ℝ)) ^ N * (q₀ : ℝ) ^ (N + 1) * (R_o : ℝ) ^ (N + 1)) * (qj : ℝ) ^ (2 * (N + 1)) := by
    generalize K (1 / (N : ℝ)) ^ N = A; generalize (qj : ℝ) ^ (2 * (N + 1)) = B
    generalize (q₀ : ℝ) ^ (N + 1) = C; generalize (R_o : ℝ) ^ (N + 1) = D; ring
  rw [hrew] at hcomb
  exact lt_of_mul_lt_mul_right hcomb hpos.le

private theorem star_comb_e0_one_e1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 1 ≤ N)
    {n k : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k)
    (hα1 : P.α = 1) (hq_inj : Function.Injective q)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (he0 : P.m.factorization (q i₀) = 1)
    {C M : ℝ} (hC_pos : 0 < C) (hM1 : 1 ≤ M) (hCM : C ≤ M) (hKM : K (1 / (N : ℝ)) ≤ M)
    (hEq2_raw : (q i₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) *
        (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ (2 * N - 2) <
      C ^ (2 * N) * (eulerGeneratorCofactor P (q i₀) : ℝ) ^ N *
        ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ (4 * N) * (q i₀ : ℝ) ^ (N * (2 * 1 + 6))) :
    (∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)) ^ (2 * N - 2) <
      M ^ (3 * N) * ((∏ j ∈ Finset.univ.erase i₀, q j : ℕ) : ℝ) ^ (5 * N + 1) * (q i₀ : ℝ) ^ (3 * N + 10) := by
  set q₀ := q i₀
  set g := eulerGeneratorCofactor P q₀
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * P.m.factorization (q j) + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hm_n : P.m ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m i₀)) hm_n)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ ∣ R' := fun ℓ hℓ hℓg ↦ by
    have hℓ_d : ℓ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ, dvd_trans hℓg hg_dvd_d, (index_pos_e1 P).ne'⟩
    have hℓ_rad : ℓ ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_d
    have hℓ_ne : ℓ ≠ q₀ := fun heq ↦ hℓ.not_dvd_one
      (by rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hℓg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hℓ hq₀_p).mpr hℓ_ne).dvd_of_dvd_mul_left hℓ_rad
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hEq2 : P_rest ^ (2 * N - 2) < C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6) := by
    have hq_exp : (2 * N - 2) * (2 * 1 + 1) + (2 * N + 6) = N * (2 * 1 + 6) := by omega
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) :=
      pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _
    have hrew : C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * 1 + 6)) =
        (q₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) *
          (C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6)) := by
      rw [← hq_exp, pow_add]
      generalize C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) = A
      generalize (q₀ : ℝ) ^ ((2 * N - 2) * (2 * 1 + 1)) = Q1
      generalize (q₀ : ℝ) ^ (2 * N + 6) = Q2; ring
    rw [hrew] at hEq2_raw
    exact lt_of_mul_lt_mul_left hEq2_raw hq_pos.le
  have hEq1 : (g : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 4) := by
    have h := alpha_one_eq1_cofactor_abc_bound K hABC N hN P hq₀_p hq₀_ge3 hg_pos hR'_pos hσ_eq_gp hrad_g_dvd
    rw [he0] at h
    have ha : 2 * 1 + N + 2 = N + 4 := by omega
    rwa [ha] at h
  have hCMK : C ^ (2 * N) * K (1 / (N : ℝ)) ^ N ≤ M ^ (3 * N) := by
    calc
      C ^ (2 * N) * K (1 / (N : ℝ)) ^ N ≤ M ^ (2 * N) * M ^ N :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM _) (pow_le_pow_left₀ hK_pos.le hKM _)
          (by positivity) (by positivity)
      _ = M ^ (3 * N) := by rw [← pow_add, show 2 * N + N = 3 * N by omega]
  have h1 := lt_trans hEq2 (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hEq1 (by positivity)) (pow_pos (Nat.cast_pos.mpr hR'_pos) _))
    (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _))
  have hrew : C ^ (2 * N) * (K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 4)) *
      (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6) =
      (C ^ (2 * N) * K (1 / (N : ℝ)) ^ N) * (R' : ℝ) ^ (5 * N + 1) * (q₀ : ℝ) ^ (3 * N + 10) := by
    have hR : (R' : ℝ) ^ (N + 1) * (R' : ℝ) ^ (4 * N) = (R' : ℝ) ^ (5 * N + 1) := by
      rw [← pow_add, show N + 1 + 4 * N = 5 * N + 1 by omega]
    have hq : (q₀ : ℝ) ^ (N + 4) * (q₀ : ℝ) ^ (2 * N + 6) = (q₀ : ℝ) ^ (3 * N + 10) := by
      rw [← pow_add, show N + 4 + (2 * N + 6) = 3 * N + 10 by omega]
    have hassoc : C ^ (2 * N) * (K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N + 4)) *
        (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (2 * N + 6) =
        (C ^ (2 * N) * K (1 / (N : ℝ)) ^ N) * ((R' : ℝ) ^ (N + 1) * (R' : ℝ) ^ (4 * N)) *
          ((q₀ : ℝ) ^ (N + 4) * (q₀ : ℝ) ^ (2 * N + 6)) := by
      generalize C ^ (2 * N) = C1; generalize K (1 / (N : ℝ)) ^ N = K1
      generalize (R' : ℝ) ^ (N + 1) = R1; generalize (R' : ℝ) ^ (4 * N) = R2
      generalize (q₀ : ℝ) ^ (N + 4) = Q1; generalize (q₀ : ℝ) ^ (2 * N + 6) = Q2; ring
    rw [hassoc, hR, hq]
  rw [hrew] at h1
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCMK (by positivity))
    (by positivity))

/-- 12. **Percée `T17-C` (Partie 1) — `|J| = 1, a₁ = 2, 3 ≤ e₁` (TOUT `k ≥ 2, g ≥ 1`, `N = 120`)** :
`e₁ ≥ 4` via `★_comb(120)` (`rad < 2^19 * M^36`) et `e₁ = 3` via `★_comb(120)^2 · Eq₁(120)` (`rad < 2^17 * M^30`) ! -/
theorem lock_c_any_k_e0_one_single_high_exp_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ j₁ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ →
        3 ≤ P.m.factorization (q j₁) →
        (q i₀) ^ 2 ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 19 * M ^ 36 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 120 (by decide)
  set M : ℝ := max (max C (K (1 / 120))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 120) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 19 * M ^ 36))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ hα1 hq_inj hq_img hp_dvd he0 hj1_ne he1_ge3 hq02_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e1 : ℕ := e j₁
  have he1_ge3' : 3 ≤ e1 := he1_ge3
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 238 < M ^ 360 * (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have h := star_comb_e0_one_e1 K hABC 120 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    rw [show 2 * 120 - 2 = 238 by decide, show 3 * 120 = 360 by decide,
      show 5 * 120 + 1 = 601 by decide, show 3 * 120 + 10 = 370 by decide] at h
    exact h
  have hq02_lt : (q₀ : ℝ) ^ 2 < 2 * (q j₁ : ℝ) ^ (2 * e1) := by
    exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (hq_p j₁) hq02_dvd
  have hj1_mem : j₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j₁⟩
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 19 * M ^ 36 := by
    by_cases he1_4 : 4 ≤ e1
    · have hq0_380 : (q₀ : ℝ) ^ 380 < (2 : ℝ) ^ 190 * (q j₁ : ℝ) ^ (380 * e1) := by
        have hp := pow_lt_pow_left₀ hq02_lt (by positivity) (by decide : 190 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, show 2 * 190 = 380 by decide,
          show 2 * e1 * 190 = 380 * e1 by ring] at hp
        exact hp
      have hP_low : (q j₁ : ℝ) ^ (380 * e1) * (R' : ℝ) ^ 611 ≤ P_rest ^ 238 := by
        dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 611) hj1_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 238) hj1_mem,
          ← mul_assoc]
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · rw [← pow_add, ← pow_mul]
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le)
            (by change 380 * e1 + 611 ≤ (2 * e1 + 1) * 238; omega)
        · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le)
            (by have := he_pos j; omega)
      have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 := by
        have hpos : (0 : ℝ) < (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 601) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 370)
        have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) <
            ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := by
          have hs1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) =
              (q₀ : ℝ) ^ 380 * (R' : ℝ) ^ 611 := by
            rw [hrad_r, mul_pow]
            have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 370 = (q₀ : ℝ) ^ 380 := by rw [← pow_add]
            have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 601 = (R' : ℝ) ^ 611 := by rw [← pow_add]
            have hassoc : (q₀ : ℝ) ^ 10 * (R' : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) =
                ((q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 370) * ((R' : ℝ) ^ 10 * (R' : ℝ) ^ 601) := by
              generalize (q₀ : ℝ) ^ 10 = Q1; generalize (q₀ : ℝ) ^ 370 = Q2
              generalize (R' : ℝ) ^ 10 = R1; generalize (R' : ℝ) ^ 601 = R2; ring
            rw [hassoc, hq, hR]
          have hs2 : (q₀ : ℝ) ^ 380 * (R' : ℝ) ^ 611 < (2 : ℝ) ^ 190 * P_rest ^ 238 :=
            lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_380 (pow_pos (Nat.cast_pos.mpr hR'_pos) 611))
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity))
          have hs3 := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ 190)
          have hs4 : (2 : ℝ) ^ 190 * (M ^ 360 * (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) =
              ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show 19 * 10 = 190 by decide, show 36 * 10 = 360 by decide]
            generalize (2 : ℝ) ^ 190 = E2; generalize M ^ 360 = M1
            generalize (R' : ℝ) ^ 601 = R1; generalize (q₀ : ℝ) ^ 370 = Q1; ring
          calc
            (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370)
                = (q₀ : ℝ) ^ 380 * (R' : ℝ) ^ 611 := hs1
            _ < (2 : ℝ) ^ 190 * P_rest ^ 238 := hs2
            _ < (2 : ℝ) ^ 190 * (M ^ 360 * (R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := hs3
            _ = ((2 : ℝ) ^ 19 * M ^ 36) ^ 10 * ((R' : ℝ) ^ 601 * (q₀ : ℝ) ^ 370) := hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
    · have he1_3 : e1 = 3 := by omega
      have hqj_dvd_R' : q j₁ ∣ R' := Finset.dvd_prod_of_mem q hj1_mem
      have hσ_dvd : σ 1 ((q j₁) ^ (2 * e1)) ∣ P.index :=
        sigma_prime_dvd_index_e1 P hα1 (hq_m i₀) (hq_m j₁) (fun h ↦ hj1_ne (hq_inj h)) hp_dvd
      have hEq1_raw := alpha_one_per_component_abc_bound K hABC 120 (by decide) P hq₀_p (hq_p j₁) (by omega)
        hR'_pos hσ_dvd hrad_eq.symm hqj_dvd_R'
      have hEq1 : (q j₁ : ℝ) ^ 719 < M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121 := by
        have hRo_mul : ((q j₁ : ℕ) : ℝ) * ((R' / q j₁ : ℕ) : ℝ) = (R' : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hqj_dvd_R'
        have h1 : (q j₁ : ℝ) ^ 598 < M ^ 120 * (q₀ : ℝ) ^ 121 * ((R' / q j₁ : ℕ) : ℝ) ^ 121 := by
          have he1' : (2 * e1 - 1) * 120 - 2 = 598 := by omega
          rw [he1'] at hEq1_raw
          have hK120 : K (1 / (120 : ℕ)) ^ 120 ≤ M ^ 120 := by
            have hKp : 0 < K (1 / 120) := (hABC (1 / 120) (by norm_num)).1
            exact pow_le_pow_left₀ (by simpa using hKp.le) (by simpa using hKM) 120
          exact lt_of_lt_of_le hEq1_raw (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK120 (by positivity)) (by positivity))
        have hmul := mul_lt_mul_of_pos_left h1 (pow_pos (Nat.cast_pos.mpr (hq_p j₁).pos) 121)
        have hL : (q j₁ : ℝ) ^ 121 * (q j₁ : ℝ) ^ 598 = (q j₁ : ℝ) ^ 719 := by rw [← pow_add]
        have hR : (q j₁ : ℝ) ^ 121 * (M ^ 120 * (q₀ : ℝ) ^ 121 * ((R' / q j₁ : ℕ) : ℝ) ^ 121) =
            M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121 := by
          rw [← hRo_mul, mul_pow]
          generalize (q j₁ : ℝ) ^ 121 = Qj; generalize M ^ 120 = A
          generalize (q₀ : ℝ) ^ 121 = Q0; generalize ((R' / q j₁ : ℕ) : ℝ) ^ 121 = Ro; ring
        rwa [hL, hR] at hmul
      have hcomb2 : P_rest ^ 476 < M ^ 720 * (R' : ℝ) ^ 1202 * (q₀ : ℝ) ^ 740 := by
        have hp := pow_lt_pow_left₀ hcomb (by positivity) (by decide : 2 ≠ 0)
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          show 238 * 2 = 476 by decide, show 360 * 2 = 720 by decide,
          show 601 * 2 = 1202 by decide, show 370 * 2 = 740 by decide] at hp
        exact hp
      have hProd : P_rest ^ 476 * (q j₁ : ℝ) ^ 719 < M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 := by
        have hp := mul_lt_mul'' hcomb2 hEq1 (by positivity) (by positivity)
        have hM : M ^ 720 * M ^ 120 = M ^ 840 := by rw [← pow_add]
        have hR : (R' : ℝ) ^ 1202 * (R' : ℝ) ^ 121 = (R' : ℝ) ^ 1323 := by rw [← pow_add]
        have hq : (q₀ : ℝ) ^ 740 * (q₀ : ℝ) ^ 121 = (q₀ : ℝ) ^ 861 := by rw [← pow_add]
        have hrew : M ^ 720 * (R' : ℝ) ^ 1202 * (q₀ : ℝ) ^ 740 * (M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121) =
            M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 := by
          have hassoc : M ^ 720 * (R' : ℝ) ^ 1202 * (q₀ : ℝ) ^ 740 * (M ^ 120 * (q₀ : ℝ) ^ 121 * (R' : ℝ) ^ 121) =
              (M ^ 720 * M ^ 120) * ((R' : ℝ) ^ 1202 * (R' : ℝ) ^ 121) * ((q₀ : ℝ) ^ 740 * (q₀ : ℝ) ^ 121) := by
            generalize M ^ 720 = M1; generalize M ^ 120 = M2
            generalize (R' : ℝ) ^ 1202 = R1; generalize (R' : ℝ) ^ 121 = R2
            generalize (q₀ : ℝ) ^ 740 = Q1; generalize (q₀ : ℝ) ^ 121 = Q2; ring
          rw [hassoc, hM, hR, hq]
        rwa [hrew] at hp
      have hq0_900 : (q₀ : ℝ) ^ 900 < (2 : ℝ) ^ 450 * (q j₁ : ℝ) ^ 2700 := by
        have hc : (q₀ : ℝ) ^ 2 < 2 * (q j₁ : ℝ) ^ 6 := by
          rw [he1_3, show 2 * 3 = 6 by decide] at hq02_lt; exact hq02_lt
        have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 450 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, show 2 * 450 = 900 by decide,
          show 6 * 450 = 2700 by decide] at hp
        exact hp
      have hP_low : (q j₁ : ℝ) ^ 2700 * (R' : ℝ) ^ 1351 ≤ P_rest ^ 476 * (q j₁ : ℝ) ^ 719 := by
        have hP1 : (q j₁ : ℝ) ^ 1981 * (R' : ℝ) ^ 1351 ≤ P_rest ^ 476 := by
          dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 1351) hj1_mem,
            ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 476) hj1_mem,
            ← mul_assoc]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · rw [← pow_add, ← pow_mul]
            exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le)
              (by change 1981 + 1351 ≤ (2 * e1 + 1) * 476; omega)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le)
              (by have := he_pos j; omega)
        have h2700 : (q j₁ : ℝ) ^ 2700 = (q j₁ : ℝ) ^ 1981 * (q j₁ : ℝ) ^ 719 := by rw [← pow_add]
        have hsw : (q j₁ : ℝ) ^ 1981 * (q j₁ : ℝ) ^ 719 * (R' : ℝ) ^ 1351 =
            ((q j₁ : ℝ) ^ 1981 * (R' : ℝ) ^ 1351) * (q j₁ : ℝ) ^ 719 := by
          generalize (q j₁ : ℝ) ^ 1981 = X1; generalize (q j₁ : ℝ) ^ 719 = X2
          generalize (R' : ℝ) ^ 1351 = Z; ring
        rw [h2700, hsw]
        exact mul_le_mul_of_nonneg_right hP1 (by positivity)
      have h28 : (radical P.index : ℝ) ^ 28 < ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 := by
        have hpos : (0 : ℝ) < (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861 :=
          mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 1323) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 861)
        have hq_le : (q₀ : ℝ) ^ 889 ≤ (q₀ : ℝ) ^ 900 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have h2le : (2 : ℝ) ^ 450 ≤ ((2 : ℝ) ^ 19) ^ 28 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMle : M ^ 840 ≤ (M ^ 36) ^ 28 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
        have hmul : (radical P.index : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) <
            ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by
          have hs1 : (radical P.index : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) =
              (q₀ : ℝ) ^ 889 * (R' : ℝ) ^ 1351 := by
            rw [hrad_r, mul_pow]
            have hq : (q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 861 = (q₀ : ℝ) ^ 889 := by rw [← pow_add]
            have hR : (R' : ℝ) ^ 28 * (R' : ℝ) ^ 1323 = (R' : ℝ) ^ 1351 := by rw [← pow_add]
            have hassoc : (q₀ : ℝ) ^ 28 * (R' : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) =
                ((q₀ : ℝ) ^ 28 * (q₀ : ℝ) ^ 861) * ((R' : ℝ) ^ 28 * (R' : ℝ) ^ 1323) := by
              generalize (q₀ : ℝ) ^ 28 = Q1; generalize (q₀ : ℝ) ^ 861 = Q2
              generalize (R' : ℝ) ^ 28 = R1; generalize (R' : ℝ) ^ 1323 = R2; ring
            rw [hassoc, hq, hR]
          have hs2 : (q₀ : ℝ) ^ 889 * (R' : ℝ) ^ 1351 < (2 : ℝ) ^ 450 * (P_rest ^ 476 * (q j₁ : ℝ) ^ 719) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
              (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_900 (pow_pos (Nat.cast_pos.mpr hR'_pos) 1351))
                (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
          have hs3 := mul_lt_mul_of_pos_left hProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ 450)
          have hs4 : (2 : ℝ) ^ 450 * (M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) ≤
              ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by
            rw [mul_pow]
            have hsw : (2 : ℝ) ^ 450 * (M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) =
                ((2 : ℝ) ^ 450 * M ^ 840) * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := by
              generalize (2 : ℝ) ^ 450 = E2; generalize M ^ 840 = M1
              generalize (R' : ℝ) ^ 1323 = R1; generalize (q₀ : ℝ) ^ 861 = Q1; ring
            rw [hsw]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
          calc
            (radical P.index : ℝ) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861)
                = (q₀ : ℝ) ^ 889 * (R' : ℝ) ^ 1351 := hs1
            _ < (2 : ℝ) ^ 450 * (P_rest ^ 476 * (q j₁ : ℝ) ^ 719) := hs2
            _ < (2 : ℝ) ^ 450 * (M ^ 840 * (R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := hs3
            _ ≤ ((2 : ℝ) ^ 19 * M ^ 36) ^ 28 * ((R' : ℝ) ^ 1323 * (q₀ : ℝ) ^ 861) := hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 28 (by positivity) h28
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

private theorem pair_A_bounds_e1 {e1 : ℕ} (he1 : 2 ≤ e1) :
    let A1 := (3580 * e1 - 2701) / (2 * e1)
    2 * e1 * A1 + 4491 ≤ (2 * e1 + 1) * 1790 ∧
      3578 * e1 - 2700 ≤ 2 * e1 * A1 ∧ A1 ≤ 1790 ∧ 0 < A1 := by
  intro A1
  have hdiv : 2 * e1 * A1 ≤ 3580 * e1 - 2701 := Nat.mul_div_le _ _
  have hmod : 2 * e1 * A1 + (3580 * e1 - 2701) % (2 * e1) = 3580 * e1 - 2701 :=
    Nat.div_add_mod (3580 * e1 - 2701) (2 * e1)
  have hlt : (3580 * e1 - 2701) % (2 * e1) < 2 * e1 := Nat.mod_lt _ (by omega)
  have h1 : 2 * e1 * A1 + 4491 ≤ (2 * e1 + 1) * 1790 := by omega
  have hadd : 3578 * e1 - 2700 + 2 * e1 = (3580 * e1 - 2701) + 1 := by omega
  have hlt2 : 3580 * e1 - 2701 + 1 ≤ 2 * e1 * A1 + 2 * e1 := by
    have h := Nat.add_lt_add_left hlt (2 * e1 * A1)
    rw [hmod] at h
    exact h
  have h2 : 3578 * e1 - 2700 ≤ 2 * e1 * A1 := by
    rw [← hadd] at hlt2
    exact Nat.le_of_add_le_add_right hlt2
  have h3 : A1 ≤ 1790 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq (by ring)))
  have h4 : 0 < A1 := by
    have : 0 < 3578 * e1 - 2700 := by omega
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

private theorem pair_sum_ge_e1 {e1 e2 : ℕ} (he1 : 2 ≤ e1) (he2 : 2 ≤ e2)
    (h14 : 14 * (e1 + e2) ≤ 9 * e1 * e2) :
    2708 ≤ (3580 * e1 - 2701) / (2 * e1) + (3580 * e2 - 2701) / (2 * e2) := by
  set A1 := (3580 * e1 - 2701) / (2 * e1)
  set A2 := (3580 * e2 - 2701) / (2 * e2)
  have hB1 := pair_A_bounds_e1 he1
  have hB2 := pair_A_bounds_e1 he2
  have hA1_ge : (3578 : ℤ) * e1 - 2700 ≤ 2 * e1 * A1 := by
    have h1 := hB1.2.1
    zify [show 2700 ≤ 3578 * e1 by omega] at h1
    exact h1
  have hA2_ge : (3578 : ℤ) * e2 - 2700 ≤ 2 * e2 * A2 := by
    have h2 := hB2.2.1
    zify [show 2700 ≤ 3578 * e2 by omega] at h2
    exact h2
  have hmul : (2 : ℤ) * e1 * e2 * 2708 ≤ 2 * e1 * e2 * (A1 + A2) := by
    have h1 : (3578 : ℤ) * e1 * e2 - 2700 * e2 ≤ 2 * e1 * e2 * A1 := by nlinarith
    have h2 : (3578 : ℤ) * e1 * e2 - 2700 * e1 ≤ 2 * e1 * e2 * A2 := by nlinarith
    have h14z : (14 : ℤ) * (e1 + e2) ≤ 9 * e1 * e2 := by exact_mod_cast h14
    have h3 : (14 : ℤ) * (2700 * (e1 + e2)) ≤ 2700 * (9 * e1 * e2) := by linarith
    linarith
  have hmul_nat : 2 * e1 * e2 * 2708 ≤ 2 * e1 * e2 * (A1 + A2) := by exact_mod_cast hmul
  exact Nat.le_of_mul_le_mul_left hmul_nat (by positivity)

/-- 13. **Percée `T17-C` (Partie 2) — `|J| = 2, a₁ = a₂ = 1, 3 * (e₁ + e₂) < 2 * e₁ * e₂` (TOUT `k ≥ 3, g ≥ 1`, `N = 896`)**. -/
theorem lock_c_any_k_e0_one_pair_high_exp_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ)
        (i₀ j₁ j₂ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) →
        q i₀ ∣ σ 1 ((q j₂) ^ (2 * P.m.factorization (q j₂))) →
        3 * (P.m.factorization (q j₁) + P.m.factorization (q j₂)) <
          2 * P.m.factorization (q j₁) * P.m.factorization (q j₂) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 359 * M ^ 269 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 896 (by decide)
  set M : ℝ := max (max C (K (1 / 896))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 896) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 359 * M ^ 269))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12 hd1 hd2 hpair hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e1 : ℕ := e j₁
  set e2 : ℕ := e j₂
  have hpair' : 3 * (e1 + e2) < 2 * e1 * e2 := hpair
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 1790 < M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0
    rw [he0'] at hraw
    have h := star_comb_e0_one_e1 K hABC 896 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    rw [show 2 * 896 - 2 = 1790 by decide, show 3 * 896 = 2688 by decide,
      show 5 * 896 + 1 = 4481 by decide, show 3 * 896 + 10 = 2698 by decide] at h
    exact h
  have he1_pos : 1 ≤ e1 := he_pos j₁
  have he2_pos : 1 ≤ e2 := he_pos j₂
  have he1_ge2 : 2 ≤ e1 := by nlinarith
  have he2_ge2 : 2 ≤ e2 := by nlinarith
  have h14_pair : 14 * (e1 + e2) ≤ 9 * e1 * e2 := by
    have hcases : (e1 = 2 ∧ 7 ≤ e2) ∨ (e2 = 2 ∧ 7 ≤ e1) ∨
        (e1 = 3 ∧ 4 ≤ e2) ∨ (e2 = 3 ∧ 4 ≤ e1) ∨ (4 ≤ e1 ∧ 4 ≤ e2) := by
      by_cases h1 : e1 = 2
      · left; exact ⟨h1, by nlinarith⟩
      · by_cases h2 : e2 = 2
        · right; left; exact ⟨h2, by nlinarith⟩
        · by_cases h3 : e1 = 3
          · right; right; left; exact ⟨h3, by nlinarith⟩
          · by_cases h4 : e2 = 3
            · right; right; right; left; exact ⟨h4, by nlinarith⟩
            · right; right; right; right; omega
    rcases hcases with ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨h1, h⟩ | ⟨h2, h⟩ | ⟨h1, h2⟩
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
    · nlinarith
  set A1 : ℕ := (3580 * e1 - 2701) / (2 * e1)
  set A2 : ℕ := (3580 * e2 - 2701) / (2 * e2)
  have hB1 := pair_A_bounds_e1 he1_ge2
  have hB2 := pair_A_bounds_e1 he2_ge2
  have hA1_le : 2 * e1 * A1 + 4491 ≤ (2 * e1 + 1) * 1790 := hB1.1
  have hA2_le : 2 * e2 * A2 + 4491 ≤ (2 * e2 + 1) * 1790 := hB2.1
  have hA_sum_ge : 2708 ≤ A1 + A2 := pair_sum_ge_e1 he1_ge2 he2_ge2 h14_pair
  have hA_sum_le : A1 + A2 ≤ 3584 := by have := hB1.2.2.1; have := hB2.2.2.1; omega
  have hA1_pos : 0 < A1 := hB1.2.2.2
  have hA2_pos : 0 < A2 := hB2.2.2.2
  have hq0_1 : (q₀ : ℝ) < 2 * (q j₁ : ℝ) ^ (2 * e1) := by
    exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (hq_p j₁) hd1
  have hq0_2 : (q₀ : ℝ) < 2 * (q j₂ : ℝ) ^ (2 * e2) := by
    exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (hq_p j₂) hd2
  have hq0_prod : (q₀ : ℝ) ^ (A1 + A2) <
      (2 : ℝ) ^ (A1 + A2) * ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2)) := by
    have h1 : (q₀ : ℝ) ^ A1 < (2 : ℝ) ^ A1 * (q j₁ : ℝ) ^ (2 * e1 * A1) := by
      have hp := pow_lt_pow_left₀ hq0_1 (Nat.cast_nonneg _) hA1_pos.ne'
      simpa only [mul_pow, ← pow_mul] using hp
    have h2 : (q₀ : ℝ) ^ A2 < (2 : ℝ) ^ A2 * (q j₂ : ℝ) ^ (2 * e2 * A2) := by
      have hp := pow_lt_pow_left₀ hq0_2 (Nat.cast_nonneg _) hA2_pos.ne'
      simpa only [mul_pow, ← pow_mul] using hp
    rw [pow_add, pow_add]
    have hp := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    rw [mul_mul_mul_comm] at hp
    exact hp
  have hP_low : (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2) * (R' : ℝ) ^ 4491 ≤
      P_rest ^ 1790 := by
    have hj1_mem : j₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ j₁⟩
    have hj2_mem : j₂ ∈ (Finset.univ.erase i₀).erase j₁ :=
      Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj2_ne, Finset.mem_univ j₂⟩⟩
    dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 4491) hj1_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁) (fun j ↦ (q j : ℝ) ^ 4491) hj2_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj1_mem,
      ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j₁)
        (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) hj2_mem]
    have h1 : (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₁ : ℝ) ^ 4491 ≤ ((q j₁ : ℝ) ^ (2 * e1 + 1)) ^ 1790 := by
      rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₁).one_le) hA1_le
    have h2 : (q j₂ : ℝ) ^ (2 * e2 * A2) * (q j₂ : ℝ) ^ 4491 ≤ ((q j₂ : ℝ) ^ (2 * e2 + 1)) ^ 1790 := by
      rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₂).one_le) hA2_le
    have hrest : ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491 ≤
        ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le)
        (by have := he_pos j; omega)
    calc
      (q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₂ : ℝ) ^ (2 * e2 * A2) *
          ((q j₁ : ℝ) ^ 4491 * ((q j₂ : ℝ) ^ 4491 *
            ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491))
          = ((q j₁ : ℝ) ^ (2 * e1 * A1) * (q j₁ : ℝ) ^ 4491) *
              (((q j₂ : ℝ) ^ (2 * e2 * A2) * (q j₂ : ℝ) ^ 4491) *
                ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, (q j : ℝ) ^ 4491) := by
            rw [mul_mul_mul_comm, ← mul_assoc ((q j₂ : ℝ) ^ (2 * e2 * A2))]
      _ ≤ ((q j₁ : ℝ) ^ (2 * e1 + 1)) ^ 1790 *
            (((q j₂ : ℝ) ^ (2 * e2 + 1)) ^ 1790 *
              ∏ j ∈ ((Finset.univ.erase i₀).erase j₁).erase j₂, ((q j : ℝ) ^ (2 * e j + 1)) ^ 1790) :=
          mul_le_mul h1 (mul_le_mul h2 hrest (by positivity) (by positivity)) (by positivity) (by positivity)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 359 * M ^ 269 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have h10 : (radical P.index : ℝ) ^ 10 < ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 := by
      have hpos : (0 : ℝ) < (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698 :=
        mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 4481) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 2698)
      have hq_le : (q₀ : ℝ) ^ 2708 ≤ (q₀ : ℝ) ^ (A1 + A2) :=
        pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) hA_sum_ge
      have h2_le : (2 : ℝ) ^ (A1 + A2) ≤ ((2 : ℝ) ^ 359) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hM_le : M ^ 2688 ≤ (M ^ 269) ^ 10 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      have hmul : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) <
          ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
        have hs1 : (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) =
            (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 := by
          rw [hrad_r, mul_pow]
          have hq : (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ 2698 = (q₀ : ℝ) ^ 2708 := by rw [← pow_add]
          have hR : (R' : ℝ) ^ 10 * (R' : ℝ) ^ 4481 = (R' : ℝ) ^ 4491 := by rw [← pow_add]
          rw [mul_comm ((R' : ℝ) ^ 4481) ((q₀ : ℝ) ^ 2698), mul_mul_mul_comm, hq, hR]
        have hs2 : (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 < (2 : ℝ) ^ (A1 + A2) * P_rest ^ 1790 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
            (lt_of_lt_of_le (mul_lt_mul_of_pos_right hq0_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 4491))
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP_low (by positivity)))
        have hs3 := mul_lt_mul_of_pos_left hcomb (by positivity : (0 : ℝ) < (2 : ℝ) ^ (A1 + A2))
        have hs4 : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) ≤
            ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
          rw [mul_pow]
          have hrew : (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) =
              ((2 : ℝ) ^ (A1 + A2) * M ^ 2688) * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := by
            rw [mul_assoc (M ^ 2688) ((R' : ℝ) ^ 4481) ((q₀ : ℝ) ^ 2698),
              ← mul_assoc ((2 : ℝ) ^ (A1 + A2)) (M ^ 2688) ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698)]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2_le hM_le (by positivity) (by positivity)) (by positivity)
        calc
          (radical P.index : ℝ) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698)
              = (q₀ : ℝ) ^ 2708 * (R' : ℝ) ^ 4491 := hs1
          _ < (2 : ℝ) ^ (A1 + A2) * P_rest ^ 1790 := hs2
          _ < (2 : ℝ) ^ (A1 + A2) * (M ^ 2688 * (R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := hs3
          _ ≤ ((2 : ℝ) ^ 359 * M ^ 269) ^ 10 * ((R' : ℝ) ^ 4481 * (q₀ : ℝ) ^ 2698) := hs4
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

/-- 14. **Percée `T17-C` (Partie 3) — `ω(d) = 3, 2 ≤ e₁, e₂ = 2, a₂ = 2` (`N = 32`, `★_comb · Eq₂⁴`)** :
`(radical P.index : ℝ) < 2 ^ 8 * M ^ 14 ∧ n < B_fin` ! -/
theorem lock_c_omega_three_e0_one_e2_two_a2_two_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ)
        (i₀ j₁ j₂ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        2 ≤ P.m.factorization (q j₁) → P.m.factorization (q j₂) = 2 →
        (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 4) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M ^ 14 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ 3 32 (by decide)
  set M : ℝ := max (max C (K (1 / 32))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 32) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 8 * M ^ 14))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12 he1_ge2 he2_eq2 hq02_dvd hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ := q i₀; set q₁ := q j₁; set q₂ := q j₂; set e1 := e j₁
  have he1_ge2' : 2 ≤ e1 := he1_ge2
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀; have hq₁_p : q₁.Prime := hq_p j₁; have hq₂_p : q₂.Prime := hq_p j₂
  have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR'_eq : R' = q₁ * q₂ := by dsimp only [R']; rw [herase, Finset.prod_pair hj12]
  have hPrest_eq : P_rest = (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ 5 := by
    dsimp only [P_rest]; rw [herase, Finset.prod_pair hj12]
    change (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ (2 * e j₂ + 1) = _
    have : e j₂ = 2 := he2_eq2; rw [this]
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
    rw [hR'_eq] at hrad_eq; exact_mod_cast hrad_eq.symm
  have hraw := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hraw
  have hcomb : P_rest ^ 62 < M ^ 96 * (R' : ℝ) ^ 161 * (q₀ : ℝ) ^ 106 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have h := star_comb_e0_one_e1 K hABC 32 (by decide) hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0
      hC_pos hM1 hCM (by simpa using hKM) hraw
    rw [show 2 * 32 - 2 = 62 by decide, show 3 * 32 = 96 by decide,
      show 5 * 32 + 1 = 161 by decide, show 3 * 32 + 10 = 106 by decide] at h
    exact h
  have hσ2_dvd : σ 1 (q₂ ^ (2 * 2)) ∣ P.index := by
    have h := sigma_prime_dvd_index_e1 P hα1 (hq_m i₀) (hq_m j₂) (fun h ↦ hj2_ne (hq_inj h)) hp_dvd
    rw [he2_eq2] at h; exact h
  have hEq2_raw := alpha_one_per_component_abc_bound K hABC 32 (by decide) P hq₀_p hq₂_p (by decide)
    hR'_pos hσ2_dvd hrad_eq.symm (by rw [hR'_eq]; exact dvd_mul_left q₂ q₁)
  have hEq2 : (q₂ : ℝ) ^ 94 < M ^ 32 * (q₀ : ℝ) ^ 33 * (q₁ : ℝ) ^ 33 := by
    have hdiv : R' / q₂ = q₁ := by rw [hR'_eq]; exact Nat.mul_div_cancel q₁ hq₂_p.pos
    rw [hdiv] at hEq2_raw
    have hK32 : K (1 / (32 : ℕ)) ^ 32 ≤ M ^ 32 := by
      have hKp : 0 < K (1 / 32) := (hABC (1 / 32) (by norm_num)).1
      exact pow_le_pow_left₀ (by simpa using hKp.le) (by simpa using hKM) 32
    rw [show (2 * 2 - 1) * 32 - 2 = 94 by decide] at hEq2_raw
    exact lt_of_lt_of_le hEq2_raw
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK32 (by positivity)) (by positivity))
  have hEq2_4 : (q₂ : ℝ) ^ 376 < M ^ 128 * (q₀ : ℝ) ^ 132 * (q₁ : ℝ) ^ 132 := by
    have hp := pow_lt_pow_left₀ hEq2 (by positivity) (by decide : 4 ≠ 0)
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 94 * 4 = 376 by decide, show 32 * 4 = 128 by decide,
      show 33 * 4 = 132 by decide] at hp
    exact hp
  have hcomb_exp : (q₁ : ℝ) ^ (124 * e1 - 99) * (q₂ : ℝ) ^ 149 < M ^ 96 * (q₀ : ℝ) ^ 106 := by
    have hRcast : (R' : ℝ) ^ 161 = (q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161 := by
      rw [hR'_eq]; push_cast; rw [mul_pow]
    rw [hPrest_eq, mul_pow, ← pow_mul, ← pow_mul, hRcast] at hcomb
    have hpos : (0 : ℝ) < (q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 161) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 161)
    have hL : (q₁ : ℝ) ^ ((2 * e1 + 1) * 62) * (q₂ : ℝ) ^ (5 * 62) =
        ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * ((q₁ : ℝ) ^ (124 * e1 - 99) * (q₂ : ℝ) ^ 149) := by
      have ha : (q₁ : ℝ) ^ 161 * (q₁ : ℝ) ^ (124 * e1 - 99) = (q₁ : ℝ) ^ ((2 * e1 + 1) * 62) := by
        rw [← pow_add, show 161 + (124 * e1 - 99) = (2 * e1 + 1) * 62 by omega]
      have hb : (q₂ : ℝ) ^ 161 * (q₂ : ℝ) ^ 149 = (q₂ : ℝ) ^ (5 * 62) := by rw [← pow_add]
      rw [← ha, ← hb, mul_mul_mul_comm]
    have hR : M ^ 96 * ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * (q₀ : ℝ) ^ 106 =
        ((q₁ : ℝ) ^ 161 * (q₂ : ℝ) ^ 161) * (M ^ 96 * (q₀ : ℝ) ^ 106) := by
      rw [mul_comm (M ^ 96), mul_assoc]
    rw [hL, hR] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hpos.le
  have hProd : (q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525 < M ^ 224 * (q₀ : ℝ) ^ 238 := by
    have hq1_le : (q₁ : ℝ) ^ 149 ≤ (q₁ : ℝ) ^ (124 * e1 - 99) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
    have hc1 : (q₁ : ℝ) ^ 149 * (q₂ : ℝ) ^ 149 < M ^ 96 * (q₀ : ℝ) ^ 106 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq1_le (by positivity)) hcomb_exp
    have hp := mul_lt_mul'' hc1 hEq2_4 (by positivity) (by positivity)
    have hpos : (0 : ℝ) < (q₁ : ℝ) ^ 132 := pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 132
    have hL : (q₁ : ℝ) ^ 149 * (q₂ : ℝ) ^ 149 * (q₂ : ℝ) ^ 376 =
        (q₁ : ℝ) ^ 132 * ((q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525) := by
      have ha : (q₁ : ℝ) ^ 132 * (q₁ : ℝ) ^ 17 = (q₁ : ℝ) ^ 149 := by rw [← pow_add]
      have hb : (q₂ : ℝ) ^ 149 * (q₂ : ℝ) ^ 376 = (q₂ : ℝ) ^ 525 := by rw [← pow_add]
      rw [← ha, ← hb, mul_assoc ((q₁ : ℝ) ^ 132 * (q₁ : ℝ) ^ 17), mul_assoc ((q₁ : ℝ) ^ 132)]
    have hR : M ^ 96 * (q₀ : ℝ) ^ 106 * (M ^ 128 * (q₀ : ℝ) ^ 132 * (q₁ : ℝ) ^ 132) =
        (q₁ : ℝ) ^ 132 * (M ^ 224 * (q₀ : ℝ) ^ 238) := by
      have hM : M ^ 96 * M ^ 128 = M ^ 224 := by rw [← pow_add]
      have hq : (q₀ : ℝ) ^ 106 * (q₀ : ℝ) ^ 132 = (q₀ : ℝ) ^ 238 := by rw [← pow_add]
      rw [← hM, ← hq, mul_comm _ ((q₁ : ℝ) ^ 132), ← mul_assoc (M ^ 96 * (q₀ : ℝ) ^ 106),
        mul_comm (M ^ 96 * (q₀ : ℝ) ^ 106), mul_assoc ((q₁ : ℝ) ^ 132), mul_mul_mul_comm]
    rw [hL, hR] at hp
    exact lt_of_mul_lt_mul_left hp hpos.le
  have hq0_254 : (q₀ : ℝ) ^ 254 < (2 : ℝ) ^ 127 * (q₂ : ℝ) ^ 508 := by
    have h1 : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 4 := by
      exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (ej := 2) hq₂_p hq02_dvd
    have hp := pow_lt_pow_left₀ h1 (by positivity) (by decide : 127 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul, show 2 * 127 = 254 by decide,
      show 4 * 127 = 508 by decide] at hp
    exact hp
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 8 * M ^ 14 := by
    have h16 : (radical P.index : ℝ) ^ 16 < ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 := by
      have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 238 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 238
      have hmul : (radical P.index : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 <
          ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 * (q₀ : ℝ) ^ 238 := by
        have hs1 : (radical P.index : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 =
            (q₀ : ℝ) ^ 254 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) := by
          rw [hrad_r, mul_pow, mul_pow]
          have hq : (q₀ : ℝ) ^ 16 * (q₀ : ℝ) ^ 238 = (q₀ : ℝ) ^ 254 := by rw [← pow_add]
          rw [← hq, mul_assoc ((q₀ : ℝ) ^ 16), mul_comm ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16),
            ← mul_assoc ((q₀ : ℝ) ^ 16)]
        have hs2 : (q₀ : ℝ) ^ 254 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) <
            (2 : ℝ) ^ 127 * ((q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525) := by
          have h1 := mul_lt_mul_of_pos_right hq0_254
            (mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 16) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 16))
          have hq1 : (q₁ : ℝ) ^ 16 ≤ (q₁ : ℝ) ^ 17 :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
          have hq2 : (q₂ : ℝ) ^ 524 ≤ (q₂ : ℝ) ^ 525 :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
          have hrew : (2 : ℝ) ^ 127 * (q₂ : ℝ) ^ 508 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) =
              (2 : ℝ) ^ 127 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 524) := by
            have hb : (q₂ : ℝ) ^ 508 * (q₂ : ℝ) ^ 16 = (q₂ : ℝ) ^ 524 := by rw [← pow_add]
            rw [mul_assoc ((2 : ℝ) ^ 127), mul_comm ((q₂ : ℝ) ^ 508), mul_assoc ((q₁ : ℝ) ^ 16),
              mul_comm ((q₂ : ℝ) ^ 16) ((q₂ : ℝ) ^ 508), hb]
          rw [hrew] at h1
          exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left
            (mul_le_mul hq1 hq2 (by positivity) (by positivity)) (by positivity))
        have hs3 := mul_lt_mul_of_pos_left hProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ 127)
        have h2le : (2 : ℝ) ^ 127 ≤ ((2 : ℝ) ^ 8) ^ 16 := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hMeq : M ^ 224 = (M ^ 14) ^ 16 := by rw [← pow_mul]
        have hs4 : (2 : ℝ) ^ 127 * (M ^ 224 * (q₀ : ℝ) ^ 238) ≤
            ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 * (q₀ : ℝ) ^ 238 := by
          rw [mul_pow, ← hMeq]
          have hrew : (2 : ℝ) ^ 127 * (M ^ 224 * (q₀ : ℝ) ^ 238) =
              ((2 : ℝ) ^ 127 * M ^ 224) * (q₀ : ℝ) ^ 238 := by simp only [mul_assoc]
          rw [hrew]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
        calc
          (radical P.index : ℝ) ^ 16 * (q₀ : ℝ) ^ 238
              = (q₀ : ℝ) ^ 254 * ((q₁ : ℝ) ^ 16 * (q₂ : ℝ) ^ 16) := hs1
          _ < (2 : ℝ) ^ 127 * ((q₁ : ℝ) ^ 17 * (q₂ : ℝ) ^ 525) := hs2
          _ < (2 : ℝ) ^ 127 * (M ^ 224 * (q₀ : ℝ) ^ 238) := hs3
          _ ≤ ((2 : ℝ) ^ 8 * M ^ 14) ^ 16 * (q₀ : ℝ) ^ 238 := hs4
      exact lt_of_mul_lt_mul_right hmul hpos.le
    exact lt_of_pow_lt_pow_left₀ 16 (by positivity) h16
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

private theorem rad_lt_G_bound_e1 {q₀ R' D e2 eG : ℕ} {G₁ M : ℝ}
    (hG1 : 1 ≤ G₁) (hM1 : 1 ≤ M)
    (he2 : e2 ≤ 69 * D) (heG : eG ≤ 33 * D) (h120 : 120 ≤ 40 * D)
    (hpow : ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40 := by
  have h2le : (2 : ℝ) ^ e2 ≤ ((2 : ℝ) ^ 69) ^ D := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) he2
  have hGle : G₁ ^ eG ≤ (G₁ ^ 33) ^ D := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hG1 heG
  have hMle : M ^ 120 ≤ (M ^ 40) ^ D := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hM1 h120
  have hltD : ((q₀ : ℝ) * (R' : ℝ)) ^ D < ((2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40) ^ D := by
    calc
      ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120 := hpow
      _ ≤ ((2 : ℝ) ^ 69) ^ D * (G₁ ^ 33) ^ D * (M ^ 40) ^ D :=
          mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ 69 * G₁ ^ 33 * M ^ 40) ^ D := by rw [mul_pow, mul_pow]
  exact lt_of_pow_lt_pow_left₀ D (by positivity) hltD

private theorem cancel_rad_G_e1 {q₀ R' D e2 eG : ℕ} {G₁ M : ℝ}
    (hq₀ : 0 < q₀) (hR' : 0 < R')
    (hlt : (q₀ : ℝ) ^ (126 + D) * (R' : ℝ) ^ (240 + D) <
      (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    ((q₀ : ℝ) * (R' : ℝ)) ^ D < (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120 := by
  have hpos : (0 : ℝ) < (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hR') 240) (pow_pos (Nat.cast_pos.mpr hq₀) 126)
  have hL : ((q₀ : ℝ) * (R' : ℝ)) ^ D * ((R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (q₀ : ℝ) ^ (126 + D) * (R' : ℝ) ^ (240 + D) := by
    rw [mul_pow, pow_add, pow_add, mul_comm ((R' : ℝ) ^ 240), mul_mul_mul_comm,
      mul_comm ((q₀ : ℝ) ^ D), mul_comm ((R' : ℝ) ^ D)]
  have hR : ((2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120) * ((R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ e2 * G₁ ^ eG * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by simp only [mul_assoc]
  exact lt_of_mul_lt_mul_right (by rwa [hL, hR]) hpos.le

private theorem rpow_split1_G_e1 {k : ℕ} (q : Fin k → ℕ) (e : Fin k → ℕ) (i₀ j : Fin k)
    (hq_p : ∀ i, (q i).Prime) (he_pos : ∀ i, 1 ≤ e i)
    (hj : j ≠ i₀) (a D : ℕ) (hD : D ≤ 114) (ha : a + 240 + D ≤ 118 * (2 * e j + 1)) :
    (q j : ℝ) ^ a * ((∏ x ∈ Finset.univ.erase i₀, q x : ℕ) : ℝ) ^ (240 + D) ≤
      (∏ x ∈ Finset.univ.erase i₀, (q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
  have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (240 + D)) hjm,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hjm,
    ← mul_assoc]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
  · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le)
      (by have := he_pos x; omega)

private theorem rpow_split2_G_e1 {k : ℕ} (q : Fin k → ℕ) (e : Fin k → ℕ) (i₀ j l : Fin k)
    (hq_p : ∀ i, (q i).Prime) (he_pos : ∀ i, 1 ≤ e i)
    (hj : j ≠ i₀) (hl : l ≠ i₀) (hjl : j ≠ l) (aj al D : ℕ) (hD : D ≤ 114)
    (haj : aj + 240 + D ≤ 118 * (2 * e j + 1))
    (hal : al + 240 + D ≤ 118 * (2 * e l + 1)) :
    (q j : ℝ) ^ aj * (q l : ℝ) ^ al *
        ((∏ x ∈ Finset.univ.erase i₀, q x : ℕ) : ℝ) ^ (240 + D) ≤
      (∏ x ∈ Finset.univ.erase i₀, (q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
  have hjm : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hlm : l ∈ (Finset.univ.erase i₀).erase j :=
    Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩⟩
  push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ (240 + D)) hjm,
    ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j) (fun x ↦ (q x : ℝ) ^ (240 + D)) hlm,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hjm,
    ← Finset.mul_prod_erase ((Finset.univ.erase i₀).erase j)
      (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hlm]
  have hj_le : (q j : ℝ) ^ aj * (q j : ℝ) ^ (240 + D) ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by omega)
  have hl_le : (q l : ℝ) ^ al * (q l : ℝ) ^ (240 + D) ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 := by
    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p l).one_le) (by omega)
  have hrest : ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D) ≤
      ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
    rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le)
      (by have := he_pos x; omega)
  calc
    (q j : ℝ) ^ aj * (q l : ℝ) ^ al *
        ((q j : ℝ) ^ (240 + D) * ((q l : ℝ) ^ (240 + D) *
          ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D)))
        = ((q j : ℝ) ^ aj * (q j : ℝ) ^ (240 + D)) *
            (((q l : ℝ) ^ al * (q l : ℝ) ^ (240 + D)) *
              ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, (q x : ℝ) ^ (240 + D)) := by
          rw [mul_mul_mul_comm, ← mul_assoc ((q l : ℝ) ^ al)]
    _ ≤ ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 *
          (((q l : ℝ) ^ (2 * e l + 1)) ^ 118 *
            ∏ x ∈ ((Finset.univ.erase i₀).erase j).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) :=
        mul_le_mul hj_le (mul_le_mul hl_le hrest (by positivity) (by positivity))
          (by positivity) (by positivity)

private theorem casB_G_B0 {q₀ qj g G₁ R' : ℕ} {P_rest M : ℝ}
    (hqj_p : qj.Prime) (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hg_pos : 0 < g) (hg_le_G1 : g ≤ G₁) (hqjg : qj ∣ g) (hq0_dvd_j : q₀ ∣ σ 1 (qj ^ 2))
    (hR_le : (R' : ℝ) ^ 354 ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hq0_lt_G : q₀ < 2 * G₁ ^ 2 := by
    have h1 : q₀ < 2 * qj ^ 2 :=
      dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hqj_p (by simpa only [mul_one] using hq0_dvd_j)
    have h2 : qj ≤ G₁ := le_trans (Nat.le_of_dvd hg_pos hqjg) hg_le_G1
    calc
      q₀ < 2 * qj ^ 2 := h1
      _ ≤ 2 * G₁ ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
  have hR114 : (R' : ℝ) ^ 114 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := by
    have h1 : (R' : ℝ) ^ 114 * (R' : ℝ) ^ 240 < (M ^ 120 * (G₁ : ℝ) ^ 60 * (q₀ : ℝ) ^ 126) * (R' : ℝ) ^ 240 := by
      have hrew : M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 =
          (M ^ 120 * (G₁ : ℝ) ^ 60 * (q₀ : ℝ) ^ 126) * (R' : ℝ) ^ 240 := by
        generalize M ^ 120 * (G₁ : ℝ) ^ 60 = A; generalize (R' : ℝ) ^ 240 = R1
        generalize (q₀ : ℝ) ^ 126 = Q1; ring
      rw [← pow_add, show 114 + 240 = 354 by decide, ← hrew]
      exact lt_of_le_of_lt hR_le hStarB
    have h2 := lt_of_mul_lt_mul_right h1 (pow_pos (Nat.cast_pos.mpr hR'_pos) 240).le
    have hq126 : (q₀ : ℝ) ^ 126 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 252 := by
      have hc : (q₀ : ℝ) < 2 * (G₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt_G
      have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 126 ≠ 0)
      rw [mul_pow, ← pow_mul, show 2 * 126 = 252 by decide] at hp
      exact hp
    have h3 := lt_trans h2 (mul_lt_mul_of_pos_left hq126 (by positivity))
    have hG : (G₁ : ℝ) ^ 60 * (G₁ : ℝ) ^ 252 = (G₁ : ℝ) ^ 312 := by rw [← pow_add]
    have hrew : M ^ 120 * (G₁ : ℝ) ^ 60 * ((2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 252) =
        (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := by
      have hassoc : M ^ 120 * (G₁ : ℝ) ^ 60 * ((2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 252) =
          (2 : ℝ) ^ 126 * ((G₁ : ℝ) ^ 60 * (G₁ : ℝ) ^ 252) * M ^ 120 := by
        generalize M ^ 120 = A; generalize (2 : ℝ) ^ 126 = E2
        generalize (G₁ : ℝ) ^ 60 = G60; generalize (G₁ : ℝ) ^ 252 = G252; ring
      rw [hassoc, hG]
    rwa [hrew] at h3
  have hR_lt : (R' : ℝ) < (2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2 := by
    have h114 : (R' : ℝ) ^ 114 < ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) ^ 114 := by
      have h2le : (2 : ℝ) ^ 126 ≤ ((2 : ℝ) ^ 2) ^ 114 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
      have hGle : (G₁ : ℝ) ^ 312 ≤ ((G₁ : ℝ) ^ 3) ^ 114 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hG1_r (by decide)
      have hMle : M ^ 120 ≤ (M ^ 2) ^ 114 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by decide)
      calc
        (R' : ℝ) ^ 114 < (2 : ℝ) ^ 126 * (G₁ : ℝ) ^ 312 * M ^ 120 := hR114
        _ ≤ ((2 : ℝ) ^ 2) ^ 114 * ((G₁ : ℝ) ^ 3) ^ 114 * (M ^ 2) ^ 114 :=
            mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) ^ 114 := by rw [mul_pow, mul_pow]
    exact lt_of_pow_lt_pow_left₀ 114 (by positivity) h114
  have hq0_r : (q₀ : ℝ) < 2 * (G₁ : ℝ) ^ 2 := by exact_mod_cast hq0_lt_G
  have hprod := mul_lt_mul'' hq0_r hR_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2le : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 69 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hGle : (G₁ : ℝ) ^ 5 ≤ (G₁ : ℝ) ^ 33 := pow_le_pow_right₀ hG1_r (by decide)
  have hMle : M ^ 2 ≤ M ^ 40 := pow_le_pow_right₀ hM1 (by decide)
  have hrew : 2 * (G₁ : ℝ) ^ 2 * ((2 : ℝ) ^ 2 * (G₁ : ℝ) ^ 3 * M ^ 2) =
      (2 : ℝ) ^ 3 * (G₁ : ℝ) ^ 5 * M ^ 2 := by ring
  rw [hrew] at hprod
  exact lt_of_lt_of_le hprod
    (mul_le_mul (mul_le_mul h2le hGle (by positivity) (by positivity)) hMle (by positivity) (by positivity))

private theorem casB_G_B1 {k q₀ G₁ R' : ℕ} {P_rest M : ℝ}
    (q : Fin k → ℕ) (e : Fin k → ℕ) (J : Finset (Fin k))
    (hq₀_p : q₀.Prime) (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hq0_sq_prod : q₀ ^ 2 < 4 * ∏ j ∈ J, (q j) ^ (2 * e j))
    (hP_low : (∏ j ∈ J, (q j : ℝ) ^ (136 * e j)) * (R' : ℝ) ^ 250 ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hq0_136 : (q₀ : ℝ) ^ 136 < (2 : ℝ) ^ 136 * ∏ j ∈ J, (q j : ℝ) ^ (136 * e j) := by
    have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 2 * ∏ j ∈ J, (q j : ℝ) ^ (2 * e j) := by
      have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by
        exact_mod_cast hq0_sq_prod
      push_cast at h; rwa [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 68 ≠ 0)
    rw [← pow_mul, mul_pow, ← pow_mul, ← Finset.prod_pow, show 2 * 68 = 136 by decide] at hp
    have hpeq : (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j)) ^ 68) = ∏ j ∈ J, (q j : ℝ) ^ (136 * e j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, show 2 * e j * 68 = 136 * e j by ring]
    rwa [hpeq] at hp
  refine rad_lt_G_bound_e1 (D := 10) (e2 := 136) (eG := 60) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 10) (e2 := 136) (eG := 60) ?_
  have h1 : (q₀ : ℝ) ^ 136 * (R' : ℝ) ^ 250 < (2 : ℝ) ^ 136 * P_rest ^ 118 := by
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq0_136 (pow_pos (Nat.cast_pos.mpr hR'_pos) 250)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP_low (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 136)
  have hrew : (2 : ℝ) ^ 136 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 136 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    generalize (2 : ℝ) ^ 136 = E2; generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60
    generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
  calc
    (q₀ : ℝ) ^ (126 + 10) * (R' : ℝ) ^ (240 + 10)
        < (2 : ℝ) ^ 136 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 136 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 136 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B2 {q₀ q₁ q₂ e₂ G₁ R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hq₁_p : q₁.Prime) (hq₂_p : q₂.Prime)
    (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hq1_dvd : q₀ ∣ σ 1 (q₁ ^ 2)) (hq2_dvd : q₀ ∣ σ 1 (q₂ ^ (2 * e₂)))
    (hP : (q₁ : ℝ) ^ 110 * (q₂ : ℝ) ^ (150 * e₂) * (R' : ℝ) ^ (240 + 4) ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hq0_1 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 55 * (q₁ : ℝ) ^ 110 := by
    have hc : (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ 2 := by
      exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hq₁_p (by simpa only [mul_one] using hq1_dvd)
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hq0_2 : (q₀ : ℝ) ^ 75 < (2 : ℝ) ^ 75 * (q₂ : ℝ) ^ (150 * e₂) := by
    have hc : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ (2 * e₂) := by
      exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 hq₂_p hq2_dvd
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 75 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * e₂ * 75 = 150 * e₂ by ring] using hp
  refine rad_lt_G_bound_e1 (D := 4) (e2 := 130) (eG := 60) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 4) (e2 := 130) (eG := 60) ?_
  have hq_prod : (q₀ : ℝ) ^ 130 < (2 : ℝ) ^ 130 * ((q₁ : ℝ) ^ 110 * (q₂ : ℝ) ^ (150 * e₂)) := by
    have hp := mul_lt_mul'' hq0_1 hq0_2 (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 55 * (q₀ : ℝ) ^ 75 = (q₀ : ℝ) ^ 130 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 55 * (2 : ℝ) ^ 75 = (2 : ℝ) ^ 130 := by rw [← pow_add]
    rw [hq, mul_mul_mul_comm, h2p] at hp
    exact hp
  have h1 : (q₀ : ℝ) ^ 130 * (R' : ℝ) ^ 244 < (2 : ℝ) ^ 130 * P_rest ^ 118 := by
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) (240 + 4))) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 130)
  have hrew : (2 : ℝ) ^ 130 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 130 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    generalize (2 : ℝ) ^ 130 = E2; generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60
    generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
  calc
    (q₀ : ℝ) ^ (126 + 4) * (R' : ℝ) ^ (240 + 4)
        < (2 : ℝ) ^ 130 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 130 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 130 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B3a {q₀ qj g G₁ R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hg_pos : 0 < g) (hg_le_G1 : g ≤ G₁) (hqj_sum : qj ∣ q₀ ^ 2 + q₀ + 1 + g)
    (hq02_dvd : q₀ ^ 2 ∣ qj ^ 2 + qj + 1)
    (hP : (qj : ℝ) ^ 108 * (R' : ℝ) ^ (240 + 6) ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  obtain ⟨tj, htj⟩ := hq02_dvd
  have hq04_lt : q₀ ^ 4 < 64 * G₁ ^ 2 * qj ^ 3 := by
    have h1 := (modular_bound_of_dvd_phi3_add_cofactor_a2 hqj_p.two_le hg_pos hqj_sum (by linarith)).2
    have h2 : g + 3 ≤ 4 * G₁ := by omega
    calc
      q₀ ^ 4 < 4 * (g + 3) ^ 2 * qj ^ 3 := h1
      _ ≤ 4 * (4 * G₁) ^ 2 * qj ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h2 2))
      _ = 64 * G₁ ^ 2 * qj ^ 3 := by ring
  have hq0_144 : (q₀ : ℝ) ^ 144 < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (qj : ℝ) ^ 108 := by
    have hc : (q₀ : ℝ) ^ 4 < (2 : ℝ) ^ 6 * (G₁ : ℝ) ^ 2 * (qj : ℝ) ^ 3 := by
      have h : ((q₀ ^ 4 : ℕ) : ℝ) < ((64 * G₁ ^ 2 * qj ^ 3 : ℕ) : ℝ) := by exact_mod_cast hq04_lt
      push_cast at h; rwa [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 36 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_G_bound_e1 (D := 6) (e2 := 216) (eG := 132) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 6) (e2 := 216) (eG := 132) ?_
  have hq_le : (q₀ : ℝ) ^ 132 ≤ (q₀ : ℝ) ^ 144 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have h1 : (q₀ : ℝ) ^ 132 * (R' : ℝ) ^ 246 < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * P_rest ^ 118 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity)) ?_
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq0_144 (pow_pos (Nat.cast_pos.mpr hR'_pos) (240 + 6))) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72)
  have hrew : (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 132 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    have hG : (G₁ : ℝ) ^ 72 * (G₁ : ℝ) ^ 60 = (G₁ : ℝ) ^ 132 := by rw [← pow_add]
    have hassoc : (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
        (2 : ℝ) ^ 216 * ((G₁ : ℝ) ^ 72 * (G₁ : ℝ) ^ 60) * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
      generalize (2 : ℝ) ^ 216 = E2; generalize (G₁ : ℝ) ^ 72 = G72; generalize (G₁ : ℝ) ^ 60 = G60
      generalize M ^ 120 = M1; generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
    rw [hassoc, hG]
  calc
    (q₀ : ℝ) ^ (126 + 6) * (R' : ℝ) ^ (240 + 6)
        < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 72 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 216 * (G₁ : ℝ) ^ 132 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B3b {q₀ qj q₂ g G₁ R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hqj_p : qj.Prime) (hq₂_p : q₂.Prime)
    (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hg_pos : 0 < g) (hg_le_G1 : g ≤ G₁) (hqj_sum : qj ∣ q₀ ^ 2 + q₀ + 1 + g)
    (hq0_dvd_j : q₀ ∣ qj ^ 2 + qj + 1) (hq0_dvd_2 : q₀ ∣ σ 1 (q₂ ^ 2))
    (hP : (qj : ℝ) ^ 111 * (q₂ : ℝ) ^ 110 * (R' : ℝ) ^ (240 + 3) ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  obtain ⟨tj, htj⟩ := hq0_dvd_j
  have hq02_lt : q₀ ^ 2 < 16 * G₁ * qj ^ 3 := by
    have h1 := (modular_bound_of_dvd_phi3_add_cofactor_a1 hqj_p.two_le hg_pos hqj_sum (by linarith)).2
    have h2 : g + 3 ≤ 4 * G₁ := by omega
    calc
      q₀ ^ 2 < 4 * (g + 3) * qj ^ 3 := h1
      _ ≤ 4 * (4 * G₁) * qj ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)
      _ = 16 * G₁ * qj ^ 3 := by ring
  have hq0_74 : (q₀ : ℝ) ^ 74 < (2 : ℝ) ^ 148 * (G₁ : ℝ) ^ 37 * (qj : ℝ) ^ 111 := by
    have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 4 * (G₁ : ℝ) * (qj : ℝ) ^ 3 := by
      have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((16 * G₁ * qj ^ 3 : ℕ) : ℝ) := by exact_mod_cast hq02_lt
      push_cast at h; rwa [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 37 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  have hq0_55 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 55 * (q₂ : ℝ) ^ 110 := by
    have hc : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 2 := by
      exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hq₂_p (by simpa only [mul_one] using hq0_dvd_2)
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_G_bound_e1 (D := 3) (e2 := 203) (eG := 97) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 3) (e2 := 203) (eG := 97) ?_
  have hq_prod : (q₀ : ℝ) ^ 129 < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * ((qj : ℝ) ^ 111 * (q₂ : ℝ) ^ 110) := by
    have hp := mul_lt_mul'' hq0_74 hq0_55 (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 74 * (q₀ : ℝ) ^ 55 = (q₀ : ℝ) ^ 129 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 148 * (2 : ℝ) ^ 55 = (2 : ℝ) ^ 203 := by rw [← pow_add]
    rw [hq] at hp; rw [← h2p]
    have hassoc : (2 : ℝ) ^ 148 * (G₁ : ℝ) ^ 37 * (qj : ℝ) ^ 111 * ((2 : ℝ) ^ 55 * (q₂ : ℝ) ^ 110) =
        (2 : ℝ) ^ 148 * (2 : ℝ) ^ 55 * (G₁ : ℝ) ^ 37 * ((qj : ℝ) ^ 111 * (q₂ : ℝ) ^ 110) := by
      generalize (2 : ℝ) ^ 148 = E1; generalize (2 : ℝ) ^ 55 = E2; generalize (G₁ : ℝ) ^ 37 = G37
      generalize (qj : ℝ) ^ 111 = X1; generalize (q₂ : ℝ) ^ 110 = X2; ring
    rwa [hassoc] at hp
  have h1 : (q₀ : ℝ) ^ 129 * (R' : ℝ) ^ 243 < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * P_rest ^ 118 := by
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) (240 + 3))) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37)
  have hrew : (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 97 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    have hG : (G₁ : ℝ) ^ 37 * (G₁ : ℝ) ^ 60 = (G₁ : ℝ) ^ 97 := by rw [← pow_add]
    have hassoc : (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
        (2 : ℝ) ^ 203 * ((G₁ : ℝ) ^ 37 * (G₁ : ℝ) ^ 60) * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
      generalize (2 : ℝ) ^ 203 = E2; generalize (G₁ : ℝ) ^ 37 = G37; generalize (G₁ : ℝ) ^ 60 = G60
      generalize M ^ 120 = M1; generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
    rw [hassoc, hG]
  calc
    (q₀ : ℝ) ^ (126 + 3) * (R' : ℝ) ^ (240 + 3)
        < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 37 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 203 * (G₁ : ℝ) ^ 97 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B4c {q₀ q₁ ql G₁ R' : ℕ} {P_rest M : ℝ}
    (hq₀_p : q₀.Prime) (hq₁_p : q₁.Prime) (hql_p : ql.Prime)
    (hR'_pos : 0 < R') (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hq1_ne_q0 : q₁ ≠ q₀) (hq1_dvd : q₀ ∣ σ 1 (q₁ ^ 2))
    (hql_dvd : q₀ ∣ σ 1 (ql ^ 2)) (hq1_dvd_l : q₁ ∣ σ 1 (ql ^ 2))
    (hP : (q₁ : ℝ) ^ 108 * (ql : ℝ) ^ 108 * (R' : ℝ) ^ (240 + 6) ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hcop_q0_q1 : Nat.Coprime q₀ q₁ := (Nat.coprime_primes hq₀_p hq₁_p).mpr hq1_ne_q0.symm
  have hq0q1_dvd : q₀ * q₁ ∣ σ 1 (ql ^ 2) := hcop_q0_q1.mul_dvd_of_dvd_of_dvd hql_dvd hq1_dvd_l
  have hq0q1_lt : q₀ * q₁ < 2 * ql ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hql_p (by simpa only [mul_one] using hq0q1_dvd)
  have hq0_lt_1 : q₀ < 2 * q₁ ^ 2 :=
    dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hq₁_p (by simpa only [mul_one] using hq1_dvd)
  have hq05_lt : q₀ ^ 5 < 32 * (q₁ * ql) ^ 4 := by
    have hmul : q₀ ^ 5 * q₁ ^ 2 < (32 * (q₁ * ql) ^ 4) * q₁ ^ 2 := by
      calc
        q₀ ^ 5 * q₁ ^ 2 = (q₀ * q₁) ^ 2 * q₀ ^ 3 := by ring
        _ < (2 * ql ^ 2) ^ 2 * (2 * q₁ ^ 2) ^ 3 :=
            Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hq0q1_lt (by decide)) (Nat.pow_lt_pow_left hq0_lt_1 (by decide))
        _ = (32 * (q₁ * ql) ^ 4) * q₁ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq0_135 : (q₀ : ℝ) ^ 135 < (2 : ℝ) ^ 135 * ((q₁ : ℝ) ^ 108 * (ql : ℝ) ^ 108) := by
    have hc : (q₀ : ℝ) ^ 5 < (2 : ℝ) ^ 5 * ((q₁ : ℝ) * (ql : ℝ)) ^ 4 := by
      have h : ((q₀ ^ 5 : ℕ) : ℝ) < ((32 * (q₁ * ql) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hq05_lt
      push_cast at h; rwa [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 27 ≠ 0)
    simpa only [mul_pow, ← pow_mul] using hp
  refine rad_lt_G_bound_e1 (D := 6) (e2 := 135) (eG := 60) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 6) (e2 := 135) (eG := 60) ?_
  have hq_le : (q₀ : ℝ) ^ 132 ≤ (q₀ : ℝ) ^ 135 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have h1 : (q₀ : ℝ) ^ 132 * (R' : ℝ) ^ 246 < (2 : ℝ) ^ 135 * P_rest ^ 118 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity)) ?_
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq0_135 (pow_pos (Nat.cast_pos.mpr hR'_pos) (240 + 6))) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 135)
  have hrew : (2 : ℝ) ^ 135 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 135 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    generalize (2 : ℝ) ^ 135 = E2; generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60
    generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
  calc
    (q₀ : ℝ) ^ (126 + 6) * (R' : ℝ) ^ (240 + 6)
        < (2 : ℝ) ^ 135 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 135 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 135 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B4b {k q₀ ql el G₁ R' : ℕ} {P_rest M : ℝ}
    (q : Fin k → ℕ) (J : Finset (Fin k))
    (hq₀_p : q₀.Prime) (hR'_pos : 0 < R')
    (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hq0_lt_8t : q₀ < 8 * ql ^ (4 * el))
    (hq0_110_J : (q₀ : ℝ) ^ 110 < (2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110)
    (hP_low : (ql : ℝ) ^ (108 * el) * (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118)
    (hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hq0_27 : (q₀ : ℝ) ^ 27 < (2 : ℝ) ^ 81 * (ql : ℝ) ^ (108 * el) := by
    have hc : (q₀ : ℝ) < (2 : ℝ) ^ 3 * (ql : ℝ) ^ (4 * el) := by
      have h : ((q₀ : ℕ) : ℝ) < ((8 * ql ^ (4 * el) : ℕ) : ℝ) := by exact_mod_cast hq0_lt_8t
      push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 27 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 4 * el * 27 = 108 * el by ring] using hp
  refine rad_lt_G_bound_e1 (D := 4) (e2 := 191) (eG := 60) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 4) (e2 := 191) (eG := 60) ?_
  have hq_le : (q₀ : ℝ) ^ 130 ≤ (q₀ : ℝ) ^ 137 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 137 < (2 : ℝ) ^ 191 * ((ql : ℝ) ^ (108 * el) * ∏ j ∈ J, (q j : ℝ) ^ 110) := by
    have hp := mul_lt_mul'' hq0_27 hq0_110_J (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 27 * (q₀ : ℝ) ^ 110 = (q₀ : ℝ) ^ 137 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 81 * (2 : ℝ) ^ 110 = (2 : ℝ) ^ 191 := by rw [← pow_add]
    rw [hq] at hp; rw [← h2p]
    have hassoc : (2 : ℝ) ^ 81 * (ql : ℝ) ^ (108 * el) * ((2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110) =
        (2 : ℝ) ^ 81 * (2 : ℝ) ^ 110 * ((ql : ℝ) ^ (108 * el) * ∏ j ∈ J, (q j : ℝ) ^ 110) := by
      generalize (2 : ℝ) ^ 81 = E1; generalize (2 : ℝ) ^ 110 = E2
      generalize (ql : ℝ) ^ (108 * el) = Ql; generalize ∏ j ∈ J, (q j : ℝ) ^ 110 = Pj; ring
    rwa [hassoc] at hp
  have h1 : (q₀ : ℝ) ^ 130 * (R' : ℝ) ^ 244 < (2 : ℝ) ^ 191 * P_rest ^ 118 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity)) ?_
    refine lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 244)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hP_low (by positivity)
  have h2 := mul_lt_mul_of_pos_left hStarB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 191)
  have hrew : (2 : ℝ) ^ 191 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 191 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    generalize (2 : ℝ) ^ 191 = E2; generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60
    generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
  calc
    (q₀ : ℝ) ^ (126 + 4) * (R' : ℝ) ^ (240 + 4)
        < (2 : ℝ) ^ 191 * P_rest ^ 118 := h1
    _ < (2 : ℝ) ^ 191 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := h2
    _ = (2 : ℝ) ^ 191 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

private theorem casB_G_B4a {k q₀ t et G₁ R' : ℕ} {P_rest M : ℝ}
    (q : Fin k → ℕ) (J : Finset (Fin k))
    (hq₀_p : q₀.Prime) (ht_p : t.Prime) (het_ge1 : 1 ≤ et) (hR'_pos : 0 < R')
    (hG1_r : 1 ≤ (G₁ : ℝ)) (hM1 : 1 ≤ M)
    (hq0_lt_8t : q₀ < 8 * t ^ (4 * et))
    (hq0_110_J : (q₀ : ℝ) ^ 110 < (2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110)
    (hP_low : (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118)
    (hStarA60 : P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122) <
      M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) :
    (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
  have hq0_55 : (q₀ : ℝ) ^ 55 < (2 : ℝ) ^ 165 * (t : ℝ) ^ (356 * et - 122) := by
    have hc : (q₀ : ℝ) < (2 : ℝ) ^ 3 * (t : ℝ) ^ (4 * et) := by
      have h : ((q₀ : ℕ) : ℝ) < ((8 * t ^ (4 * et) : ℕ) : ℝ) := by exact_mod_cast hq0_lt_8t
      push_cast at h; rwa [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num] at h
    have hp := pow_lt_pow_left₀ hc (Nat.cast_nonneg _) (by decide : 55 ≠ 0)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hp
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht_p.one_le) (by omega)) (by positivity))
  refine rad_lt_G_bound_e1 (D := 4) (e2 := 275) (eG := 60) hG1_r hM1 (by decide) (by decide) (by decide) ?_
  refine cancel_rad_G_e1 hq₀_p.pos hR'_pos (D := 4) (e2 := 275) (eG := 60) ?_
  have hq_le : (q₀ : ℝ) ^ 130 ≤ (q₀ : ℝ) ^ 165 :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
  have hq_prod : (q₀ : ℝ) ^ 165 <
      (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) := by
    have hp := mul_lt_mul'' hq0_55 hq0_110_J (by positivity) (by positivity)
    have hq : (q₀ : ℝ) ^ 55 * (q₀ : ℝ) ^ 110 = (q₀ : ℝ) ^ 165 := by rw [← pow_add]
    have h2p : (2 : ℝ) ^ 165 * (2 : ℝ) ^ 110 = (2 : ℝ) ^ 275 := by rw [← pow_add]
    rw [hq] at hp; rw [← h2p]
    have hassoc : (2 : ℝ) ^ 165 * (t : ℝ) ^ (356 * et - 122) * ((2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110) =
        (2 : ℝ) ^ 165 * (2 : ℝ) ^ 110 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) := by
      generalize (2 : ℝ) ^ 165 = E1; generalize (2 : ℝ) ^ 110 = E2
      generalize (t : ℝ) ^ (356 * et - 122) = T1; generalize ∏ j ∈ J, (q j : ℝ) ^ 110 = Pj; ring
    rwa [hassoc] at hp
  have hstep1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq_le (by positivity))
    (mul_lt_mul_of_pos_right hq_prod (pow_pos (Nat.cast_pos.mpr hR'_pos) 244))
  have hstep2 : (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) * (R' : ℝ) ^ 244 ≤
      (2 : ℝ) ^ 275 * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) := by
    have hsw : (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) * (R' : ℝ) ^ 244 =
        (2 : ℝ) ^ 275 * (((∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244) * (t : ℝ) ^ (356 * et - 122)) := by
      generalize (2 : ℝ) ^ 275 = E2; generalize (R' : ℝ) ^ 244 = R1
      generalize (t : ℝ) ^ (356 * et - 122) = T1; generalize ∏ j ∈ J, (q j : ℝ) ^ 110 = Pj; ring
    rw [hsw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_low (by positivity)) (by positivity)
  have hstep3 := mul_lt_mul_of_pos_left hStarA60 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 275)
  have hrew : (2 : ℝ) ^ 275 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
      (2 : ℝ) ^ 275 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    generalize (2 : ℝ) ^ 275 = E2; generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60
    generalize (R' : ℝ) ^ 240 = R1; generalize (q₀ : ℝ) ^ 126 = Q1; ring
  calc
    (q₀ : ℝ) ^ (126 + 4) * (R' : ℝ) ^ (240 + 4)
        < (2 : ℝ) ^ 275 * ((∏ j ∈ J, (q j : ℝ) ^ 110) * (t : ℝ) ^ (356 * et - 122)) * (R' : ℝ) ^ 244 := hstep1
    _ ≤ (2 : ℝ) ^ 275 * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) := hstep2
    _ < (2 : ℝ) ^ 275 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := hstep3
    _ = (2 : ℝ) ^ 275 * (G₁ : ℝ) ^ 60 * M ^ 120 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := hrew

/-- 15. **Percée `T17-A2` — `g ≤ G₀` COMPLET en Cas B (`e₀ = 1`, TOUT `k ≥ 1`, `N = 60`)** :
ferme TOUS les sous-cas `B0, B1, B2, B3a, B3b, B4a, B4b, B4c` avec borne unifiée
`(radical P.index : ℝ) < (2 : ℝ) ^ 69 * (max G₀ 1 : ℝ) ^ 33 * M ^ 40 ∧ n < B_fin` ! -/
theorem lock_c_any_k_e0_one_bounded_cofactor_casB_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k G₀ : ℕ) :
    ∃ (Poly_B : MvPolynomial (Fin k) ℚ) (Poly_A : MvPolynomial (Fin (k + 1)) ℚ) (M : ℝ) (B_fin : ℕ),
      Poly_B ≠ 0 ∧ Poly_A ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        eulerGeneratorCofactor P (q i₀) ≤ G₀ →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A ≠ 0) →
        (radical P.index : ℝ) < (2 : ℝ) ^ 69 * (max G₀ 1 : ℝ) ^ 33 * M ^ 40 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_B, C_B, hPB_ne, hCB_pos, hmasterB⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 60 (by decide)
  obtain ⟨Poly_A, C_A, hPA_ne, hCA_pos, hmasterA⟩ := lock_c_mixed_eq2_extra_jrb_pow2N_master hJ k 60 (by decide)
  set M : ℝ := max (max C_B C_A) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCBM : C_B ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCAM : C_A ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  set G₁ : ℕ := max G₀ 1
  have hG1_ge1 : 1 ≤ G₁ := le_max_right _ _
  have hG1_r : (1 : ℝ) ≤ (G₁ : ℝ) := Nat.one_le_cast.mpr hG1_ge1
  have hG1_eq : (max G₀ 1 : ℝ) = (G₁ : ℝ) := by dsimp only [G₁]; push_cast; rfl
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40))
  refine ⟨Poly_B, Poly_A, M, B_fin, hPB_ne, hPA_ne, hM1,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg_le hno_ex hneB hneA ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ := q i₀
  set g := eulerGeneratorCofactor P q₀
  set R' := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
  have hg_le_G1 : g ≤ G₁ := le_trans hg_le (le_max_left _ _)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  have hg_pos : 0 < g := hstruct.1
  have hve := alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0
  have hvd2 : P.index.factorization q₀ = 2 := hve.2.2.1
  have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := hve.2.2.2.1
  have hd_prod : P.index = g * ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [hm2]; exact sigma_prod_prime_pows_e1 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0_eq : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = g * P.p := by
      have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0_eq]; ring)
  let J : Finset (Fin k) := (Finset.univ.erase i₀).filter (fun j ↦ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))
  have hvd_sum : 2 = ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
    have hcop_g_q0 : Nat.Coprime g q₀ := hstruct.2.2.2.1
    have hvg0 : g.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd (hq₀_p.coprime_iff_not_dvd.mp hcop_g_q0.symm)
    have hne_prod : (∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t ht ↦
        (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne'
    have h1 : P.index.factorization q₀ =
        ∑ t ∈ P.m.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ := by
      rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_prod, add_apply, hvg0, zero_add,
        factorization_prod_apply_e1 _ _ (fun t ht ↦
          (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne') q₀]
    have hsub : P.index.primeFactors.erase q₀ ⊆ P.m.primeFactors.erase q₀ := fun t ht ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (prime_mem_m_of_mem_index_e1 P (Finset.mem_of_mem_erase ht)).1⟩
    have h2 : ∑ t ∈ P.m.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ =
        ∑ t ∈ P.index.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ := by
      symm; refine Finset.sum_subset hsub fun t ht ht_nd ↦ Nat.factorization_eq_zero_of_not_dvd
        (hno_ex t (Finset.mem_of_mem_erase ht) fun hd ↦ ht_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hd⟩))
    have himg_er : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase q₀ := by
      rw [← hq_img]; ext x
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨fun h' ↦ hj (hq_inj (h.trans h')), ⟨j, h⟩⟩,
        fun ⟨hne_x, j, h⟩ ↦ ⟨j, fun h' ↦ hne_x (h.symm.trans (congrArg q h')), h⟩⟩
    have h3 : ∑ t ∈ P.index.primeFactors.erase q₀, (σ 1 (t ^ (2 * P.m.factorization t))).factorization q₀ =
        ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      rw [← himg_er, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    have h4 : ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ =
        ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj_nJ ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hj_nJ (Finset.mem_filter.mpr ⟨hj, hd⟩)
    exact hvd2.symm.trans (h1.trans (h2.trans (h3.trans h4)))
  have hJ_card_le2 : J.card ≤ 2 := by
    have hle : J.card ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := by
      calc J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (σ 1 ((q j) ^ (2 * e j))).factorization q₀ := Finset.sum_le_sum fun j hj ↦
            (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_e1 (hq_p j) _).ne').mp (Finset.mem_filter.mp hj).2
    omega
  have hJ_nonempty : J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hvd_sum; omega
  have hStarB : P_rest ^ 118 < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
    have hraw := hmasterB n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB
    dsimp only at hraw
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have hC120 : C_B ^ 120 ≤ M ^ 120 := pow_le_pow_left₀ hCB_pos.le hCBM 120
    have hg60 : (g : ℝ) ^ 60 ≤ (G₁ : ℝ) ^ 60 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le_G1) 60
    have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 354 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 354
    have hR : C_B ^ (2 * 60) * (g : ℝ) ^ 60 * (R' : ℝ) ^ (4 * 60) * (q₀ : ℝ) ^ (60 * (2 * 1 + 6)) ≤
        (q₀ : ℝ) ^ 354 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := by
      have hq : (q₀ : ℝ) ^ 354 * (q₀ : ℝ) ^ 126 = (q₀ : ℝ) ^ 480 := by rw [← pow_add]
      have hrew : (q₀ : ℝ) ^ 354 * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
          M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 480 := by
        rw [← hq]
        generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60; generalize (R' : ℝ) ^ 240 = R1
        generalize (q₀ : ℝ) ^ 354 = Qa; generalize (q₀ : ℝ) ^ 126 = Qb; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hC120 hg60 (by positivity) (by positivity)) (by positivity)) (by positivity)
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hraw hR) hpos.le
  have hq0_sq_prod : q₀ ^ 2 < 4 * ∏ j ∈ J, (q j) ^ (2 * e j) := by
    have hdvd_prod : q₀ ^ 2 ∣ ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) := by
      have hne : (∏ j ∈ J, σ 1 ((q j) ^ (2 * e j))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (sigma_pp_pos_e1 (hq_p j) _).ne'
      refine (hq₀_p.pow_dvd_iff_le_factorization hne).mpr ?_
      rw [factorization_prod_apply_e1 _ _ (fun j _ ↦ (sigma_pp_pos_e1 (hq_p j) _).ne')]; exact hvd_sum.le
    have hle_prod := Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ sigma_pp_pos_e1 (hq_p j) _) hdvd_prod
    have hσ_lt : ∏ j ∈ J, σ 1 ((q j) ^ (2 * e j)) < ∏ j ∈ J, (2 * (q j) ^ (2 * e j)) :=
      prod_lt_prod_nat_of_nonempty_e1 hJ_nonempty fun j _ ↦ dvd_sigma_lt_two_mul_pow_e1 (hq_p j) dvd_rfl
    rw [Finset.prod_mul_distrib, Finset.prod_const] at hσ_lt
    exact lt_of_le_of_lt hle_prod (lt_of_lt_of_le hσ_lt
      (Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_right (by decide) hJ_card_le2) (by decide))))
  have hrad_lt : (q₀ : ℝ) * (R' : ℝ) < (2 : ℝ) ^ 69 * (G₁ : ℝ) ^ 33 * M ^ 40 := by
    by_cases hB0 : ∃ j ∈ J, e j = 1 ∧ q j ∣ g
    · obtain ⟨j, hjJ, hej1, hqjg⟩ := hB0
      have hR_le : (R' : ℝ) ^ 354 ≤ P_rest ^ 118 := by
        dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
        refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
        rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
      exact casB_G_B0 (hq_p j) hR'_pos hG1_r hM1 hg_pos hg_le_G1 hqjg
        (by simpa only [hej1] using (Finset.mem_filter.mp hjJ).2) hR_le hStarB
    · push Not at hB0
      by_cases hB1 : ∀ j ∈ J, 2 ≤ e j
      · have hP_low : (∏ j ∈ J, (q j : ℝ) ^ (136 * e j)) * (R' : ℝ) ^ 250 ≤ P_rest ^ 118 := by
          have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
          have hR_s : (R' : ℝ) ^ 250 = (∏ j ∈ J, (q j : ℝ) ^ 250) * (∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 250) := by
            dsimp only [R']; push_cast; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
          have hP_s : P_rest ^ 118 = (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
              (∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) := by
            dsimp only [P_rest]; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
          rw [hR_s, hP_s, ← mul_assoc, ← Finset.prod_mul_distrib]
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
            rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := hB1 j hj; omega)
          · refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
        exact casB_G_B1 q e J hq₀_p hR'_pos hG1_r hM1 hq0_sq_prod hP_low hStarB
      · push Not at hB1
        obtain ⟨j₁, hj₁J, he1_lt2⟩ := hB1
        have he1_eq1 : e j₁ = 1 := by have := he_pos j₁; omega
        have hj₁_ne : j₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁J).1).1
        have hq1_dvd : q₀ ∣ σ 1 ((q j₁) ^ 2) := by simpa only [he1_eq1] using (Finset.mem_filter.mp hj₁J).2
        have hq1_ng : ¬ (q j₁ ∣ g) := hB0 j₁ hj₁J he1_eq1
        by_cases hB2 : ∃ j₂ ∈ J, 2 ≤ e j₂
        · obtain ⟨j₂, hj₂J, he2_ge2⟩ := hB2
          have hj₂_ne : j₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂J).1).1
          have hj12 : j₁ ≠ j₂ := fun h ↦ by subst h; omega
          have hP := rpow_split2_G_e1 q e i₀ j₁ j₂ hq_p he_pos hj₁_ne hj₂_ne hj12
            110 (150 * e j₂) 4 (by decide) (by have := he1_eq1; omega) (by omega)
          exact casB_G_B2 hq₀_p (hq_p j₁) (hq_p j₂) hR'_pos hG1_r hM1
            hq1_dvd (Finset.mem_filter.mp hj₂J).2 hP hStarB
        · push Not at hB2
          have hJ_all1 : ∀ j ∈ J, e j = 1 := fun j hj ↦ by have := he_pos j; have := hB2 j hj; omega
          by_cases hB3 : ∃ j ∈ J, q j ∣ P.s
          · obtain ⟨j, hjJ, hqjs⟩ := hB3
            have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hjJ).1).1
            have hej1 : e j = 1 := hJ_all1 j hjJ
            have hqj_sum : q j ∣ q₀ ^ 2 + q₀ + 1 + g := by rw [← h2gsv2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqjs _) _
            have hphi3_j : σ 1 ((q j) ^ 2) = (q j) ^ 2 + q j + 1 := by
              rw [sigma_one_prime_pow (hq_p j)]
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
            by_cases hJ1 : J.card = 1
            · have hJ_eq : J = {j} := Finset.card_eq_one.mp hJ1 |> fun ⟨x, hx⟩ ↦ by
                have : j = x := Finset.mem_singleton.mp (hx ▸ hjJ); subst this; exact hx
              have ha2 : 2 = (σ 1 ((q j) ^ 2)).factorization q₀ := by
                rw [hJ_eq, Finset.sum_singleton, hej1] at hvd_sum; exact hvd_sum
              have hq02_dvd : q₀ ^ 2 ∣ (q j) ^ 2 + q j + 1 := by
                rw [← hphi3_j]; exact (hq₀_p.pow_dvd_iff_le_factorization (sigma_pp_pos_e1 (hq_p j) 2).ne').mpr ha2.le
              have hP := rpow_split1_G_e1 q e i₀ j hq_p he_pos hj_ne 108 6 (by decide) (by have := hej1; omega)
              exact casB_G_B3a hq₀_p (hq_p j) hR'_pos hG1_r hM1 hg_pos hg_le_G1 hqj_sum hq02_dvd hP hStarB
            · have hJ2 : 1 < J.card := by have := hJ_nonempty.card_pos; omega
              obtain ⟨x, hxJ, y, hyJ, hxy⟩ := Finset.one_lt_card.mp hJ2
              obtain ⟨j₂, hj₂J, hjj2⟩ : ∃ j₂ ∈ J, j ≠ j₂ := by
                by_cases hjx : j = x
                · exact ⟨y, hyJ, hjx ▸ hxy⟩
                · exact ⟨x, hxJ, hjx⟩
              have hj₂_ne : j₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂J).1).1
              have hej2 : e j₂ = 1 := hJ_all1 j₂ hj₂J
              have hq0_dvd_phi3 : q₀ ∣ (q j) ^ 2 + q j + 1 := by
                have h := (Finset.mem_filter.mp hjJ).2; rw [hej1, mul_one, hphi3_j] at h; exact h
              have hP := rpow_split2_G_e1 q e i₀ j j₂ hq_p he_pos hj_ne hj₂_ne hjj2
                111 110 3 (by decide) (by have := hej1; omega) (by have := hej2; omega)
              exact casB_G_B3b hq₀_p (hq_p j) (hq_p j₂) hR'_pos hG1_r hM1 hg_pos hg_le_G1
                hqj_sum hq0_dvd_phi3 (by simpa only [hej2] using (Finset.mem_filter.mp hj₂J).2) hP hStarB
          · have hq1_prod : q j₁ ∣ ∏ t ∈ P.m.primeFactors.erase q₀, σ 1 (t ^ (2 * P.m.factorization t)) := by
              have hdvd := Nat.dvd_of_mem_primeFactors (hq_d j₁)
              rw [hd_prod] at hdvd; exact (hq_p j₁).dvd_mul.mp hdvd |>.resolve_left hq1_ng
            obtain ⟨t, ht_er, hq1_dvd_t⟩ := (Prime.dvd_finsetProd_iff (hq_p j₁).prime _).mp hq1_prod
            have ht_ne_q0 : t ≠ q₀ := (Finset.mem_erase.mp ht_er).1
            have ht_m : t ∈ P.m.primeFactors := Finset.mem_of_mem_erase ht_er
            have ht_p : t.Prime := Nat.prime_of_mem_primeFactors ht_m
            have ht_ne_q1 : t ≠ q j₁ := by
              intro heq; subst heq
              have h1 := one_add_pred_mul_sigma_one_prime_pow (hq_p j₁) (2 * P.m.factorization (q j₁))
              have hd1 : q j₁ ∣ (q j₁) ^ (2 * P.m.factorization (q j₁) + 1) := dvd_pow_self _ (by omega)
              exact (hq_p j₁).not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hq1_dvd_t _)).mp (h1.symm ▸ hd1))
            have hq0_110_J : (q₀ : ℝ) ^ 110 < (2 : ℝ) ^ 110 * ∏ j ∈ J, (q j : ℝ) ^ 110 := by
              have hc : (q₀ : ℝ) ^ 2 < (2 : ℝ) ^ 2 * ∏ j ∈ J, (q j : ℝ) ^ 2 := by
                have h : ((q₀ ^ 2 : ℕ) : ℝ) < ((4 * ∏ j ∈ J, (q j) ^ (2 * e j) : ℕ) : ℝ) := by exact_mod_cast hq0_sq_prod
                push_cast at h
                have hpeq : (∏ j ∈ J, (q j : ℝ) ^ (2 * e j)) = ∏ j ∈ J, (q j : ℝ) ^ 2 :=
                  Finset.prod_congr rfl fun j hj ↦ by rw [hJ_all1 j hj]
                rw [hpeq, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num] at h; exact h
              have hp := pow_lt_pow_left₀ hc (by positivity) (by decide : 55 ≠ 0)
              rw [← pow_mul, mul_pow, ← pow_mul, ← Finset.prod_pow] at hp
              have hpeq : (∏ j ∈ J, ((q j : ℝ) ^ 2) ^ 55) = ∏ j ∈ J, (q j : ℝ) ^ 110 :=
                Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
              rwa [hpeq] at hp
            have hq0_lt_8t : q₀ < 8 * t ^ (4 * P.m.factorization t) := by
              have h1 : q₀ < 2 * (q j₁) ^ 2 :=
                dvd_sigma_lt_two_mul_pow_e1 (ej := 1) (hq_p j₁) (by simpa only [mul_one] using hq1_dvd)
              have h2 : q j₁ < 2 * t ^ (2 * P.m.factorization t) := dvd_sigma_lt_two_mul_pow_e1 ht_p hq1_dvd_t
              calc q₀ < 2 * (q j₁) ^ 2 := h1
                _ < 2 * (2 * t ^ (2 * P.m.factorization t)) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2 (by decide)) (by decide)
                _ = 8 * t ^ (4 * P.m.factorization t) := by rw [mul_pow, ← pow_mul]; ring
            by_cases ht_d : t ∈ P.index.primeFactors
            · rw [← hq_img, Finset.mem_image] at ht_d
              obtain ⟨l, _, rfl⟩ := ht_d
              have hl_ne : l ≠ i₀ := fun h ↦ ht_ne_q0 (congrArg q h)
              have hj1l : j₁ ≠ l := fun h ↦ ht_ne_q1 (congrArg q h).symm
              by_cases hlJ : l ∈ J
              · have hel1 : e l = 1 := hJ_all1 l hlJ
                have hP := rpow_split2_G_e1 q e i₀ j₁ l hq_p he_pos hj₁_ne hl_ne hj1l
                  108 108 6 (by decide) (by have := he1_eq1; omega) (by have := hel1; omega)
                exact casB_G_B4c hq₀_p (hq_p j₁) (hq_p l) hR'_pos hG1_r hM1 (fun h ↦ hj₁_ne (hq_inj h))
                  hq1_dvd (by simpa only [hel1] using (Finset.mem_filter.mp hlJ).2)
                  (by have h := hq1_dvd_t; change q j₁ ∣ σ 1 ((q l) ^ (2 * e l)) at h; rwa [hel1, mul_one] at h)
                  hP hStarB
              · have hP_low : (q l : ℝ) ^ (108 * e l) * (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118 := by
                  have hJ_sub : J ⊆ (Finset.univ.erase i₀).erase l := fun j hj ↦
                    Finset.mem_erase.mpr ⟨fun h ↦ hlJ (h ▸ hj), (Finset.mem_filter.mp hj).1⟩
                  have hl_mem : l ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ l⟩
                  dsimp only [R', P_rest]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow]
                  rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ (q x : ℝ) ^ 244) hl_mem,
                    ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun x ↦ ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) hl_mem]
                  have hR_s : ∏ x ∈ (Finset.univ.erase i₀).erase l, (q x : ℝ) ^ 244 =
                      (∏ x ∈ J, (q x : ℝ) ^ 244) * ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244 :=
                    (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                  have hP_s : ∏ x ∈ (Finset.univ.erase i₀).erase l, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 =
                      (∏ x ∈ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) *
                        ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 :=
                    (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                  rw [hR_s, hP_s]
                  have hl_le : (q l : ℝ) ^ (108 * e l) * (q l : ℝ) ^ 244 ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 := by
                    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p l).one_le) (by have := he_pos l; omega)
                  have hJ_le : (∏ j ∈ J, (q j : ℝ) ^ 110) * (∏ j ∈ J, (q j : ℝ) ^ 244) ≤
                      ∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
                    rw [← Finset.prod_mul_distrib]
                    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                    rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                  have hrest : ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244 ≤
                      ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118 := by
                    refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                    rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                  calc
                    (q l : ℝ) ^ (108 * e l) * (∏ j ∈ J, (q j : ℝ) ^ 110) *
                        ((q l : ℝ) ^ 244 * ((∏ x ∈ J, (q x : ℝ) ^ 244) * ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244))
                        = ((q l : ℝ) ^ (108 * e l) * (q l : ℝ) ^ 244) *
                            (((∏ j ∈ J, (q j : ℝ) ^ 110) * (∏ x ∈ J, (q x : ℝ) ^ 244)) *
                              ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244) := by
                          generalize (q l : ℝ) ^ (108 * e l) = Qla; generalize (q l : ℝ) ^ 244 = Qlb
                          generalize ∏ j ∈ J, (q j : ℝ) ^ 110 = Ja; generalize ∏ x ∈ J, (q x : ℝ) ^ 244 = Jb
                          generalize ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, (q x : ℝ) ^ 244 = Rest; ring
                    _ ≤ ((q l : ℝ) ^ (2 * e l + 1)) ^ 118 *
                          ((∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
                            ∏ x ∈ ((Finset.univ.erase i₀).erase l) \ J, ((q x : ℝ) ^ (2 * e x + 1)) ^ 118) :=
                        mul_le_mul hl_le (mul_le_mul hJ_le hrest (by positivity) (by positivity)) (by positivity) (by positivity)
                exact casB_G_B4b q J hq₀_p hR'_pos hG1_r hM1 hq0_lt_8t hq0_110_J hP_low hStarB
            · set et := P.m.factorization t
              have het_ge1 : 1 ≤ et := (ht_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors ht_m)
              have hStarA60 : P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122) < M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126 := by
                have hraw := hmasterA n hodd hperf P q i₀ t hα1 hq_inj hq_img hp_dvd ht_m ht_d (hneA t ht_m ht_d)
                dsimp only at hraw
                have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
                have hC120 : C_A ^ 120 ≤ M ^ 120 := pow_le_pow_left₀ hCA_pos.le hCAM 120
                have hg60 : (g : ℝ) ^ 60 ≤ (G₁ : ℝ) ^ 60 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg_le_G1) 60
                have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240 :=
                  mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 354) (pow_pos (Nat.cast_pos.mpr ht_p.pos) 240)
                have hL : (q₀ : ℝ) ^ ((2 * 60 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 60 - 2) *
                      (t : ℝ) ^ ((2 * 60 - 2) * (2 * et + 1) + 2 * 60 * et) =
                    ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) := by
                  have hexp : 240 + (356 * et - 122) = (2 * 60 - 2) * (2 * et + 1) + 2 * 60 * et := by
                    zify [show 122 ≤ 356 * et by nlinarith [het_ge1]]; ring
                  have hte : (t : ℝ) ^ 240 * (t : ℝ) ^ (356 * et - 122) =
                      (t : ℝ) ^ ((2 * 60 - 2) * (2 * et + 1) + 2 * 60 * et) := by rw [← pow_add, hexp]
                  rw [← hte]
                  generalize (q₀ : ℝ) ^ 354 = Q1; generalize P_rest ^ 118 = Pr
                  generalize (t : ℝ) ^ 240 = Ta; generalize (t : ℝ) ^ (356 * et - 122) = Tb
                  change Q1 * Pr * (Ta * Tb) = Q1 * Ta * (Pr * Tb); ring
                have hR : C_A ^ (2 * 60) * (g : ℝ) ^ 60 * (R' : ℝ) ^ (4 * 60) * (q₀ : ℝ) ^ (60 * (2 * 1 + 6)) * (t : ℝ) ^ (4 * 60) ≤
                    ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := by
                  have hq : (q₀ : ℝ) ^ 354 * (q₀ : ℝ) ^ 126 = (q₀ : ℝ) ^ 480 := by rw [← pow_add]
                  have hrew : ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) =
                      M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 480 * (t : ℝ) ^ 240 := by
                    rw [← hq]
                    generalize M ^ 120 = M1; generalize (G₁ : ℝ) ^ 60 = G60; generalize (R' : ℝ) ^ 240 = R1
                    generalize (q₀ : ℝ) ^ 354 = Qa; generalize (q₀ : ℝ) ^ 126 = Qb; generalize (t : ℝ) ^ 240 = T1; ring
                  rw [hrew]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul hC120 hg60 (by positivity) (by positivity)) (by positivity)) (by positivity)) (by positivity)
                have hlt_mul : ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (P_rest ^ 118 * (t : ℝ) ^ (356 * et - 122)) <
                    ((q₀ : ℝ) ^ 354 * (t : ℝ) ^ 240) * (M ^ 120 * (G₁ : ℝ) ^ 60 * (R' : ℝ) ^ 240 * (q₀ : ℝ) ^ 126) := by
                  rw [← hL]; exact lt_of_lt_of_le hraw hR
                exact lt_of_mul_lt_mul_left hlt_mul hpos.le
              have hP_low : (∏ j ∈ J, (q j : ℝ) ^ 110) * (R' : ℝ) ^ 244 ≤ P_rest ^ 118 := by
                have hJ_sub : J ⊆ Finset.univ.erase i₀ := Finset.filter_subset _ _
                have hR_s : (R' : ℝ) ^ 244 = (∏ j ∈ J, (q j : ℝ) ^ 244) * ∏ j ∈ (Finset.univ.erase i₀) \ J, (q j : ℝ) ^ 244 := by
                  dsimp only [R']; push_cast; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                have hP_s : P_rest ^ 118 = (∏ j ∈ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118) *
                    ∏ j ∈ (Finset.univ.erase i₀) \ J, ((q j : ℝ) ^ (2 * e j + 1)) ^ 118 := by
                  dsimp only [P_rest]; rw [← Finset.prod_pow]; exact (Finset.prod_sdiff hJ_sub).symm.trans (mul_comm _ _)
                rw [hR_s, hP_s, ← mul_assoc, ← Finset.prod_mul_distrib]
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                  rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
                · refine Finset.prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
                  rw [← pow_mul]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p x).one_le) (by have := he_pos x; omega)
              exact casB_G_B4a q J hq₀_p ht_p het_ge1 hR'_pos hG1_r hM1 hq0_lt_8t hq0_110_J hP_low hStarA60
  have hrad_lt' : (radical P.index : ℝ) < (2 : ℝ) ^ 69 * (max G₀ 1 : ℝ) ^ 33 * M ^ 40 := by
    rw [hrad_r, hG1_eq]; exact hrad_lt
  exact ⟨hrad_lt', hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans (hrad_r ▸ hrad_lt).le (Nat.le_ceil _)))⟩

/-- 16. **Step 6 (`ω(d) = 3, e₀ = 1, 3 ≤ e₁, e₂ = 1, q₂ ∣ σ(r^(2 e_r))`, `N = 180`)** :
`(radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 ∧ n < B_fin` ! -/
theorem lock_c_omega_three_e0_one_extra_q2_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 4) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ)
        (i₀ j₁ j₂ : Fin 3) (r : ℕ),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        P.m.factorization (q i₀) = 1 →
        j₁ ≠ i₀ → j₂ ≠ i₀ → j₁ ≠ j₂ →
        3 ≤ P.m.factorization (q j₁) → P.m.factorization (q j₂) = 1 →
        ((q i₀ ^ 2 ∣ σ 1 ((q j₂) ^ 2)) ∨
          (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2))) →
        r ∈ P.m.primeFactors → r ∉ P.index.primeFactors →
        q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ :=
    lock_c_mixed_eq2_extra_jrb_pow2N_master hJ 3 180 (by decide)
  set M : ℝ := max C 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e1 K hABC (Nat.ceil ((2 : ℝ) ^ 142 * M ^ 40))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1,
    fun n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
      he1_ge3 he2_eq1 ha_cases hr_m hr_nd hq2_dvd hne ↦ ?_⟩
  let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀; set q₁ : ℕ := q j₁; set q₂ : ℕ := q j₂
  set e1 : ℕ := e j₁; set er : ℕ := P.m.factorization r
  have he1_ge3' : 3 ≤ e1 := he1_ge3
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀; have hq₁_p : q₁.Prime := hq_p j₁; have hq₂_p : q₂.Prime := hq_p j₂
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have her_ge1 : 1 ≤ er := (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    have hodd_q := odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
    have := hq₀_p.two_le; have := Nat.odd_iff.mp hodd_q; omega
  have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
  have hR'_eq : R' = q₁ * q₂ := by dsimp only [R']; rw [herase, Finset.prod_pair hj12]
  have hPrest_eq : P_rest = (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ 3 := by
    dsimp only [P_rest]; rw [herase, Finset.prod_pair hj12]
    change (q₁ : ℝ) ^ (2 * e1 + 1) * (q₂ : ℝ) ^ (2 * e j₂ + 1) = _
    have : e j₂ = 1 := he2_eq1; rw [this]
  have hrad_eq : q₀ * (q₁ * q₂) = radical P.index := by
    rw [← hR'_eq]; unfold radical; rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hgr2_lt : g * r ^ (2 * er) < q₀ ^ 2 := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
    have hpg : g * P.p = q₀ ^ 2 + q₀ + 1 := by
      have h := hstruct.2.1; rw [he0, mul_one, sigma_one_prime_pow hq₀_p] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
    have h3g_lt : 3 * g < q₀ ^ 2 := by have h := hstruct.2.2.2.2.2.2.2.1; rw [he0, mul_one] at h; exact h
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, add_comm] using h
    have h2gsv2 : 2 * g * P.s * P.v ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
      have : g * (P.p + 1) = g * P.p + g := by ring
      rw [hp1, hpg] at this; linarith
    have hgv2_lt : g * P.v ^ 2 < q₀ ^ 2 := by
      have h1 : 2 * (g * P.v ^ 2) ≤ 2 * g * P.s * P.v ^ 2 := by have := P.hs_pos; nlinarith
      have h2 : q₀ ^ 2 + q₀ + 1 + g < 2 * q₀ ^ 2 := by nlinarith
      omega
    have hr_v_eq : P.v.factorization r = er := by
      have hr_ns : P.s.factorization r = 0 := by
        by_contra hne0
        exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
          dvd_mul_of_dvd_left ((hr_p.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)) _, (index_pos_e1 P).ne'⟩)
      have hr_nu : P.u.factorization r = 0 := by
        by_contra hne0
        exact hr_nd (Nat.mem_primeFactors.mpr ⟨hr_p,
          dvd_mul_of_dvd_right (dvd_pow ((hr_p.dvd_iff_one_le_factorization P.hu_pos.ne').mpr (by omega)) (by decide)) _,
          (index_pos_e1 P).ne'⟩)
      have hm_f : er = P.s.factorization r + P.u.factorization r + P.v.factorization r := by
        dsimp only [er, OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne', add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
      omega
    have hr_dvd_v : r ^ er ∣ P.v := (hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr hr_v_eq.ge
    have hr2_le : r ^ (2 * er) ≤ P.v ^ 2 := by
      rw [show 2 * er = er * 2 by ring, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_dvd P.hv_pos hr_dvd_v) 2
    exact lt_of_le_of_lt (Nat.mul_le_mul_left g hr2_le) hgv2_lt
  have hraw := hmaster n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd hr_m hr_nd hne
  dsimp only at hraw
  have hR'_pos : 0 < R' := hR'_eq ▸ Nat.mul_pos hq₁_p.pos hq₂_p.pos
  have hEqA : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362) <
      M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have he0' : P.m.factorization (q i₀) = 1 := he0; rw [he0'] at hraw
    have hgr_180 : (g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er) < (q₀ : ℝ) ^ 360 := by
      have h1 : ((g * r ^ (2 * er) : ℕ) : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgr2_lt
      push_cast at h1
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 180 ≠ 0)
      simpa only [mul_pow, ← pow_mul, show 2 * er * 180 = 360 * er by ring] using h2
    have hC360 : C ^ 360 ≤ M ^ 360 := pow_le_pow_left₀ hC_pos.le hCM 360
    have hmul_r := mul_lt_mul_of_pos_right hraw (pow_pos (Nat.cast_pos.mpr hr_p.pos) (360 * er))
    have hRpos : (0 : ℝ) < (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 :=
      mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hR'_pos) 720) (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 1440))
        (pow_pos (Nat.cast_pos.mpr hr_p.pos) 720)
    have hRHS : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) <
        M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
      have hrew1 : C ^ 360 * (g : ℝ) ^ 180 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720 * (r : ℝ) ^ (360 * er) =
          C ^ 360 * ((g : ℝ) ^ 180 * (r : ℝ) ^ (360 * er)) * ((R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720) := by
        generalize C ^ 360 = Xc; generalize (g : ℝ) ^ 180 = Xg; generalize (r : ℝ) ^ (360 * er) = Xre
        generalize (R' : ℝ) ^ 720 = XR; generalize (q₀ : ℝ) ^ 1440 = Xq; generalize (r : ℝ) ^ 720 = Xr; ring
      have hrew2 : C ^ 360 * (q₀ : ℝ) ^ 360 * ((R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1440 * (r : ℝ) ^ 720) =
          C ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 := by
        have hq : (q₀ : ℝ) ^ 360 * (q₀ : ℝ) ^ 1440 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
        rw [← hq]
        generalize C ^ 360 = Xc; generalize (q₀ : ℝ) ^ 360 = Xqa; generalize (q₀ : ℝ) ^ 1440 = Xqb
        generalize (R' : ℝ) ^ 720 = XR; generalize (r : ℝ) ^ 720 = Xr; ring
      rw [hrew1]
      have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgr_180 (pow_pos hC_pos 360)) hRpos
      rw [hrew2] at h1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC360 (by positivity)) (by positivity)) (by positivity))
    have hcomb := lt_trans hmul_r hRHS
    have hpos_cancel : (0 : ℝ) < (q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720 :=
      mul_pos (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 1074) (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 720))
        (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 720)) (pow_pos (Nat.cast_pos.mpr hr_p.pos) 720)
    have hL_eq : (q₀ : ℝ) ^ ((2 * 180 - 2) * (2 * 1 + 1)) * P_rest ^ (2 * 180 - 2) *
          (r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er) =
        ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) *
          ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by
      rw [hPrest_eq, mul_pow, ← pow_mul, ← pow_mul]
      have hq1_e : (q₁ : ℝ) ^ 720 * (q₁ : ℝ) ^ (716 * e1 - 362) = (q₁ : ℝ) ^ ((2 * e1 + 1) * 358) := by
        have hexp : 720 + (716 * e1 - 362) = (2 * e1 + 1) * 358 := by
          zify [show 362 ≤ 716 * e1 by nlinarith [he1_ge3']]; ring
        rw [← pow_add, hexp]
      have hq2_e : (q₂ : ℝ) ^ 720 * (q₂ : ℝ) ^ 354 = (q₂ : ℝ) ^ (3 * 358) := by rw [← pow_add]
      have hr_e : (r : ℝ) ^ 720 * (r : ℝ) ^ (1436 * er - 362) =
          (r : ℝ) ^ ((2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er) * (r : ℝ) ^ (360 * er) := by
        have hexp : 720 + (1436 * er - 362) = (2 * 180 - 2) * (2 * er + 1) + 2 * 180 * er + 360 * er := by
          zify [show 362 ≤ 1436 * er by nlinarith [her_ge1]]; ring
        rw [← pow_add, ← pow_add, hexp]
      have hc0 : (2 * 180 - 2) * (2 * 1 + 1) = 1074 := rfl
      have hc1 : 2 * 180 - 2 = 358 := rfl
      rw [hc0, hc1, ← hq1_e, ← hq2_e, mul_assoc ((q₀ : ℝ) ^ 1074 * _), ← hr_e]
      have hring : ∀ (A B1 B2 C1 C2 D1 D2 : ℝ),
          A * (B1 * B2 * (C1 * C2)) * (D1 * D2) = (A * B1 * C1 * D1) * (B2 * C2 * D2) := fun _ _ _ _ _ _ _ ↦ by ring
      exact hring _ _ _ _ _ _ _
    have hR_eq : M ^ 360 * (R' : ℝ) ^ 720 * (q₀ : ℝ) ^ 1800 * (r : ℝ) ^ 720 =
        ((q₀ : ℝ) ^ 1074 * (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 * (r : ℝ) ^ 720) * (M ^ 360 * (q₀ : ℝ) ^ 726) := by
      have hR_cast : (R' : ℝ) ^ 720 = (q₁ : ℝ) ^ 720 * (q₂ : ℝ) ^ 720 := by rw [hR'_eq]; push_cast; rw [mul_pow]
      have hq_e : (q₀ : ℝ) ^ 1074 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 1800 := by rw [← pow_add]
      rw [hR_cast, ← hq_e]
      generalize M ^ 360 = Xm; generalize (q₀ : ℝ) ^ 1074 = Xq0a; generalize (q₀ : ℝ) ^ 726 = Xq0b
      generalize (q₁ : ℝ) ^ 720 = Xq1; generalize (q₂ : ℝ) ^ 720 = Xq2; generalize (r : ℝ) ^ 720 = Xr; ring
    rw [hL_eq, hR_eq] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hpos_cancel.le
  have hq2_537 : (q₂ : ℝ) ^ 537 < (2 : ℝ) ^ 537 * (r : ℝ) ^ (1436 * er - 362) := by
    have hlt : (q₂ : ℝ) < 2 * (r : ℝ) ^ (2 * er) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 hr_p hq2_dvd
    have hp := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide : 537 ≠ 0)
    rw [mul_pow, ← pow_mul] at hp
    have hexp : 2 * er * 537 ≤ 1436 * er - 362 := by have := her_ge1; omega
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hr_p.one_le) hexp) (by positivity))
  have hEqB : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 < (2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
    have hpos12 : (0 : ℝ) < (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) _) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) _)
    have h1 : (q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891 =
        ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 := by
      have : (q₂ : ℝ) ^ 354 * (q₂ : ℝ) ^ 537 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
      rw [← this]; generalize (q₁ : ℝ) ^ (716 * e1 - 362) = X1; generalize (q₂ : ℝ) ^ 354 = X2a
      generalize (q₂ : ℝ) ^ 537 = X2b; ring
    have h2 : ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354) * (q₂ : ℝ) ^ 537 <
        (2 : ℝ) ^ 537 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 354 * (r : ℝ) ^ (1436 * er - 362)) := by
      have h := mul_lt_mul_of_pos_left hq2_537 hpos12
      rw [mul_comm ((2 : ℝ) ^ 537), ← mul_assoc] at h
      rwa [mul_comm _ ((2 : ℝ) ^ 537)] at h
    have h3 := mul_lt_mul_of_pos_left hEqA (by positivity : (0 : ℝ) < (2 : ℝ) ^ 537)
    rw [← h1] at h2
    have h4 := lt_trans h2 h3
    simpa only [mul_assoc] using h4
  have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by exact_mod_cast hrad_eq.symm
  have hpos_q12 : (0 : ℝ) < (q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 9) (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 9)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 142 * M ^ 40 := by
    rcases ha_cases with ha02 | ⟨hd1, hd2⟩
    · have hq0_sq : (q₀ : ℝ) ^ 2 < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hq₂_p (by simpa only [mul_one] using ha02)
      have hq0_840 : (q₀ : ℝ) ^ 840 < (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 := by
        have hp := pow_lt_pow_left₀ hq0_sq (by positivity) (by decide : 420 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have h9 : (radical P.index : ℝ) ^ 9 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 726 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 726
        have hq0_le : (q₀ : ℝ) ^ 735 ≤ (q₀ : ℝ) ^ 840 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hq1_le : (q₁ : ℝ) ^ 9 ≤ (q₁ : ℝ) ^ (716 * e1 - 362) := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have hq2_le : (q₂ : ℝ) ^ 849 ≤ (q₂ : ℝ) ^ 891 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
        have h2_le : (2 : ℝ) ^ 957 ≤ ((2 : ℝ) ^ 142) ^ 9 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            rw [← hq]; generalize (q₀ : ℝ) ^ 9 = X0a; generalize (q₀ : ℝ) ^ 726 = X0b
            generalize (q₁ : ℝ) ^ 9 = X1; generalize (q₂ : ℝ) ^ 9 = X2; ring
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hq0_le hq0_840) hpos_q12
            have h3 : (2 : ℝ) ^ 420 * (q₂ : ℝ) ^ 840 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 849) := by
              have : (q₂ : ℝ) ^ 840 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 849 := by rw [← pow_add]
              rw [← this]; generalize (2 : ℝ) ^ 420 = E2; generalize (q₂ : ℝ) ^ 840 = X2a
              generalize (q₂ : ℝ) ^ 9 = X2b; generalize (q₁ : ℝ) ^ 9 = X1; ring
            rw [h3] at h1
            exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left
              (mul_le_mul hq1_le hq2_le (by positivity) (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 420)
            have h2a : (2 : ℝ) ^ 420 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := by rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          calc
            (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726
                = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := hs1
            _ < (2 : ℝ) ^ 420 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := hs2
            _ < (2 : ℝ) ^ 957 * M ^ 360 * (q₀ : ℝ) ^ 726 := hs3
            _ ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
    · have hq0_1 : (q₀ : ℝ) < 2 * (q₁ : ℝ) ^ (2 * e1) := by exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 hq₁_p hd1
      have hq0_2 : (q₀ : ℝ) < 2 * (q₂ : ℝ) ^ 2 := by
        exact_mod_cast dvd_sigma_lt_two_mul_pow_e1 (ej := 1) hq₂_p (by simpa only [mul_one] using hd2)
      have hq0_296 : (q₀ : ℝ) ^ 296 < (2 : ℝ) ^ 296 * (q₁ : ℝ) ^ (592 * e1) := by
        have hp := pow_lt_pow_left₀ hq0_1 (Nat.cast_nonneg _) (by decide : 296 ≠ 0)
        simpa only [mul_pow, ← pow_mul, show 2 * e1 * 296 = 592 * e1 by ring] using hp
      have hq0_441 : (q₀ : ℝ) ^ 441 < (2 : ℝ) ^ 441 * (q₂ : ℝ) ^ 882 := by
        have hp := pow_lt_pow_left₀ hq0_2 (Nat.cast_nonneg _) (by decide : 441 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using hp
      have h9 : (radical P.index : ℝ) ^ 9 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 := by
        have hpos : (0 : ℝ) < (q₀ : ℝ) ^ 726 := pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 726
        have hq0_le : (q₀ : ℝ) ^ 735 ≤ (q₀ : ℝ) ^ 737 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by decide)
        have hq1_le : (q₁ : ℝ) ^ (592 * e1 + 9) ≤ (q₁ : ℝ) ^ (716 * e1 - 362) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        have h2_le : (2 : ℝ) ^ 1274 ≤ ((2 : ℝ) ^ 142) ^ 9 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        have hM_eq : M ^ 360 = (M ^ 40) ^ 9 := by rw [← pow_mul]
        have hmul : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 < ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
          have hs1 : (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := by
            rw [hrad_r, mul_pow, mul_pow]
            have hq : (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 726 = (q₀ : ℝ) ^ 735 := by rw [← pow_add]
            rw [← hq]; generalize (q₀ : ℝ) ^ 9 = X0a; generalize (q₀ : ℝ) ^ 726 = X0b
            generalize (q₁ : ℝ) ^ 9 = X1; generalize (q₂ : ℝ) ^ 9 = X2; ring
          have hq0_737 : (q₀ : ℝ) ^ 737 < (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by
            have hp := mul_lt_mul'' hq0_296 hq0_441 (by positivity) (by positivity)
            have hq : (q₀ : ℝ) ^ 296 * (q₀ : ℝ) ^ 441 = (q₀ : ℝ) ^ 737 := by rw [← pow_add]
            have h2p : (2 : ℝ) ^ 296 * (2 : ℝ) ^ 441 = (2 : ℝ) ^ 737 := by rw [← pow_add]
            rw [hq] at hp; rw [← h2p]
            have hsw : (2 : ℝ) ^ 296 * (q₁ : ℝ) ^ (592 * e1) * ((2 : ℝ) ^ 441 * (q₂ : ℝ) ^ 882) =
                (2 : ℝ) ^ 296 * (2 : ℝ) ^ 441 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) := by
              generalize (2 : ℝ) ^ 296 = E1; generalize (2 : ℝ) ^ 441 = E2
              generalize (q₁ : ℝ) ^ (592 * e1) = X1; generalize (q₂ : ℝ) ^ 882 = X2; ring
            rwa [hsw] at hp
          have hs2 : (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) <
              (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := by
            have h1 := mul_lt_mul_of_pos_right (lt_of_le_of_lt hq0_le hq0_737) hpos_q12
            have h3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1) * (q₂ : ℝ) ^ 882) * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) =
                (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (592 * e1 + 9) * (q₂ : ℝ) ^ 891) := by
              have ha : (q₁ : ℝ) ^ (592 * e1) * (q₁ : ℝ) ^ 9 = (q₁ : ℝ) ^ (592 * e1 + 9) := by rw [← pow_add]
              have hb : (q₂ : ℝ) ^ 882 * (q₂ : ℝ) ^ 9 = (q₂ : ℝ) ^ 891 := by rw [← pow_add]
              rw [← ha, ← hb]
              generalize (2 : ℝ) ^ 737 = E2; generalize (q₁ : ℝ) ^ (592 * e1) = X1a; generalize (q₁ : ℝ) ^ 9 = X1b
              generalize (q₂ : ℝ) ^ 882 = X2a; generalize (q₂ : ℝ) ^ 9 = X2b; ring
            rw [h3] at h1
            exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1_le (by positivity)) (by positivity))
          have hs3 : (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) <
              (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by
            have h := mul_lt_mul_of_pos_left hEqB (by positivity : (0 : ℝ) < (2 : ℝ) ^ 737)
            have h2a : (2 : ℝ) ^ 737 * ((2 : ℝ) ^ 537 * M ^ 360 * (q₀ : ℝ) ^ 726) =
                (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := by rw [← mul_assoc, ← mul_assoc, ← pow_add]
            rwa [h2a] at h
          have hs4 : (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := by
            rw [mul_pow, hM_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le (by positivity)) (by positivity)
          calc
            (radical P.index : ℝ) ^ 9 * (q₀ : ℝ) ^ 726
                = (q₀ : ℝ) ^ 735 * ((q₁ : ℝ) ^ 9 * (q₂ : ℝ) ^ 9) := hs1
            _ < (2 : ℝ) ^ 737 * ((q₁ : ℝ) ^ (716 * e1 - 362) * (q₂ : ℝ) ^ 891) := hs2
            _ < (2 : ℝ) ^ 1274 * M ^ 360 * (q₀ : ℝ) ^ 726 := hs3
            _ ≤ ((2 : ℝ) ^ 142 * M ^ 40) ^ 9 * (q₀ : ℝ) ^ 726 := hs4
        exact lt_of_mul_lt_mul_right hmul hpos.le
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) h9
  exact ⟨hrad_lt, hB_fin n hodd hperf P (Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _)))⟩

private def nielsenCap_e1 (m : ℕ) : ℕ := 2 ^ (4 ^ m)

private theorem pow_two_pow_four_le_e1 {a b : ℕ} (h : a ≤ b) : 2 ^ (4 ^ a) ≤ nielsenCap_e1 b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-- 17. **Step 7–8 généralisé à TOUT `k : ℕ`** (ZÉRO Kühnel requis ! Si `|V_out| ≤ 1`, Nielsen donne
`n < 2^(4^(k+2))` ; si `2 ≤ |V_out|`, Nagell–Ljunggren + Goormaghtigh + Nielsen donnent `n < 2^(4^(k+1+R_max))`). -/
theorem lock_c_any_k_all_extra_pow_prime_nielsen_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ)
    (hGoorm : ∀ {r₁ r₂ n₁ n₂ q₁ : ℕ}, r₁.Prime → r₂.Prime → 3 ≤ r₁ → 3 ≤ r₂ →
      Odd n₂ → Odd n₁ → 3 ≤ n₂ → n₂ < n₁ →
      σ 1 (r₁ ^ (n₁ - 1)) = q₁ → σ 1 (r₂ ^ (n₂ - 1)) = q₁ →
      (q₁ : ℝ) < (24 : ℝ) ^ 17 * max (K (1 / 24)) 1 ^ 16) :
    ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ : ℕ),
      P.α = 1 → omega P.index = k → q₁.Prime → Odd q₁ →
      (∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
        ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c) →
      n < B_fin := by
  set M : ℝ := max (K (1 / 24)) 1
  set Q_max : ℕ := max (Nat.ceil ((24 : ℝ) ^ 17 * M ^ 16)) 11
  set R_max : ℕ := max Q_max (Nat.ceil (K (1 / 24) ^ 9))
  have hR_ge11 : 11 ≤ R_max := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 ^ (4 ^ (k + 1 + R_max)), fun n hodd hperf P q₁ hα1 hωk hq₁_p hq₁_odd hpow ↦ ?_⟩
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  set V_out : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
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
  have hd_sub_m : P.index.primeFactors ⊆ P.m.primeFactors := fun x hx ↦ (prime_mem_m_of_mem_index_e1 P hx).1
  have hV_card : V_out.card + k = P.m.primeFactors.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hd_sub_m
    have h2 : P.index.primeFactors.card = k := hωk
    change (P.m.primeFactors \ P.index.primeFactors).card + k = P.m.primeFactors.card; omega
  have hNiel := nielsen_upper_bound n hodd hperf
  by_cases hV_ge2 : 2 ≤ V_out.card
  · obtain ⟨r₁, hr₁_V, r₂, hr₂_V, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < V_out.card)
    have hinfo : ∀ r ∈ V_out, r.Prime ∧ 3 ≤ r ∧ 1 ≤ P.m.factorization r := fun r hr ↦ by
      have hr_m : r ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hr).1
      have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hm_n : P.m ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
      have hr_odd : Odd r := odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hr_m) hm_n)
      exact ⟨hr_p, by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega,
        (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)⟩
    have hq₁_le : q₁ ≤ R_max := by
      obtain ⟨c₁, hc₁_ge1, hσ₁⟩ := hpow r₁ hr₁_V
      obtain ⟨c₂, hc₂_ge1, hσ₂⟩ := hpow r₂ hr₂_V
      have hcase_ge2 : ∀ {r c : ℕ}, r ∈ V_out → 2 ≤ c →
          σ 1 (r ^ (2 * P.m.factorization r)) = q₁ ^ c → q₁ ≤ R_max := by
        intro r c hr hc2 hσ
        obtain ⟨hr_p, hr_ge3, her_ge1⟩ := hinfo r hr
        rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
        · rcases (by have := hr_p.eq_two_or_odd; omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
          · rcases (sq_sigma_three_pow_even_iff.mp hσ) with ⟨h0, _⟩ | ⟨_, h11⟩
            · omega
            · rw [h11]; exact hR_ge11
          · exfalso
            exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ)
        · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
          have hq_le_rq : (q₁ : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left q₁ hr_p.pos
          exact le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hq_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
      by_cases h1 : 2 ≤ c₁
      · exact hcase_ge2 hr₁_V h1 hσ₁
      · by_cases h2 : 2 ≤ c₂
        · exact hcase_ge2 hr₂_V h2 hσ₂
        · have hc1_1 : c₁ = 1 := by omega
          have hc2_1 : c₂ = 1 := by omega
          rw [hc1_1, pow_one] at hσ₁; rw [hc2_1, pow_one] at hσ₂
          obtain ⟨hr₁_p, hr₁_ge3, he₁_ge1⟩ := hinfo r₁ hr₁_V
          obtain ⟨hr₂_p, hr₂_ge3, he₂_ge1⟩ := hinfo r₂ hr₂_V
          have he_ne : P.m.factorization r₁ ≠ P.m.factorization r₂ := by
            intro heq
            have hσ_eq : σ 1 (r₁ ^ (2 * P.m.factorization r₁)) = σ 1 (r₂ ^ (2 * P.m.factorization r₁)) := by
              rw [hσ₁, ← hσ₂, heq]
            rw [sigma_one_prime_pow hr₁_p, sigma_one_prime_pow hr₂_p] at hσ_eq
            rcases lt_or_gt_of_ne hr12 with hlt | hgt
            · have hstrict : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i <
                  ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i :=
                Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i)
                  ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩
              omega
            · have hstrict : ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₂ ^ i <
                  ∑ i ∈ Finset.range (2 * P.m.factorization r₁ + 1), r₁ ^ i :=
                Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hgt.le i)
                  ⟨1, Finset.mem_range.mpr (by omega), by simpa using hgt⟩
              omega
          rcases lt_or_gt_of_ne he_ne with hlt | hgt
          · have hg := hGoorm hr₂_p hr₁_p hr₂_ge3 hr₁_ge3
              ⟨P.m.factorization r₁, rfl⟩ ⟨P.m.factorization r₂, rfl⟩ (by omega) (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ₂) (by simpa only [Nat.add_sub_cancel] using hσ₁)
            exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
          · have hg := hGoorm hr₁_p hr₂_p hr₁_ge3 hr₂_ge3
              ⟨P.m.factorization r₂, rfl⟩ ⟨P.m.factorization r₁, rfl⟩ (by omega) (by omega)
              (by simpa only [Nat.add_sub_cancel] using hσ₁) (by simpa only [Nat.add_sub_cancel] using hσ₂)
            exact le_trans (le_trans (Nat.cast_le.mp (le_trans hg.le (Nat.le_ceil _))) (le_max_left _ _)) (le_max_left _ _)
    have hV_sub : V_out ⊆ Finset.range (R_max + 1) := by
      intro r hr; rw [Finset.mem_range]
      obtain ⟨hr_p, hr_ge3, her_ge1⟩ := hinfo r hr
      obtain ⟨c, hc_ge1, hσ⟩ := hpow r hr
      rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc3
      · rw [pow_one] at hσ
        have hr_lt : r < q₁ := by
          have h1 : r < r ^ (2 * P.m.factorization r) := by
            have := Nat.pow_lt_pow_right hr_p.one_lt (by omega : 1 < 2 * P.m.factorization r)
            simpa only [pow_one] using this
          have h2 : r ^ (2 * P.m.factorization r) < σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
            have hs : 0 < ∑ i ∈ Finset.range (2 * P.m.factorization r), r ^ i :=
              Finset.sum_pos (fun i _ ↦ pow_pos hr_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
            omega
          omega
        omega
      · rcases (by have := hr_p.eq_two_or_odd; omega : r = 3 ∨ 5 ≤ r) with rfl | hr5
        · omega
        · exfalso
          exact no_sq_sigma_prime_pow_even_of_prime_ge_five hr_p hr5 ⟨P.m.factorization r, rfl⟩ (by omega)
            (by simpa only [Nat.add_sub_cancel] using hσ)
      · have hnl := (nagell_ljunggren_sigma_abc_bound K hABC hr_p hr_ge3 hq₁_p hq₁_ge3 her_ge1 hc3 hσ).2
        have hr_le_rq : (r : ℝ) ≤ ((r * q₁ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right r hq₁_p.pos
        have hr_le : r ≤ R_max := le_trans (Nat.cast_le.mp (le_trans (lt_of_le_of_lt hr_le_rq hnl).le (Nat.le_ceil _))) (le_max_right _ _)
        omega
    have hV_le : V_out.card ≤ R_max := by
      have h0_not : 0 ∉ V_out := fun h0 ↦ (hinfo 0 h0).1.ne_zero rfl
      have h3 := Finset.card_le_card (Finset.subset_erase.mpr ⟨hV_sub, h0_not⟩)
      have h4 : ((Finset.range (R_max + 1)).erase 0).card = R_max := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)), Finset.card_range]; omega
      omega
    exact lt_of_lt_of_le hNiel (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_lt_of_le hNiel (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem all_extra_pow_q1_of_not_q0_not_q2_e1
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (q : Fin 3 → ℕ) (i₀ j₁ j₂ : Fin 3)
    (hα1 : P.α = 1)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))))
    (hj1_ne : j₁ ≠ i₀) (hj2_ne : j₂ ≠ i₀) (hj12 : j₁ ≠ j₂)
    (hno0 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
    (hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r)))) :
    ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = (q j₁) ^ c := by
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have hd_p : P.index = eulerGeneratorCofactor P (q i₀) *
      ∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t)) := by
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
    have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
      have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
      conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
    have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
      rw [hm2]; exact sigma_prod_prime_pows_e1 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
    have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
    have hσ0 : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) = eulerGeneratorCofactor P (q i₀) * P.p := by
      have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
      rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0]; ring)
  intro r hr
  have hrm := (Finset.mem_sdiff.mp hr).1; have hrnd := (Finset.mem_sdiff.mp hr).2
  have hr_p := Nat.prime_of_mem_primeFactors hrm
  have her1 : 1 ≤ P.m.factorization r := (hr_p.dvd_iff_one_le_factorization (m_pos_e1 P).ne').mp (Nat.dvd_of_mem_primeFactors hrm)
  set S := σ 1 (r ^ (2 * P.m.factorization r))
  have hS_pos : 0 < S := sigma_pp_pos_e1 hr_p _
  have hS_gt1 : 1 < S := by
    have h1 : r ^ (2 * P.m.factorization r) < S := by
      dsimp only [S]; rw [sigma_one_prime_pow hr_p, Finset.sum_range_succ]
      have hs : 0 < ∑ j ∈ Finset.range (2 * P.m.factorization r), r ^ j :=
        Finset.sum_pos (fun j _ ↦ pow_pos hr_p.pos j) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    have h2 : 2 ≤ r ^ (2 * P.m.factorization r) := le_trans hr_p.two_le (Nat.le_self_pow (by omega) r)
    omega
  have hr_ne_q0 : r ≠ q i₀ := fun heq ↦ hrnd (heq ▸ hq_d i₀)
  have hS_dvd_d : S ∣ P.index := by
    rw [hd_p]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hr_ne_q0, hrm⟩)) _
  have hpf_sub : S.primeFactors ⊆ {q j₁} := by
    intro x hx
    have hxp := Nat.prime_of_mem_primeFactors hx; have hxd := Nat.dvd_of_mem_primeFactors hx
    have hxd_d : x ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hxp, dvd_trans hxd hS_dvd_d, (index_pos_e1 P).ne'⟩
    rw [← hq_img, Finset.mem_image] at hxd_d
    obtain ⟨idx, _, rfl⟩ := hxd_d
    have hcases : idx = i₀ ∨ idx = j₁ ∨ idx = j₂ := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso; exact hno0 r hrm hrnd hxd
    · exact Finset.mem_singleton_self _
    · exfalso; exact hno2 r hrm hrnd hxd
  have hpf_eq : S.primeFactors = {q j₁} := by
    have hne_pf : S.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hS_gt1
    exact (Finset.subset_singleton_iff.mp hpf_sub).resolve_left (Finset.ne_empty_iff_nonempty.mpr hne_pf)
  refine ⟨S.factorization (q j₁), ?_, ?_⟩
  · exact ((hq_p j₁).dvd_iff_one_le_factorization hS_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors (hpf_eq ▸ Finset.mem_singleton_self _))
  · have hprod := Nat.prod_factorization_pow_eq_self hS_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
    exact hprod.symm

/-- 18. **THÉORÈME MAÎTRE `T17-E` — FERMETURE 100 % DE `ω(d) = 3` SOUS `JointRadicalBoundStmt` SEUL (ZÉRO `Poly_plane` !)** :
assemble `T17-B`, `T17-D` (`k=3`), `T17-C` (`Part 1, 2, 3`), `Step 6`, `Step 7–8`, `LockCEoGeThreeComplete`
et `LockCEoTwoComplete` pour fermer `P.α = 1 ∧ omega P.index = 3` pour TOUS `e₀ ≥ 1, g ≥ 1, e₁, e₂ ≥ 1`. -/
theorem lock_c_omega_three_complete_of_joint_radical
    (hJ : JointRadicalBoundStmt) :
    ∃ (Poly_B3 : MvPolynomial (Fin 3) ℚ) (Poly_A3 : MvPolynomial (Fin 4) ℚ) (B_fin : ℕ),
      Poly_B3 ≠ 0 ∧ Poly_A3 ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B3 ≠ 0 →
        (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A3 ≠ 0) →
        n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨P_ge3, _, B_ge3, hP_ge3_ne, _, hge3⟩ := lock_c_any_k_e0_ge_three_of_joint_radical hJ 3
  obtain ⟨P_e2B, P_e2A, B_e2, hP_e2B_ne, hP_e2A_ne, he2⟩ := lock_c_any_k_e0_two_complete_of_joint_radical hJ 3
  obtain ⟨P_A1, _, B_A1, hPA1_ne, _, hA1⟩ := lock_c_any_k_e0_one_extra_v_prime_of_joint_radical hJ 3
  obtain ⟨P_C1, _, B_C1, hPC1_ne, _, hC1_fn⟩ := lock_c_any_k_e0_one_single_high_exp_of_joint_radical hJ 3
  obtain ⟨P_C2, _, B_C2, hPC2_ne, _, hC2_fn⟩ := lock_c_any_k_e0_one_pair_high_exp_of_joint_radical hJ 3
  obtain ⟨P_C3, _, B_C3, hPC3_ne, _, hC3_fn⟩ := lock_c_omega_three_e0_one_e2_two_a2_two_of_joint_radical hJ
  obtain ⟨P_S6, _, B_S6, hPS6_ne, _, hS6⟩ := lock_c_omega_three_e0_one_extra_q2_of_joint_radical hJ
  obtain ⟨B_S78, hS78⟩ := lock_c_any_k_all_extra_pow_prime_nielsen_bound K hABC 3 (goormaghtigh_complete_abc_bound K hABC)
  set Poly_B3 : MvPolynomial (Fin 3) ℚ := P_ge3 * P_e2B * P_C1 * P_C2 * P_C3
  set Poly_A3 : MvPolynomial (Fin 4) ℚ := P_e2A * P_A1 * P_S6
  set B_Niel20 : ℕ := nielsenCap_e1 20
  set B_fin : ℕ := max (max (max B_ge3 B_e2) (max B_A1 B_C1)) (max (max B_C2 B_C3) (max (max B_S6 B_S78) B_Niel20))
  refine ⟨Poly_B3, Poly_A3, B_fin,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hP_ge3_ne hP_e2B_ne) hPC1_ne) hPC2_ne) hPC3_ne,
    mul_ne_zero (mul_ne_zero hP_e2A_ne hPA1_ne) hPS6_ne,
    fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hneB hneA ↦ ?_⟩
  have hneB_s : MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_ge3 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_e2B ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C1 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C2 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) P_C3 ≠ 0 := by
    dsimp only [Poly_B3] at hneB; simp only [map_mul, mul_ne_zero_iff] at hneB
    exact ⟨hneB.1.1.1.1, hneB.1.1.1.2, hneB.1.1.2, hneB.1.2, hneB.2⟩
  have hneA_s : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_e2A ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_A1 ≠ 0 ∧
      MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) P_S6 ≠ 0 := by
    intro r hrm hrnd; have h := hneA r hrm hrnd
    dsimp only [Poly_A3] at h; simp only [map_mul, mul_ne_zero_iff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ P.m.factorization (q i) := fun i ↦ (prime_mem_m_of_mem_index_e1 P (hq_d i)).2
  rcases (by have := he_pos i₀; omega : 3 ≤ P.m.factorization (q i₀) ∨ P.m.factorization (q i₀) = 2 ∨ P.m.factorization (q i₀) = 1) with he3 | he2_eq | he0
  · exact lt_of_lt_of_le (hge3 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he3 hneB_s.1).2.2.2
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · exact lt_of_lt_of_le (he2 n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he2_eq hneB_s.2.1
      (fun r hrm hrnd _ ↦ (hneA_s r hrm hrnd).1))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · by_cases hEx : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))
    · obtain ⟨r, hrm, hrnd, hdvd⟩ := hEx
      exact lt_of_lt_of_le (hA1 n hodd hperf P q i₀ r hα1 hq_inj hq_img hp_dvd he0 hrm hrnd hdvd (hneA_s r hrm hrnd).2.1).2
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · have hno_ex : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
        fun r hrm hrnd hd ↦ hEx ⟨r, hrm, hrnd, hd⟩
      obtain ⟨a, b, ha_ne, hb_ne, hab⟩ : ∃ a b : Fin 3, a ≠ i₀ ∧ b ≠ i₀ ∧ a ≠ b := by
        fin_cases i₀
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      obtain ⟨j₁, j₂, hj1_ne, hj2_ne, hj12, he_ord⟩ :
          ∃ j₁ j₂ : Fin 3, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧ P.m.factorization (q j₂) ≤ P.m.factorization (q j₁) := by
        rcases le_total (P.m.factorization (q b)) (P.m.factorization (q a)) with hle | hle
        · exact ⟨a, b, ha_ne, hb_ne, hab, hle⟩
        · exact ⟨b, a, hb_ne, ha_ne, hab.symm, hle⟩
      set e1 := P.m.factorization (q j₁); set e2 := P.m.factorization (q j₂)
      have he1_pos : 1 ≤ e1 := he_pos j₁; have he2_pos : 1 ≤ e2 := he_pos j₂
      have herase : Finset.univ.erase i₀ = ({j₁, j₂} : Finset (Fin 3)) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]; omega
      have hT17B_close : e1 + e2 ≤ 8 → n < B_fin := fun hsum8 ↦ by
        obtain ⟨_, hΩ_le, hn_lt⟩ := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 (hq_m i₀) hp_dvd
        have hsum_eq : ∑ x ∈ P.index.primeFactors, P.m.factorization x = 1 + e1 + e2 := by
          rw [← hq_img, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), herase, Finset.sum_pair hj12, he0]; omega
        have hΩ18 : bigOmega P.index + 2 ≤ 20 := by omega
        have hn20 : n < B_Niel20 := lt_of_lt_of_le hn_lt (pow_two_pow_four_le_e1 hΩ18)
        exact lt_of_lt_of_le hn20 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have ha_decomp : ((q i₀) ^ 2 ∣ σ 1 ((q j₁) ^ (2 * e1))) ∨
          ((q i₀) ∣ σ 1 ((q j₁) ^ (2 * e1)) ∧ (q i₀) ∣ σ 1 ((q j₂) ^ (2 * e2))) ∨
          ((q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ (2 * e2))) := by
        have hvd2 := (alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 (hq_m i₀) hp_dvd he0).2.2.1
        have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 (q i₀) (hq_m i₀) hp_dvd
        have hg_pos : 0 < eulerGeneratorCofactor P (q i₀) := hstruct.1
        have hcop_g : Nat.Coprime (eulerGeneratorCofactor P (q i₀)) (q i₀) := hstruct.2.2.2.1
        have hvg0 : (eulerGeneratorCofactor P (q i₀)).factorization (q i₀) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd ((hq_p i₀).coprime_iff_not_dvd.mp hcop_g.symm)
        have hd_prod : P.index = eulerGeneratorCofactor P (q i₀) *
            ∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t)) := by
          have hm2 : P.m ^ 2 = ∏ t ∈ P.m.primeFactors, t ^ (2 * P.m.factorization t) := by
            have hm_eq : ∏ t ∈ P.m.primeFactors, t ^ P.m.factorization t = P.m := by
              rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self (m_pos_e1 P).ne'
            conv_lhs => rw [← hm_eq, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [← pow_mul, mul_comm]
          have hσ_m2 : σ 1 (P.m ^ 2) = ∏ t ∈ P.m.primeFactors, σ 1 (t ^ (2 * P.m.factorization t)) := by
            rw [hm2]; exact sigma_prod_prime_pows_e1 _ _ (fun t ht ↦ Nat.prime_of_mem_primeFactors ht)
          have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m, hα1, pow_one]; ring
          have hσ0 : σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) = eulerGeneratorCofactor P (q i₀) * P.p := by
            have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
          exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos (by
            rw [← hσ_eq, hσ_m2, ← Finset.mul_prod_erase _ _ (hq_m i₀), hσ0]; ring)
        have hne_p : (∏ t ∈ P.m.primeFactors.erase (q i₀), σ 1 (t ^ (2 * P.m.factorization t))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht ↦
            (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne'
        have h1 : P.index.factorization (q i₀) =
            ∑ t ∈ P.m.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
          rw [hd_prod, Nat.factorization_mul hg_pos.ne' hne_p, add_apply, hvg0, zero_add,
            factorization_prod_apply_e1 _ _ (fun t ht ↦
              (sigma_pp_pos_e1 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ht)) _).ne') (q i₀)]
        have hsub : P.index.primeFactors.erase (q i₀) ⊆ P.m.primeFactors.erase (q i₀) := fun t ht ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, (prime_mem_m_of_mem_index_e1 P (Finset.mem_of_mem_erase ht)).1⟩
        have h2 : ∑ t ∈ P.m.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) =
            ∑ t ∈ P.index.primeFactors.erase (q i₀), (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
          symm; refine Finset.sum_subset hsub fun t ht ht_nd ↦ Nat.factorization_eq_zero_of_not_dvd
            (hno_ex t (Finset.mem_of_mem_erase ht) fun hd ↦ ht_nd (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, hd⟩))
        have himg_er : Finset.image q (Finset.univ.erase i₀) = P.index.primeFactors.erase (q i₀) := by
          rw [← hq_img]; ext x
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨fun h' ↦ hj (hq_inj (h.trans h')), ⟨j, h⟩⟩,
            fun ⟨hne_x, j, h⟩ ↦ ⟨j, fun h' ↦ hne_x (h.symm.trans (congrArg q h')), h⟩⟩
        have hsum2 : (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) +
            (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀) = 2 := by
          calc
            (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) +
                (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)
                = ∑ j ∈ Finset.univ.erase i₀, (σ 1 ((q j) ^ (2 * P.m.factorization (q j)))).factorization (q i₀) := by
                  rw [herase, Finset.sum_pair hj12]
            _ = ∑ t ∈ P.index.primeFactors.erase (q i₀),
                  (σ 1 (t ^ (2 * P.m.factorization t))).factorization (q i₀) := by
                  rw [← himg_er, Finset.sum_image (fun x _ y _ hxy ↦ hq_inj hxy)]
            _ = P.index.factorization (q i₀) := by rw [← h2, ← h1]
            _ = 2 := hvd2
        rcases (by omega : 2 ≤ (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) ∨
            (1 ≤ (σ 1 ((q j₁) ^ (2 * e1))).factorization (q i₀) ∧ 1 ≤ (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)) ∨
            2 ≤ (σ 1 ((q j₂) ^ (2 * e2))).factorization (q i₀)) with ha20 | ⟨ha1, ha2⟩ | ha02
        · left; exact ((hq_p i₀).pow_dvd_iff_le_factorization (sigma_pp_pos_e1 (hq_p j₁) _).ne').mpr ha20
        · right; left
          exact ⟨((hq_p i₀).dvd_iff_one_le_factorization (sigma_pp_pos_e1 (hq_p j₁) _).ne').mpr ha1,
            ((hq_p i₀).dvd_iff_one_le_factorization (sigma_pp_pos_e1 (hq_p j₂) _).ne').mpr ha2⟩
        · right; right; exact ((hq_p i₀).pow_dvd_iff_le_factorization (sigma_pp_pos_e1 (hq_p j₂) _).ne').mpr ha02
      by_cases hsum8 : e1 + e2 ≤ 8
      · exact hT17B_close hsum8
      · have he1_ge3 : 3 ≤ e1 := by omega
        rcases ha_decomp with ha20 | ⟨ha1, ha2⟩ | ha02
        · exact lt_of_lt_of_le (hC1_fn n hodd hperf P q i₀ j₁ hα1 hq_inj hq_img hp_dvd he0 hj1_ne he1_ge3 ha20 hneB_s.2.2.1).2
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        · by_cases he2_ge2 : 2 ≤ e2
          · have hpair : 3 * (e1 + e2) < 2 * e1 * e2 := by
              rcases (by omega : e2 = 2 ∨ 3 ≤ e2) with h2 | h3 <;> nlinarith
            exact lt_of_lt_of_le (hC2_fn n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
              ha1 ha2 hpair hneB_s.2.2.2.1).2
              (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          · have he2_eq1 : e2 = 1 := by omega
            by_cases hEx2 : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))
            · obtain ⟨r, hrm, hrnd, hq2d⟩ := hEx2
              have ha_in : (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 2) ∨
                  (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2)) :=
                Or.inr ⟨ha1, by simpa only [he2_eq1] using ha2⟩
              exact lt_of_lt_of_le (hS6 n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
                he1_ge3 he2_eq1 ha_in hrm hrnd hq2d (hneA_s r hrm hrnd).2.2).2
                (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · have hω3 : omega P.index = 3 := by
                unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
              have hq1_odd : Odd (q j₁) := by
                have hm_n : P.m ∣ n := by
                  conv_rhs => rw [P.hn_eq]
                  exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
                exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m j₁)) hm_n)
              have hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
                fun r hrm hrnd hd ↦ hEx2 ⟨r, hrm, hrnd, hd⟩
              have hall_pow := all_extra_pow_q1_of_not_q0_not_q2_e1 hodd hperf P q i₀ j₁ j₂ hα1 hq_img hp_dvd
                hj1_ne hj2_ne hj12 hno_ex hno2
              exact lt_of_lt_of_le (hS78 n hodd hperf P (q j₁) hα1 hω3 (hq_p j₁) hq1_odd hall_pow)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · rcases (by omega : 3 ≤ e2 ∨ e2 = 2 ∨ e2 = 1) with he2_3 | he2_2 | he2_1
          · exact lt_of_lt_of_le (hC1_fn n hodd hperf P q i₀ j₂ hα1 hq_inj hq_img hp_dvd he0 hj2_ne he2_3 ha02 hneB_s.2.2.1).2
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
          · exact lt_of_lt_of_le (hC3_fn n hodd hperf P q i₀ j₁ j₂ hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
              (by omega) he2_2 (by simpa only [he2_2] using ha02) hneB_s.2.2.2.2).2
              (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
          · by_cases hEx2 : ∃ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors ∧ q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))
            · obtain ⟨r, hrm, hrnd, hq2d⟩ := hEx2
              have ha_in : (q i₀) ^ 2 ∣ σ 1 ((q j₂) ^ 2) ∨
                  (q i₀ ∣ σ 1 ((q j₁) ^ (2 * P.m.factorization (q j₁))) ∧ q i₀ ∣ σ 1 ((q j₂) ^ 2)) :=
                Or.inl (by simpa only [he2_1] using ha02)
              exact lt_of_lt_of_le (hS6 n hodd hperf P q i₀ j₁ j₂ r hα1 hq_inj hq_img hp_dvd he0 hj1_ne hj2_ne hj12
                he1_ge3 he2_1 ha_in hrm hrnd hq2d (hneA_s r hrm hrnd).2.2).2
                (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · have hω3 : omega P.index = 3 := by
                unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
              have hq1_odd : Odd (q j₁) := by
                have hm_n : P.m ∣ n := by
                  conv_rhs => rw [P.hn_eq]
                  exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
                exact odd_of_dvd_odd_e1 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_m j₁)) hm_n)
              have hno2 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → ¬ (q j₂ ∣ σ 1 (r ^ (2 * P.m.factorization r))) :=
                fun r hrm hrnd hd ↦ hEx2 ⟨r, hrm, hrnd, hd⟩
              have hall_pow := all_extra_pow_q1_of_not_q0_not_q2_e1 hodd hperf P q i₀ j₁ j₂ hα1 hq_img hp_dvd
                hj1_ne hj2_ne hj12 hno_ex hno2
              exact lt_of_lt_of_le (hS78 n hodd hperf P (q j₁) hα1 hω3 (hq_p j₁) hq1_odd hall_pow)
                (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- 19. **Pont `AssemblyStatusV7 → V8`** : `g = 1 → K_d < omega P.index` ET `1 < g → 3 ≤ omega P.index → 4 ≤ omega P.index`
(au-delà du plafond `e₀ = 1` de `AssemblyStatusV7`, sous `JointRadicalBoundStmt` seul, ZÉRO `Poly_plane` !). -/
theorem assembly_v7_e0_one_omega_three_bridge
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly_B : ∀ k, MvPolynomial (Fin k) ℚ) (Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ) (B : ℕ),
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        (k ≤ K_d → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
        (k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        (k = 3 → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
        (k = 3 → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
          MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
        B ≤ n →
        (eulerGeneratorCofactor P (q i₀) = 1 → K_d < omega P.index) ∧
        (1 < eulerGeneratorCofactor P (q i₀) → 3 ≤ omega P.index →
          4 ≤ omega P.index ∧ (omega P.index ≤ K_d → P.m.factorization (q i₀) = 1)) := by
  classical
  obtain ⟨P3, B3e, hP3_ne, h3⟩ := lock_c_bounded_omega_d_e0_ge_three_uniform_bound hJ K_d
  obtain ⟨P2B, P2A, B2e, hP2B_ne, hP2A_ne, h2⟩ := lock_c_bounded_omega_d_e0_two_uniform_bound hJ K_d
  obtain ⟨P1B, P1A, B1e, hP1B_ne, hP1A_ne, h1⟩ := lock_c_bounded_omega_d_e0_one_g1_uniform_bound hJ K_d
  obtain ⟨PW3B, PW3A, BW3, hPW3B_ne, hPW3A_ne, hW3⟩ := lock_c_omega_three_complete_of_joint_radical hJ
  let Poly_B : ∀ k, MvPolynomial (Fin k) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (P3 3 * P2B 3 * P1B 3 * PW3B) else P3 k * P2B k * P1B k
  let Poly_A : ∀ k, MvPolynomial (Fin (k + 1)) ℚ := fun k ↦
    if hk : k = 3 then hk ▸ (P2A 3 * P1A 3 * PW3A) else P2A k * P1A k
  set B : ℕ := max (max B3e B2e) (max B1e BW3)
  refine ⟨Poly_B, Poly_A, B, ?_, ?_, fun n ho hp P k q i₀ hα1 hq_inj hq_img hp_dvd hneB hneA hneB3 hneA3 hBn ↦ ?_⟩
  · intro k; dsimp only [Poly_B]; split_ifs with hk
    · subst hk; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hP3_ne 3) (hP2B_ne 3)) (hP1B_ne 3)) hPW3B_ne
    · exact mul_ne_zero (mul_ne_zero (hP3_ne k) (hP2B_ne k)) (hP1B_ne k)
  · intro k; dsimp only [Poly_A]; split_ifs with hk
    · subst hk; exact mul_ne_zero (mul_ne_zero (hP2A_ne 3) (hP1A_ne 3)) hPW3A_ne
    · exact mul_ne_zero (hP2A_ne k) (hP1A_ne k)
  · have hω_eq : omega P.index = k := by
      unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hsplitB : k ≤ K_d →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P3 k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P2B k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (P1B k) ≠ 0 := by
      intro hk_le
      have h := hneB hk_le; dsimp only [Poly_B] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
      · simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1, h.1.2, h.2⟩
    have hsplitA : k ≤ K_d → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P2A k) ≠ 0 ∧
        MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (P1A k) ≠ 0 := by
      intro hk_le r hrm hrnd
      have h := hneA hk_le r hrm hrnd; dsimp only [Poly_A] at h
      split_ifs at h with hk3
      · subst hk3; simp only [map_mul, mul_ne_zero_iff] at h; exact ⟨h.1.1, h.1.2⟩
      · simp only [map_mul, mul_ne_zero_iff] at h; exact h
    have he0_eq1 : k ≤ K_d → P.m.factorization (q i₀) = 1 := by
      intro hk_le
      have hq₀_d : q i₀ ∈ P.index.primeFactors := by rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i₀)
      have he0_ge1 : 1 ≤ P.m.factorization (q i₀) := (prime_mem_m_of_mem_index_e1 P hq₀_d).2
      by_contra hne1
      rcases (by omega : P.m.factorization (q i₀) = 2 ∨ 3 ≤ P.m.factorization (q i₀)) with he2 | he3
      · have hlt := h2 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd he2
          (hsplitB hk_le).2.1 (fun r hrm hrnd _ ↦ (hsplitA hk_le r hrm hrnd).1)
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_left _ _))
        omega
      · have hlt := h3 n ho hp P k q i₀ hα1 hk_le hq_inj hq_img hp_dvd he3 (hsplitB hk_le).1
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_left _ _))
        omega
    constructor
    · intro hg1
      by_contra hle; rw [hω_eq] at hle; push Not at hle
      have he1 := he0_eq1 hle
      have hlt := h1 n ho hp P k q i₀ hα1 hle hq_inj hq_img hp_dvd he1 hg1
        (hsplitB hle).2.2 (fun r hrm hrnd _ ↦ (hsplitA hle r hrm hrnd).2)
      have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_left _ _) (le_max_right _ _))
      omega
    · intro _ hω3
      constructor
      · by_contra hlt4; rw [hω_eq] at hω3 hlt4
        have hk3 : k = 3 := by omega
        subst hk3
        have hB3 := hneB3 rfl; dsimp only [Poly_B] at hB3
        simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at hB3
        have hA3 : ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) PW3A ≠ 0 := by
          intro r hrm hrnd
          have h := hneA3 rfl r hrm hrnd; dsimp only [Poly_A] at h
          simp only [↓reduceDIte, map_mul, mul_ne_zero_iff] at h; exact h.2
        have hlt := hW3 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd hB3.2 hA3
        have : n < B := lt_of_lt_of_le hlt (le_trans (le_max_right _ _) (le_max_right _ _))
        omega
      · intro hk_le; exact he0_eq1 (hω_eq ▸ hk_le)

/-- 20. Filtre anti-*spoof* `100 % ℕ` pour `LockCEoOneDeep.lean`. -/
theorem descartesSpoof_and_eo_one_deep_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ 22021 + 1 = 2 * 91 * 11 ^ 2 ∧
      (198585576189 : ℕ) < 2 ^ (4 ^ 6)) ∧
    (14 * 3578 - 1350 * 9 > 14 * 2708 ∧ 24 ^ 50 < (24 ^ 17) ^ 3) := by
  have h1 := descartesSpoof_and_eo_two_complete_filter.1
  refine ⟨⟨h1.1, h1.2.1⟩, ⟨by decide, by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · calc
      (198585576189 : ℕ) < 2 ^ 40 := by decide
      _ ≤ 2 ^ (4 ^ 6) := Nat.pow_le_pow_right (by decide) (by decide)
  · rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide)

end Strategy.Proofs
