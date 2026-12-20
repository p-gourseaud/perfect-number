module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCJointRadical
public import Strategy.Proofs.LockCOmegaGeThreeTight

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lock C (`P.α = 1`, `3 ≤ e₀` & bonus `e₀ = 2`) — Universal 3E+ breakthrough under `JointRadicalBoundStmt` alone

Full formalization in Lean 4 (`v4.37.0`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `instance` [`IMP-06`], strictly anti-`IMP-12`) of the `T14a.2` breakthroughs:

- **Block 1 (`alpha_one_eq1_cofactor_abc_bound`, `lock_c_mixed_eq2_jrb_pow2N_master`)**:
  mixed `Fin k` system replacing the equation for `q₀` by the reduced equation `Eq2 / G`
  (`a₀' + b₀' = c₀'`), coupled with `Eq1` for every integer `N ≥ 2` with **100% integer** exponents.
- **Block 2 — 3E+ breakthrough (`N = 44`)**:
  - `lock_c_any_k_e0_ge_three_effective_abc_and_joint_radical` and
    `lock_c_any_k_e0_ge_three_of_joint_radical` (**under `JointRadicalBoundStmt` ALONE**, via
    `exists_effective_abc_of_jointRadicalBound`): for **ALL `k`, ALL `q₀` (even `q₀ < q_max`),
    ALL `3 ≤ e₀`, ALL `e_j ≥ 1`, ALL `g ≥ 1` (including `g = 1` and `1 < g_unram`)**:
    **`(radical P.index : ℝ) < M ^ 6`**, **`q₀ ^ (2 * e₀ + 1) < M ^ 42`**, **`B < M ^ 6`**, and `n < B_fin`;
  - `lock_c_bounded_omega_d_e0_ge_three_uniform_bound`: uniform envelope `k ≤ K_d` lowering
    the Part B ceiling from `e₀ ≤ 4` (V5) / `e₀ ≤ 3` (`T13b`) to **`e₀ ≤ 2`**!
- **Block 3 — Bonus `e₀ = 2` under `JointRadicalBoundStmt` ALONE**:
  - `lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical` (`N = 150`, all `g ≥ 1`,
    `∃ j ≠ i₀, 2 ≤ e_j ∧ (q₀ < q_j ∨ q₀ ∣ σ(q_j ^ (2 * e_j)))` ⇒ `rad(d) < 2 ^ 13 * M ^ 30 ∧ n < B_fin`);
  - `lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical` (`N = 26`, `g = 1`, without `Eq1`,
    `∃ j ≠ i₀, q₀ < q_j ∨ q₀ ∣ σ(q_j ^ (2 * e_j))` [even `e_j = 1`!] ⇒ `rad(d) < 8 * M ^ 7 ∧ n < B_fin`).
- **Block 4 — Pure `ℕ` closure (Part A, 0 `abc`, 0 `Poly = 0`) & anti-*spoof* filter**:
  `alpha_one_omega_three_e1_one_e2_two_b1_phi3_impossible` and `descartesSpoof_and_eo_ge_three_complete_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Canonical `@[expose]` point and private helpers (`_e3`) -/

/-- Canonical evaluation point `Fin k → ℚ` of the mixed `3E+` system: coordinate `i₀` equals the
ratio `(g(q₀ - 1) - 1) / (2 g (q₀ - 1) s v²)` from `Eq2` (invariant under division by `G`), and
coordinates `i ≠ i₀` equal `1 / q_i ^ (2 e_i + 1)`. -/
@[expose] def mixedEq2EvalPoint {n k : ℕ} (P : OddPerfectParams n)
    (q : Fin k → ℕ) (i₀ : Fin k) : Fin k → ℚ :=
  fun i ↦
    if i = i₀ then
      let q₀ := q i₀
      let g := eulerGeneratorCofactor P q₀
      ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℚ)
    else
      (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))

private theorem m_pos_e3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_e3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_e3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_e3 {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem prime_dvd_prod_iff_e3 {ι : Type*} (s : Finset ι) (f : ι → ℕ) {r : ℕ}
    (hr : r.Prime) : r ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty, hr.not_dvd_one, Finset.notMem_empty, false_and, exists_false]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hr.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

private theorem radical_le_of_prime_dvd_e3 {a M : ℕ} (hM : 0 < M)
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

private theorem prime_mem_m_of_mem_index_e3 {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hq_m : q ∣ P.m := hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hq_p, hq_m, (m_pos_e3 P).ne'⟩,
    (hq_p.dvd_iff_one_le_factorization (m_pos_e3 P).ne').mp hq_m⟩

private theorem sigma_other_dvd_index_e3 {n q₀ q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq : q ∈ P.m.primeFactors) (hne : q ≠ q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_e3 P).ne'
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
  set a₀ := 2 * P.m.factorization q₀
  set a := 2 * P.m.factorization q
  have hfact₀ : (P.m ^ 2).factorization q₀ = a₀ := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hfact : (P.m ^ 2).factorization q = a := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd₀ : q₀ ^ a₀ ∣ P.m ^ 2 := by rw [← hfact₀]; exact Nat.ordProj_dvd (P.m ^ 2) q₀
  have hdvd : q ^ a ∣ P.m ^ 2 := by rw [← hfact]; exact Nat.ordProj_dvd (P.m ^ 2) q
  have hcop_qq₀ : Nat.Coprime (q₀ ^ a₀) (q ^ a) :=
    ((Nat.coprime_primes hq₀_p hq_p).mpr hne.symm).pow _ _
  have hprod_dvd : q₀ ^ a₀ * q ^ a ∣ P.m ^ 2 := hcop_qq₀.mul_dvd_of_dvd_of_dvd hdvd₀ hdvd
  set rest := (P.m ^ 2) / (q₀ ^ a₀ * q ^ a)
  have hsplit : P.m ^ 2 = (q₀ ^ a₀ * q ^ a) * rest := (Nat.mul_div_cancel' hprod_dvd).symm
  have hcop_rest : Nat.Coprime (q₀ ^ a₀ * q ^ a) rest := by
    have hcop0 : Nat.Coprime q₀ rest := by
      refine hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q₀ ^ (a₀ + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q ^ a * t, by rw [ht]; ring⟩
      have hle := (hq₀_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    have hcopq : Nat.Coprime q rest := by
      refine hq_p.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      rcases hd with ⟨t, ht⟩
      have hpow_dvd : q ^ (a + 1) ∣ P.m ^ 2 := by
        rw [hsplit, pow_succ]; exact ⟨q₀ ^ a₀ * t, by rw [ht]; ring⟩
      have hle := (hq_p.pow_dvd_iff_le_factorization hm2_ne).mp hpow_dvd
      omega
    exact (hcop0.pow_left a₀).mul_left (hcopq.pow_left a)
  have hσ_mul : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ a₀) * σ 1 (q ^ a) * σ 1 rest := by
    conv_lhs => rw [hsplit]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_qq₀]
  have hσ_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]
    rw [P.hsigma_m, hα1, pow_one]; ring
  rcases hp_dvd with ⟨k₀, hk₀⟩
  have hmul_eq : P.p * (k₀ * σ 1 (q ^ a) * σ 1 rest) = P.p * P.index := by
    rw [← hσ_eq, hσ_mul, hk₀]; ring
  have hdvd_d : k₀ * σ 1 (q ^ a) * σ 1 rest = P.index :=
    Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul_eq
  exact ⟨k₀ * σ 1 rest, by rw [← hdvd_d]; ring⟩

private theorem bound_n_of_rad_bound_e3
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

private theorem gr_sq_lt_e3
    {A₀ B₀ C₀ G a₀' R_joint R_bd g q₀ e₀ R' s v : ℕ}
    (hg_pos : 0 < g) (hq₀_pos : 0 < q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hR'_pos : 0 < R') (hs_pos : 0 < s) (hv_pos : 0 < v)
    (hA0_def : A₀ = g * (q₀ - 1) - 1)
    (hB0_def : B₀ = q₀ ^ (2 * e₀ + 1))
    (hC0_def : C₀ = 2 * g * (q₀ - 1) * s * v ^ 2)
    (hRbd_def : R_bd = a₀' * (q₀ - 1) * q₀ * R' ^ 2 * v)
    (h3g_lt : 3 * g < q₀ ^ (2 * e₀))
    (habc2_eq : A₀ + B₀ = C₀)
    (hA_eq : G * a₀' = A₀)
    (hR_joint_le : R_joint ≤ R_bd) :
    G ^ 2 * R_joint ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) := by
  have hB₀_pos : 0 < B₀ := by rw [hB0_def]; exact pow_pos hq₀_pos _
  have hA_lt : A₀ < g * (q₀ - 1) := by
    have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega)
    omega
  have hgv2_lt : g * (q₀ - 1) * v ^ 2 < B₀ := by
    have hC_lt2B : C₀ < 2 * B₀ := by
      have hgb : g * (q₀ - 1) < B₀ := by
        have h1 : g * (q₀ - 1) < 3 * g * q₀ := by
          have h1a : g * (q₀ - 1) < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
          have h1b : g * q₀ ≤ 3 * g * q₀ := by nlinarith
          exact lt_of_lt_of_le h1a h1b
        have h2 : 3 * g * q₀ < q₀ ^ (2 * e₀ + 1) := by
          rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_pos
        rw [hB0_def]; exact lt_trans h1 h2
      omega
    have h1 : 2 * (g * (q₀ - 1) * v ^ 2) ≤ C₀ := by
      rw [hC0_def]
      calc
        2 * (g * (q₀ - 1) * v ^ 2) = 2 * g * (q₀ - 1) * 1 * v ^ 2 := by ring
        _ ≤ 2 * g * (q₀ - 1) * s * v ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_pos)
    omega
  have hGa'_sq : G ^ 2 * a₀' ^ 2 < g ^ 2 * (q₀ - 1) ^ 2 := by
    rw [show G ^ 2 * a₀' ^ 2 = (G * a₀') ^ 2 by ring, hA_eq, ← mul_pow]
    exact Nat.pow_lt_pow_left hA_lt (by decide)
  have hq1_pos : 0 < q₀ - 1 := by omega
  calc
    G ^ 2 * R_joint ^ 2 ≤ G ^ 2 * R_bd ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR_joint_le 2)
    _ = (G ^ 2 * a₀' ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 := by rw [hRbd_def]; ring
    _ < (g ^ 2 * (q₀ - 1) ^ 2) * (q₀ - 1) ^ 2 * q₀ ^ 2 * R' ^ 4 * v ^ 2 := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hv_pos 2)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_right hGa'_sq (pow_pos hq1_pos 2)
    _ = g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * (g * (q₀ - 1) * v ^ 2) := by ring
    _ < g * (q₀ - 1) ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ :=
        Nat.mul_lt_mul_of_pos_left hgv2_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg_pos
          (pow_pos hq1_pos 3)) (pow_pos hq₀_pos 2)) (pow_pos hR'_pos 4))
    _ < g * q₀ ^ 3 * q₀ ^ 2 * R' ^ 4 * B₀ := by
        refine Nat.mul_lt_mul_of_pos_right ?_ hB₀_pos
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hR'_pos 4)
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos hq₀_pos 2)
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega : q₀ - 1 < q₀) (by decide)) hg_pos
    _ = g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) := by
        rw [hB0_def, show q₀ ^ (2 * e₀ + 6) = q₀ ^ 3 * q₀ ^ 2 * q₀ ^ (2 * e₀ + 1) by
          rw [← pow_add, ← pow_add]; congr 1; omega]; ring

/-! ### Block 1 — Parametric `Eq1` bound & mixed `Eq2` master inequality (`Fin k`, integer exponents) -/

/-- **[Block 1 — Thm 1: Parametric `Eq1` bound at `ε = 1 / N` (`1 ≤ N`)]**:
For every `1 ≤ N`, `(g : ℝ) ^ N < K (1 / N) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (2 * e₀ + N + 2)`. -/
theorem alpha_one_eq1_cofactor_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 1 ≤ N)
    {n q₀ e₀ g R' : ℕ} (P : OddPerfectParams n)
    (hq₀_p : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀) (hg_pos : 0 < g) (hR'_pos : 0 < R')
    (hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p)
    (hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R') :
    (g : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (2 * e₀ + N + 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / (N : ℝ)) hε_pos
  have heq1 : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ (2 * e₀ + 1) := by
    rw [← hσ_eq_gp]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_p (2 * e₀)
  have hb1_pos : 0 < (q₀ - 1) * (g * P.p) := Nat.mul_pos (by omega) (Nat.mul_pos hg_pos P.hp_prime.pos)
  have habc1 := hABC_ineq 1 ((q₀ - 1) * (g * P.p)) (q₀ ^ (2 * e₀ + 1))
    Nat.zero_lt_one hb1_pos heq1 (Nat.coprime_one_left _)
  set R₁ : ℕ := (q₀ - 1) * R' * P.p * q₀
  have hR₁_pos : 0 < R₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hR'_pos) P.hp_prime.pos) hq₀_p.pos
  have hrad1 : radical (1 * ((q₀ - 1) * (g * P.p)) * q₀ ^ (2 * e₀ + 1)) ≤ R₁ := by
    refine radical_le_of_prime_dvd_e3 hR₁_pos fun r hr hr_d ↦ ?_
    rw [one_mul] at hr_d
    rcases hr.dvd_mul.mp hr_d with hrb | hrq
    · rcases hr.dvd_mul.mp hrb with hr1 | hrgp
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1 R') P.p) q₀
      · rcases hr.dvd_mul.mp hrgp with hrg | hrp
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hrad_g_dvd r hr hrg) (q₀ - 1)) P.p) q₀
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrp ((q₀ - 1) * R')) q₀
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _
  have hgR1_lt : g * R₁ < R' * q₀ ^ (2 * e₀ + 2) := by
    have hgp_lt : (q₀ - 1) * (g * P.p) < q₀ ^ (2 * e₀ + 1) := by omega
    calc
      g * R₁ = ((q₀ - 1) * (g * P.p)) * (R' * q₀) := by dsimp only [R₁]; ring
      _ < q₀ ^ (2 * e₀ + 1) * (R' * q₀) := Nat.mul_lt_mul_of_pos_right hgp_lt (Nat.mul_pos hR'_pos hq₀_p.pos)
      _ = R' * q₀ ^ (2 * e₀ + 2) := by rw [pow_succ]; ring
  have hc1_lt : (q₀ : ℝ) ^ (2 * e₀ + 1) < K (1 / (N : ℝ)) * (R₁ : ℝ) ^ (1 + 1 / (N : ℝ)) := by
    have h1 := lt_of_lt_of_le habc1 (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hrad1 : (radical _ : ℝ) ≤ (R₁ : ℝ)) (by positivity)) hK_pos.le)
    simpa only [Nat.cast_pow] using h1
  have hN_pow := pow_lt_pow_left₀ hc1_lt (by positivity) (by omega : N ≠ 0)
  have hLN : ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ N = (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) := by rw [← pow_mul, mul_comm]
  have hRN : (K (1 / (N : ℝ)) * (R₁ : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N =
      K (1 / (N : ℝ)) ^ N * (R₁ : ℝ) ^ (N + 1) := by
    rw [mul_pow, ← Real.rpow_natCast ((R₁ : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg R₁)]
    have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rw [hLN, hRN] at hN_pow
  have hgR1_N1 : ((g : ℝ) * (R₁ : ℝ)) ^ (N + 1) < ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ (N + 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast hgR1_lt) (by positivity) (Nat.succ_ne_zero N)
  have hgN1 : (g : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (2 * e₀ + N + 2) := by
    have hg_rpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hq_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    have hcomb : (g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) <
        K (1 / (N : ℝ)) ^ N * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ (N + 1) := by
      calc
        (g : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (N * (2 * e₀ + 1))
            < (g : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R₁ : ℝ) ^ (N + 1)) :=
              mul_lt_mul_of_pos_left hN_pow (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * ((g : ℝ) * (R₁ : ℝ)) ^ (N + 1) := by rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left hgR1_N1 (by positivity)
    have hR_eq : K (1 / (N : ℝ)) ^ N * ((R' : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 2)) ^ (N + 1) =
        (K (1 / (N : ℝ)) ^ N * (R' : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ (2 * e₀ + N + 2)) *
          (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) := by
      rw [mul_pow, ← pow_mul]
      have hq_exp : (q₀ : ℝ) ^ ((2 * e₀ + 2) * (N + 1)) =
          (q₀ : ℝ) ^ (2 * e₀ + N + 2) * (q₀ : ℝ) ^ (N * (2 * e₀ + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hq_exp]; ring
    rw [hR_eq] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg_pos
  exact lt_of_le_of_lt (pow_le_pow_right₀ hg1 (Nat.le_succ N)) hgN1

/-- **[Block 1 — Thm 2: Mixed master inequality `★_JRB` (`Fin k`, integer `2 * N` exponents)]**:
Under `hJ : JointRadicalBoundStmt` at `η = 1 / N` (`2 ≤ N`), outside `Poly (mixedEq2EvalPoint P q i₀) = 0`:
`(q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) * P_rest ^ (2 * N - 2) < C ^ (2 * N) * g ^ N * R' ^ (4 * N) * q₀ ^ (N * (2 * e₀ + 6))`. -/
theorem lock_c_mixed_eq2_jrb_pow2N_master
    (hJ : JointRadicalBoundStmt) (k N : ℕ) (hN : 2 ≤ N) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let q₀ : ℕ := q i₀
        let g : ℕ := eulerGeneratorCofactor P q₀
        let R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
        let P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
        P.p ∣ σ 1 (q₀ ^ (2 * e i₀)) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e i₀ + 1)) * P_rest ^ (2 * N - 2) <
          C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e i₀ + 6)) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hbound⟩ := hJ k (1 / (N : ℝ)) (by positivity)
  refine ⟨Poly, C, hPoly_ne, hC_pos, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e₀ : ℕ := e i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).1
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
  have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
  have habc2_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hstruct.2.2.2.2.2.2.2.2.2.1
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R' := by
    intro r hr hrg
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrg hg_dvd_d, (index_pos_e3 P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q₀ := fun heq ↦ hr.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hrg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  set A₀ : ℕ := g * (q₀ - 1) - 1
  set B₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hB₀_pos : 0 < B₀ := pow_pos hq₀_p.pos (2 * e₀ + 1)
  set G : ℕ := Nat.gcd A₀ B₀
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₀ ha_ge1
  have hG_dvd_A : G ∣ A₀ := Nat.gcd_dvd_left A₀ B₀
  have hG_dvd_B : G ∣ B₀ := Nat.gcd_dvd_right A₀ B₀
  have hG_dvd_C : G ∣ C₀ := by rw [← habc2_eq]; exact dvd_add hG_dvd_A hG_dvd_B
  set a₀' : ℕ := A₀ / G
  set b₀' : ℕ := B₀ / G
  set c₀' : ℕ := C₀ / G
  have hA_eq : G * a₀' = A₀ := Nat.mul_div_cancel' hG_dvd_A
  have hB_eq : G * b₀' = B₀ := Nat.mul_div_cancel' hG_dvd_B
  have hC_eq : G * c₀' = C₀ := Nat.mul_div_cancel' hG_dvd_C
  have ha₀'_pos : 0 < a₀' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_A) hG_pos
  have hb₀'_pos : 0 < b₀' := Nat.div_pos (Nat.le_of_dvd hB₀_pos hG_dvd_B) hG_pos
  have habc'_eq : a₀' + b₀' = c₀' :=
    Nat.eq_of_mul_eq_mul_left hG_pos (by rw [mul_add, hA_eq, hB_eq, hC_eq]; exact habc2_eq)
  have hcop' : Nat.Coprime a₀' b₀' := Nat.coprime_div_gcd_div_gcd hG_pos
  let a : Fin k → ℕ := fun i ↦ if i = i₀ then a₀' else 1
  let b : Fin k → ℕ := fun i ↦ if i = i₀ then b₀' else (q i - 1) * σ 1 ((q i) ^ (2 * e i))
  let c : Fin k → ℕ := fun i ↦ if i = i₀ then c₀' else (q i) ^ (2 * e i + 1)
  have htriplets : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp only [a, b, c, ↓reduceIte]
      exact ⟨ha₀'_pos, hb₀'_pos, habc'_eq, hcop'⟩
    · simp only [a, b, c, hi, ↓reduceIte]
      have hqi2 := (hq_p i).two_le
      exact ⟨Nat.zero_lt_one, Nat.mul_pos (by omega) (sigma_pp_pos_e3 (hq_p i) (2 * e i)),
        one_add_pred_mul_sigma_one_prime_pow (hq_p i) (2 * e i), Nat.coprime_one_left _⟩
  have hne' : MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) Poly ≠ 0 := by
    have hpt : (fun i ↦ (a i : ℚ) / (c i : ℚ)) = mixedEq2EvalPoint P q i₀ := by
      ext i
      unfold mixedEq2EvalPoint
      by_cases hi : i = i₀
      · subst hi
        simp only [a, c, ↓reduceIte]
        have hG_q : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
        have hAq : (A₀ : ℚ) = (G : ℚ) * (a₀' : ℚ) := by exact_mod_cast hA_eq.symm
        have hCq : (C₀ : ℚ) = (G : ℚ) * (c₀' : ℚ) := by exact_mod_cast hC_eq.symm
        change (a₀' : ℚ) / (c₀' : ℚ) = (A₀ : ℚ) / (C₀ : ℚ)
        rw [hAq, hCq, mul_div_mul_left _ _ hG_q]
      · simp only [a, c, e, hi, ↓reduceIte, Nat.cast_one, Nat.cast_pow]
    rwa [hpt]
  set R_joint : ℕ := radical (∏ i : Fin k, a i * b i * c i)
  set R_bd : ℕ := a₀' * (q₀ - 1) * q₀ * R' ^ 2 * P.v
  have hR_joint_le : R_joint ≤ R_bd := by
    set M_rad : ℕ := a₀' * (q₀ - 1) * (∏ j ∈ Finset.univ.erase i₀, (q j - 1)) * (q₀ * R') * P.v
    have hM_rad_pos : 0 < M_rad :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha₀'_pos (by omega))
        (Finset.prod_pos fun j _ ↦ by have := (hq_p j).two_le; omega)) (Nat.mul_pos hq₀_p.pos hR'_pos)) P.hv_pos
    have h1 : R_joint ≤ M_rad := by
      refine radical_le_of_prime_dvd_e3 hM_rad_pos fun r hr hr_prod ↦ ?_
      obtain ⟨i, -, hr_i⟩ := (prime_dvd_prod_iff_e3 Finset.univ _ hr).mp hr_prod
      by_cases hi : i = i₀
      · subst hi; simp only [a, b, c, ↓reduceIte] at hr_i
        rcases hr.dvd_mul.mp hr_i with hrab | hrc'
        · rcases hr.dvd_mul.mp hrab with hra' | hrb'
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left hra' _) _) _) _
          · have hrb : r ∣ B₀ := dvd_trans hrb' ⟨G, by rw [mul_comm]; exact hB_eq.symm⟩
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hrb) R') _) _
        · have hrc : r ∣ C₀ := dvd_trans hrc' ⟨G, by rw [mul_comm]; exact hC_eq.symm⟩
          dsimp only [C₀] at hrc
          rcases hr.dvd_mul.mp hrc with hrc1 | hrv2
          · rcases hr.dvd_mul.mp hrc1 with hrc2 | hrs
            · rcases hr.dvd_mul.mp hrc2 with hr2g | hrq1
              · rcases hr.dvd_mul.mp hr2g with hr2 | hrg
                · have h2_q1 : 2 ∣ q₀ - 1 := by have := Nat.odd_iff.mp hq₀_odd; omega
                  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                    (dvd_mul_of_dvd_right (dvd_trans hr2 h2_q1) _) _) _) _
                · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                    (dvd_mul_of_dvd_right (hrad_g_dvd r hr hrg) q₀) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right hrq1 _) _) _) _
            · have hr_d : r ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left hrs (P.u ^ 2), (index_pos_e3 P).ne'⟩
              have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrv2) _
      · simp only [a, b, c, hi, ↓reduceIte, one_mul] at hr_i
        rcases hr.dvd_mul.mp hr_i with hrb | hrc
        · rcases hr.dvd_mul.mp hrb with hrq1 | hrσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (dvd_trans hrq1 (Finset.dvd_prod_of_mem (fun j ↦ q j - 1)
                (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))) _) _) _
          · have hσ_d := sigma_other_dvd_index_e3 P hα1 (hq_m i₀) (hq_m i) (fun h ↦ hi (hq_inj h)) hp_dvd
            have hr_d : r ∈ P.index.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_d, (index_pos_e3 P).ne'⟩
            have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
        · have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x)
            (Nat.mem_primeFactors.mpr ⟨hr, dvd_trans (hr.dvd_of_dvd_pow hrc)
              (Nat.dvd_of_mem_primeFactors (hq_d i)), (index_pos_e3 P).ne'⟩)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_rad _) _
    have hpred_le : ∏ j ∈ Finset.univ.erase i₀, (q j - 1) ≤ R' :=
      Finset.prod_le_prod fun j _ ↦ Nat.sub_le (q j) 1
    calc
      R_joint ≤ M_rad := h1
      _ ≤ a₀' * (q₀ - 1) * R' * (q₀ * R') * P.v := by
          dsimp only [M_rad]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpred_le))
      _ = R_bd := by dsimp only [R_bd]; ring
  have hGR_sq : G ^ 2 * R_joint ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6) :=
    gr_sq_lt_e3 hg_pos hq₀_p.pos hq₀_ge3 hR'_pos P.hs_pos P.hv_pos
      rfl rfl rfl rfl h3g_lt habc2_eq hA_eq hR_joint_le
  have hmain := hbound a b c (fun i ↦ (htriplets i).1) (fun i ↦ (htriplets i).2.1)
    (fun i ↦ (htriplets i).2.2.1) (fun i ↦ (htriplets i).2.2.2) hne'
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hP_rest_pos : 0 < P_rest := Finset.prod_pos fun j _ ↦ pow_pos (Nat.cast_pos.mpr (hq_p j).pos) _
  have hc_split : (∏ i : Fin k, (c i : ℝ)) = (c₀' : ℝ) * P_rest := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (c i : ℝ)) (Finset.mem_univ i₀)]
    simp only [c, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne_j : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    simp only [hne_j, ↓reduceIte, Nat.cast_pow]
  rw [hc_split] at hmain
  have hb_lt_c : (b₀' : ℝ) * P_rest < (c₀' : ℝ) * P_rest :=
    mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b₀' < c₀')) hP_rest_pos
  have h1_sub_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [sub_pos, div_lt_one hN_pos]; linarith
  have hstep_b : ((b₀' : ℝ) * P_rest) ^ (1 - 1 / (N : ℝ)) < C * (R_joint : ℝ) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow (by positivity) hb_lt_c h1_sub_pos) hmain
  have hpow2N := pow_lt_pow_left₀ hstep_b (by positivity) (by omega : 2 * N ≠ 0)
  have hL2N : (((b₀' : ℝ) * P_rest) ^ (1 - 1 / (N : ℝ))) ^ (2 * N) =
      (b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2) := by
    rw [← Real.rpow_natCast (_ ^ _) (2 * N), ← Real.rpow_mul (by positivity)]
    have hexp : (1 - 1 / (N : ℝ)) * ((2 * N : ℕ) : ℝ) = ((2 * N - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * N)]; push_cast; field_simp [hN_pos.ne']
    rw [hexp, Real.rpow_natCast, mul_pow]
  rw [hL2N, mul_pow] at hpow2N
  have hG_le : (G : ℝ) ^ (2 * N - 2) ≤ (G : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hG_pos) (by omega)
  have hGR_N : ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2) ^ N <
      ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6)) ^ N :=
    pow_lt_pow_left₀ (by exact_mod_cast hGR_sq) (by positivity) (by omega)
  have hG_b : (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) = (G : ℝ) ^ (2 * N - 2) * (b₀' : ℝ) ^ (2 * N - 2) := by
    have hnat : q₀ ^ ((2 * N - 2) * (2 * e₀ + 1)) = G ^ (2 * N - 2) * b₀' ^ (2 * N - 2) := by
      rw [← mul_pow, hB_eq]; dsimp only [B₀]; rw [← pow_mul, mul_comm]
    exact_mod_cast hnat
  have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  calc
    (q₀ : ℝ) ^ ((2 * N - 2) * (2 * e₀ + 1)) * P_rest ^ (2 * N - 2)
        = (G : ℝ) ^ (2 * N - 2) * ((b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) := by rw [hG_b]; ring
    _ ≤ (G : ℝ) ^ (2 * N) * ((b₀' : ℝ) ^ (2 * N - 2) * P_rest ^ (2 * N - 2)) :=
        mul_le_mul_of_nonneg_right hG_le (by positivity)
    _ < (G : ℝ) ^ (2 * N) * (C ^ (2 * N) * (R_joint : ℝ) ^ (2 * N)) :=
        mul_lt_mul_of_pos_left hpow2N (by positivity)
    _ = C ^ (2 * N) * ((G : ℝ) ^ 2 * (R_joint : ℝ) ^ 2) ^ N := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ < C ^ (2 * N) * ((g : ℝ) * (R' : ℝ) ^ 4 * (q₀ : ℝ) ^ (2 * e₀ + 6)) ^ N :=
        mul_lt_mul_of_pos_left hGR_N (by positivity)
    _ = C ^ (2 * N) * (g : ℝ) ^ N * (R' : ℝ) ^ (4 * N) * (q₀ : ℝ) ^ (N * (2 * e₀ + 6)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * e₀ + 6) N]; ring

/-! ### Block 2 — 3E+ breakthrough: UNIVERSAL closure for `3 ≤ e₀` (all `k, q₀, e_j, g`) -/

/-- **[Block 2 — Thm 3: 3E+ breakthrough under `JointRadicalBoundStmt` + `EffectiveABC` (`N = 44`)]**:
For every `k : ℕ`, there exist a single nonzero polynomial `Poly ∈ ℚ[X₀,…,X_{k-1}]`, `M ≥ 1`, and
`B_fin : ℕ` such that for every odd perfect number with `P.α = 1`, `ω(d) = k`, **every** `i₀ : Fin k`
with `P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀))`, **`3 ≤ e i₀`**, **all `e_j ≥ 1`**, and **all `g ≥ 1`**
(outside `Poly (mixedEq2EvalPoint P q i₀) = 0`):
`radical P.index < M ^ 6`, `q₀ ^ (2 * e₀ + 1) < M ^ 42`, `B < M ^ 6`, and `n < B_fin`. -/
theorem lock_c_any_k_e0_ge_three_effective_abc_and_joint_radical
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        3 ≤ e i₀ →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < M ^ 6 ∧
        ((q i₀ ^ (2 * e i₀ + 1) : ℕ) : ℝ) < M ^ 42 ∧
        ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) : ℕ) : ℝ) < M ^ 6 ∧
        n < B_fin := by
  classical
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 44 (by decide)
  set M : ℝ := max (max C (K (1 / 44))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 44) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 44) := (hABC (1 / 44) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e3 K hABC (Nat.ceil (M ^ 6))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set e₀ : ℕ := e i₀
  have he0' : 3 ≤ e₀ := he0
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R' := by
    intro r hr hrg
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrg hg_dvd_d, (index_pos_e3 P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q₀ := fun heq ↦ hr.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hrg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  have hEq2 := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2
  have hEq1 := alpha_one_eq1_cofactor_abc_bound K hABC 44 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
    hσ_eq_gp hrad_g_dvd
  norm_num only at hEq1
  have hC88K44 : C ^ 88 * K (1 / 44) ^ 44 ≤ M ^ 132 := by
    calc
      C ^ 88 * K (1 / 44) ^ 44 ≤ M ^ 88 * M ^ 44 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 88) (pow_le_pow_left₀ hK_pos.le hKM 44)
          (by positivity) (by positivity)
      _ = M ^ 132 := by rw [← pow_add]
  have hcomb : (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 <
      M ^ 132 * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
    calc
      (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86
          < C ^ 88 * (g : ℝ) ^ 44 * (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := hEq2
      _ < C ^ 88 * (K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)) *
            (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1 (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 88 * K (1 / 44) ^ 44) * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
          have hR_exp : (R' : ℝ) ^ 45 * (R' : ℝ) ^ 176 = (R' : ℝ) ^ 221 := by rw [← pow_add]
          have hq_exp : (q₀ : ℝ) ^ (2 * e₀ + 46) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6)) = (q₀ : ℝ) ^ (90 * e₀ + 310) := by
            rw [← pow_add, show (2 * e₀ + 46) + 44 * (2 * e₀ + 6) = 90 * e₀ + 310 by ring]
          calc
            C ^ 88 * (K (1 / 44) ^ 44 * (R' : ℝ) ^ 45 * (q₀ : ℝ) ^ (2 * e₀ + 46)) *
                (R' : ℝ) ^ 176 * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6))
                = (C ^ 88 * K (1 / 44) ^ 44) * ((R' : ℝ) ^ 45 * (R' : ℝ) ^ 176) *
                    ((q₀ : ℝ) ^ (2 * e₀ + 46) * (q₀ : ℝ) ^ (44 * (2 * e₀ + 6))) := by ring
            _ = (C ^ 88 * K (1 / 44) ^ 44) * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
                rw [hR_exp, hq_exp]
      _ ≤ M ^ 132 * (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC88K44 (by positivity)) (by positivity)
  have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310) := by
    have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
    have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
    positivity
  -- 1. `(radical P.index : ℝ) < M ^ 6`
  have hrad_lt : (radical P.index : ℝ) < M ^ 6 := by
    have hq0_low : (q₀ : ℝ) ^ 22 * (q₀ : ℝ) ^ (90 * e₀ + 310) ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
    have hR'_low : (R' : ℝ) ^ 22 * (R' : ℝ) ^ 221 ≤ P_rest ^ 86 := by
      rw [← pow_add]; dsimp only [R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    have hL : (radical P.index : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) ≤
        (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 := by
      have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
      rw [hrad_r, mul_pow]
      calc
        (q₀ : ℝ) ^ 22 * (R' : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310))
            = ((q₀ : ℝ) ^ 22 * (q₀ : ℝ) ^ (90 * e₀ + 310)) * ((R' : ℝ) ^ 22 * (R' : ℝ) ^ 221) := by ring
        _ ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 :=
            mul_le_mul hq0_low hR'_low (by positivity) (by positivity)
    have hlt : (radical P.index : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) <
        (M ^ 6) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) := by
      rw [show (M ^ 6) ^ 22 = M ^ 132 by ring]
      exact lt_of_le_of_lt hL (by simpa only [mul_assoc] using hcomb)
    exact lt_of_pow_lt_pow_left₀ 22 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  -- 2. `q₀ ^ (2 * e₀ + 1) < M ^ 42`
  have hq0_pow_lt : ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) < M ^ 42 := by
    have hR'_le : (R' : ℝ) ^ 221 ≤ P_rest ^ 86 := by
      dsimp only [R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    have hq_net : (q₀ : ℝ) ^ (82 * e₀ - 224) < M ^ 132 := by
      have hL : (q₀ : ℝ) ^ (82 * e₀ - 224) * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) ≤
          (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 := by
        have hqeq : (q₀ : ℝ) ^ (82 * e₀ - 224) * (q₀ : ℝ) ^ (90 * e₀ + 310) =
            (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) := by
          rw [← pow_add, show (82 * e₀ - 224) + (90 * e₀ + 310) = 86 * (2 * e₀ + 1) by omega]
        calc
          (q₀ : ℝ) ^ (82 * e₀ - 224) * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310))
              = ((q₀ : ℝ) ^ (82 * e₀ - 224) * (q₀ : ℝ) ^ (90 * e₀ + 310)) * (R' : ℝ) ^ 221 := by ring
          _ = (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * (R' : ℝ) ^ 221 := by rw [hqeq]
          _ ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 :=
              mul_le_mul_of_nonneg_left hR'_le (by positivity)
      exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hL (by simpa only [mul_assoc] using hcomb)) hpos_f.le
    have h22 : ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 22 < (M ^ 42) ^ 22 := by
      have h1 : ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 22 ≤ ((q₀ : ℝ) ^ (82 * e₀ - 224)) ^ 7 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
      have h2 : ((q₀ : ℝ) ^ (82 * e₀ - 224)) ^ 7 < (M ^ 132) ^ 7 :=
        pow_lt_pow_left₀ hq_net (by positivity) (by decide)
      have h3 : (M ^ 132) ^ 7 = (M ^ 42) ^ 22 := by
        rw [← pow_mul, ← pow_mul, show 132 * 7 = 42 * 22 by decide]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_eq h2 h3)
    simpa only [Nat.cast_pow] using lt_of_pow_lt_pow_left₀ 22 (by positivity) h22
  -- 3. `B = ∏_{j ≠ i₀} q_j ^ (2 e_j - 1) < M ^ 6`
  have hB_lt : ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) : ℕ) : ℝ) < M ^ 6 := by
    set B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    have hq_le : (q₀ : ℝ) ^ (90 * e₀ + 310) ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
    have hB_low : (B : ℝ) ^ 22 * (R' : ℝ) ^ 221 ≤ P_rest ^ 86 := by
      dsimp only [B, R', P_rest]; push_cast
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    have hL : (B : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) ≤
        (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 := by
      calc
        (B : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310))
            = (q₀ : ℝ) ^ (90 * e₀ + 310) * ((B : ℝ) ^ 22 * (R' : ℝ) ^ 221) := by ring
        _ ≤ (q₀ : ℝ) ^ (86 * (2 * e₀ + 1)) * P_rest ^ 86 :=
            mul_le_mul hq_le hB_low (by positivity) (by positivity)
    have hlt : (B : ℝ) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) <
        (M ^ 6) ^ 22 * ((R' : ℝ) ^ 221 * (q₀ : ℝ) ^ (90 * e₀ + 310)) := by
      rw [show (M ^ 6) ^ 22 = M ^ 132 by ring]
      exact lt_of_le_of_lt hL (by simpa only [mul_assoc] using hcomb)
    exact lt_of_pow_lt_pow_left₀ 22 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  -- 4. `n < B_fin`
  have hrad_ceil : radical P.index ≤ Nat.ceil (M ^ 6) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hq0_pow_lt, hB_lt, hB_fin n hodd hperf P hrad_ceil⟩

/-- **[Block 2 — Thm 4: 3E+ breakthrough under `JointRadicalBoundStmt` ALONE (no separate `(K, hABC)`)]**:
Specializes Thm 3 via `exists_effective_abc_of_jointRadicalBound` (`LockCJointRadicalV2`). -/
theorem lock_c_any_k_e0_ge_three_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        3 ≤ e i₀ →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < M ^ 6 ∧
        ((q i₀ ^ (2 * e i₀ + 1) : ℕ) : ℝ) < M ^ 42 ∧
        ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) : ℕ) : ℝ) < M ^ 6 ∧
        n < B_fin := by
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  exact lock_c_any_k_e0_ge_three_effective_abc_and_joint_radical hJ K hABC k

/-- **[Block 2 — Thm 5: Uniform envelope `ω(d) ≤ K_d ∧ 3 ≤ e₀` under `hJ` ALONE]**:
Definitively lowers the Part B ceiling to **`e₀ ≤ 2`** for all `k ≤ K_d` (consumed by
`AssemblyStatus.lean`). -/
theorem lock_c_bounded_omega_d_e0_ge_three_uniform_bound
    (hJ : JointRadicalBoundStmt) (K_d : ℕ) :
    ∃ (Poly : ∀ k : ℕ, MvPolynomial (Fin k) ℚ) (B_J : ℕ),
      (∀ k, Poly k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (k : ℕ)
        (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → k ≤ K_d →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        3 ≤ P.m.factorization (q i₀) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly k) ≠ 0 →
        n < B_J := by
  classical
  let Poly : ∀ k : ℕ, MvPolynomial (Fin k) ℚ :=
    fun k ↦ (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose
  let B_fn : ℕ → ℕ :=
    fun k ↦ (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose_spec.choose_spec.choose
  have hspec : ∀ k, Poly k ≠ 0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
        P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
        3 ≤ P.m.factorization (q i₀) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly k) ≠ 0 →
        n < B_fn k := fun k ↦
    let h := (lock_c_any_k_e0_ge_three_of_joint_radical hJ k).choose_spec.choose_spec.choose_spec
    ⟨h.1, fun n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he3 hne ↦
      (h.2.2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he3 hne).2.2.2⟩
  set B_J : ℕ := (Finset.range (K_d + 1)).sup B_fn
  refine ⟨Poly, B_J, fun k ↦ (hspec k).1, fun n ho hp P k q i₀ hα1 hk hq_inj hq_img hp_dvd he3 hne ↦ ?_⟩
  have hlt := (hspec k).2 n ho hp P q i₀ hα1 hq_inj hq_img hp_dvd he3 hne
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega)))

/-! ### Block 3 — Bonus `e₀ = 2` under `JointRadicalBoundStmt` ALONE -/

private theorem q0_lt_two_mul_qj_pow_e3 {q₀ qj ej : ℕ} (hqj : qj.Prime) (hej : 1 ≤ ej)
    (hcond : q₀ < qj ∨ q₀ ∣ σ 1 (qj ^ (2 * ej))) :
    q₀ < 2 * qj ^ (2 * ej) := by
  rcases hcond with hlt | hdvd
  · have hle : qj ≤ qj ^ (2 * ej) := Nat.le_self_pow (by omega) qj
    omega
  · have hσ_lt : σ 1 (qj ^ (2 * ej)) < 2 * qj ^ (2 * ej) := by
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
    exact lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_e3 hqj (2 * ej)) hdvd) hσ_lt

/-- **[Block 3 — Thm 6: Bonus `e₀ = 2` (all `g ≥ 1`, `N = 150`) under `hJ` ALONE]**:
If `e₀ = 2` and `∃ j ≠ i₀, 2 ≤ e j ∧ (q₀ < q j ∨ q₀ ∣ σ 1 ((q j) ^ (2 * e j)))`, then
`(radical P.index : ℝ) < 2 ^ 13 * M ^ 30 ∧ n < B_fin`. -/
theorem lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ = 2 →
        (∃ j : Fin k, j ≠ i₀ ∧ 2 ≤ e j ∧
          (q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * e j)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < (2 : ℝ) ^ 13 * M ^ 30 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 150 (by decide)
  set M : ℝ := max (max C (K (1 / 150))) 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKM : K (1 / 150) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_pos : 0 < K (1 / 150) := (hABC (1 / 150) (by norm_num)).1
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e3 K hABC (Nat.ceil ((2 : ℝ) ^ 13 * M ^ 30))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hEx hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set g : ℕ := eulerGeneratorCofactor P q₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have hq_m : ∀ i, q i ∈ P.m.primeFactors := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).1
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hq₀_odd : Odd q₀ := by
    have hd_n : P.index ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.index, OddPerfectParams.m]; ring⟩ _
    exact odd_of_dvd_odd_e3 hodd (dvd_trans (Nat.dvd_of_mem_primeFactors (hq_d i₀)) hd_n)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ (hq_m i₀) hp_dvd
  dsimp only at hstruct
  have hg_pos : 0 < g := hstruct.1
  have hσ_eq_gp : σ 1 (q₀ ^ (2 * e i₀)) = g * P.p := by
    have := hstruct.2.1; rw [mul_comm] at this; exact this.symm
  have hcop_g_q₀ : Nat.Coprime g q₀ := hstruct.2.2.2.1
  have hg_dvd_d : g ∣ P.index := hstruct.2.2.2.2.2.1
  have hrad_g_dvd : ∀ r : ℕ, r.Prime → r ∣ g → r ∣ R' := by
    intro r hr hrg
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrg hg_dvd_d, (index_pos_e3 P).ne'⟩
    have hr_rad : r ∣ q₀ * R' := hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
    have hr_ne : r ≠ q₀ := fun heq ↦ hr.not_dvd_one (by
      rw [← hcop_g_q₀.gcd_eq_one]; exact Nat.dvd_gcd hrg (heq ▸ dvd_rfl))
    exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  have hEq2 := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2
  have hEq1 := alpha_one_eq1_cofactor_abc_bound K hABC 150 (by decide) P hq₀_p hq₀_ge3 hg_pos hR'_pos
    hσ_eq_gp hrad_g_dvd
  have hC300K150 : C ^ 300 * K (1 / 150) ^ 150 ≤ M ^ 450 := by
    calc
      C ^ 300 * K (1 / 150) ^ 150 ≤ M ^ 300 * M ^ 150 :=
        mul_le_mul (pow_le_pow_left₀ hC_pos.le hCM 300) (pow_le_pow_left₀ hK_pos.le hKM 150)
          (by positivity) (by positivity)
      _ = M ^ 450 := by rw [← pow_add]
  have hcomb : (q₀ : ℝ) ^ 1490 * P_rest ^ 298 < M ^ 450 * (R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656 := by
    have hEq2' : (q₀ : ℝ) ^ 1490 * P_rest ^ 298 <
        C ^ 300 * (g : ℝ) ^ 150 * (R' : ℝ) ^ 600 * (q₀ : ℝ) ^ 1500 := by
      have he0' : P.m.factorization (q i₀) = 2 := he0
      rw [he0'] at hEq2
      exact hEq2
    have hEq1' : (g : ℝ) ^ 150 < K (1 / 150) ^ 150 * (R' : ℝ) ^ 151 * (q₀ : ℝ) ^ 156 := by
      have he0' : e i₀ = 2 := he0
      rw [he0'] at hEq1
      norm_num only at hEq1
      exact hEq1
    calc
      (q₀ : ℝ) ^ 1490 * P_rest ^ 298
          < C ^ 300 * (g : ℝ) ^ 150 * (R' : ℝ) ^ 600 * (q₀ : ℝ) ^ 1500 := hEq2'
      _ < C ^ 300 * (K (1 / 150) ^ 150 * (R' : ℝ) ^ 151 * (q₀ : ℝ) ^ 156) *
            (R' : ℝ) ^ 600 * (q₀ : ℝ) ^ 1500 := by
          refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hEq1' (by positivity)) (by positivity)) (by positivity)
      _ = (C ^ 300 * K (1 / 150) ^ 150) * (R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656 := by ring
      _ ≤ M ^ 450 * (R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC300K150 (by positivity)) (by positivity)
  obtain ⟨j₀, hj₀_ne, hej₀_ge2, hj₀_cond⟩ := hEx
  have hej₀' : 2 ≤ e j₀ := hej₀_ge2
  have hq0_lt_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
    exact_mod_cast q0_lt_two_mul_qj_pow_e3 (hq_p j₀) (by omega) hj₀_cond
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
  have hq0_181 : (q₀ : ℝ) ^ 181 < (2 : ℝ) ^ 181 * (q j₀ : ℝ) ^ (362 * e j₀) := by
    have h1 := pow_lt_pow_left₀ hq0_lt_2qj (Nat.cast_nonneg _) (by decide : 181 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 181 = 362 * e j₀ by ring] using h1
  have hP_low : (q j₀ : ℝ) ^ (362 * e j₀) * (R' : ℝ) ^ 15 * (R' : ℝ) ^ 751 ≤ P_rest ^ 298 := by
    have hR_split : (R' : ℝ) ^ 15 * (R' : ℝ) ^ 751 = (R' : ℝ) ^ 766 := by rw [← pow_add]
    rw [mul_assoc, hR_split]
    dsimp only [R', P_rest]; push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 766) hj₀_mem]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 298) hj₀_mem]
    have hj₀_le : (q j₀ : ℝ) ^ (362 * e j₀) * (q j₀ : ℝ) ^ 766 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 298 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by omega)
    have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 766 ≤
        ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 298 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    calc
      (q j₀ : ℝ) ^ (362 * e j₀) * ((q j₀ : ℝ) ^ 766 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 766)
          = ((q j₀ : ℝ) ^ (362 * e j₀) * (q j₀ : ℝ) ^ 766) *
              ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 766 := by ring
      _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 298 *
            ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 298 :=
          mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
  have hrad_lt : (radical P.index : ℝ) < (2 : ℝ) ^ 13 * M ^ 30 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      positivity
    have hL : (radical P.index : ℝ) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) <
        (2 : ℝ) ^ 181 * ((q₀ : ℝ) ^ 1490 * P_rest ^ 298) := by
      rw [hrad_r, mul_pow]
      have h1 : (q₀ : ℝ) ^ 15 * (R' : ℝ) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) =
          (q₀ : ℝ) ^ 1490 * (q₀ : ℝ) ^ 181 * ((R' : ℝ) ^ 15 * (R' : ℝ) ^ 751) := by ring
      rw [h1]
      have h2 : (q₀ : ℝ) ^ 1490 * (q₀ : ℝ) ^ 181 * ((R' : ℝ) ^ 15 * (R' : ℝ) ^ 751) <
          (q₀ : ℝ) ^ 1490 * ((2 : ℝ) ^ 181 * (q j₀ : ℝ) ^ (362 * e j₀)) * ((R' : ℝ) ^ 15 * (R' : ℝ) ^ 751) := by
        have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
        have hR'_rpos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq0_181 (by positivity)) (by positivity)
      have h3 : (q₀ : ℝ) ^ 1490 * ((2 : ℝ) ^ 181 * (q j₀ : ℝ) ^ (362 * e j₀)) *
          ((R' : ℝ) ^ 15 * (R' : ℝ) ^ 751) ≤ (2 : ℝ) ^ 181 * ((q₀ : ℝ) ^ 1490 * P_rest ^ 298) := by
        calc
          (q₀ : ℝ) ^ 1490 * ((2 : ℝ) ^ 181 * (q j₀ : ℝ) ^ (362 * e j₀)) *
              ((R' : ℝ) ^ 15 * (R' : ℝ) ^ 751)
              = (2 : ℝ) ^ 181 * (q₀ : ℝ) ^ 1490 * ((q j₀ : ℝ) ^ (362 * e j₀) * (R' : ℝ) ^ 15 * (R' : ℝ) ^ 751) := by ring
          _ ≤ (2 : ℝ) ^ 181 * (q₀ : ℝ) ^ 1490 * P_rest ^ 298 :=
              mul_le_mul_of_nonneg_left hP_low (by positivity)
          _ = (2 : ℝ) ^ 181 * ((q₀ : ℝ) ^ 1490 * P_rest ^ 298) := by ring
      exact lt_of_lt_of_le h2 h3
    have hlt : (radical P.index : ℝ) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) <
        ((2 : ℝ) ^ 13 * M ^ 30) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) := by
      have h2le : (2 : ℝ) ^ 181 ≤ (2 : ℝ) ^ 195 := pow_le_pow_right₀ (by norm_num) (by decide)
      calc
        (radical P.index : ℝ) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656)
            < (2 : ℝ) ^ 181 * ((q₀ : ℝ) ^ 1490 * P_rest ^ 298) := hL
        _ < (2 : ℝ) ^ 181 * (M ^ 450 * (R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) :=
            mul_lt_mul_of_pos_left hcomb (by positivity)
        _ = ((2 : ℝ) ^ 181 * M ^ 450) * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) := by ring
        _ ≤ ((2 : ℝ) ^ 13 * M ^ 30) ^ 15 * ((R' : ℝ) ^ 751 * (q₀ : ℝ) ^ 1656) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 15 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  have hrad_ceil : radical P.index ≤ Nat.ceil ((2 : ℝ) ^ 13 * M ^ 30) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

/-- **[Block 3 — Thm 7: Bonus `e₀ = 2, g = 1` (without `Eq1`, `N = 26`) under `hJ` ALONE]**:
If `e₀ = 2`, `eulerGeneratorCofactor P (q i₀) = 1`, and `∃ j ≠ i₀, q₀ < q j ∨ q₀ ∣ σ(q_j ^ (2 e_j))`
(even with `e_j = 1`!), then `(radical P.index : ℝ) < 8 * M ^ 7 ∧ n < B_fin`. -/
theorem lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical
    (hJ : JointRadicalBoundStmt) (k : ℕ) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 →
        Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        e i₀ = 2 →
        eulerGeneratorCofactor P (q i₀) = 1 →
        (∃ j : Fin k, j ≠ i₀ ∧ (q i₀ < q j ∨ q i₀ ∣ σ 1 ((q j) ^ (2 * e j)))) →
        MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
        (radical P.index : ℝ) < 8 * M ^ 7 ∧ n < B_fin := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly, C, hPoly_ne, hC_pos, hmaster⟩ := lock_c_mixed_eq2_jrb_pow2N_master hJ k 26 (by decide)
  set M : ℝ := max C 1
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  obtain ⟨B_fin, hB_fin⟩ := bound_n_of_rad_bound_e3 K hABC (Nat.ceil (8 * M ^ 7))
  refine ⟨Poly, M, B_fin, hPoly_ne, hM1, fun n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd he0 hg1 hEx hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  set q₀ : ℕ := q i₀
  set R' : ℕ := ∏ j ∈ Finset.univ.erase i₀, q j
  set P_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, (q j : ℝ) ^ (2 * e j + 1)
  have hq_d : ∀ i, q i ∈ P.index.primeFactors := fun i ↦ by
    rw [← hq_img]; exact Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_p : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_d i)
  have he_pos : ∀ i, 1 ≤ e i := fun i ↦ (prime_mem_m_of_mem_index_e3 P (hq_d i)).2
  have hq₀_p : q₀.Prime := hq_p i₀
  have hR'_pos : 0 < R' := Finset.prod_pos fun j _ ↦ (hq_p j).pos
  have hrad_eq : q₀ * R' = radical P.index := by
    unfold radical
    rw [← hq_img, Finset.prod_image (fun x _ y _ hxy ↦ hq_inj hxy)]
    exact Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)
  have hEq2 := hmaster n hodd hperf P q i₀ hα1 hq_inj hq_img hp_dvd hne
  dsimp only at hEq2
  have hcomb : (q₀ : ℝ) ^ 250 * P_rest ^ 50 < M ^ 52 * (R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260 := by
    have hEq2' : (q₀ : ℝ) ^ 250 * P_rest ^ 50 < C ^ 52 * (R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260 := by
      have he0' : P.m.factorization (q i₀) = 2 := he0
      have hg1' : eulerGeneratorCofactor P (q i₀) = 1 := hg1
      rw [he0', hg1', Nat.cast_one, one_pow, mul_one] at hEq2
      exact hEq2
    exact lt_of_lt_of_le hEq2'
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hC_pos.le hCM 52) (by positivity)) (by positivity))
  obtain ⟨j₀, hj₀_ne, hj₀_cond⟩ := hEx
  have hq0_lt_2qj : (q₀ : ℝ) < 2 * (q j₀ : ℝ) ^ (2 * e j₀) := by
    exact_mod_cast q0_lt_two_mul_qj_pow_e3 (hq_p j₀) (he_pos j₀) hj₀_cond
  have hj₀_mem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
  have hq0_18 : (q₀ : ℝ) ^ 18 < (2 : ℝ) ^ 18 * (q j₀ : ℝ) ^ (36 * e j₀) := by
    have h1 := pow_lt_pow_left₀ hq0_lt_2qj (Nat.cast_nonneg _) (by decide : 18 ≠ 0)
    simpa only [mul_pow, ← pow_mul, show 2 * e j₀ * 18 = 36 * e j₀ by ring] using h1
  have hP_low : (q j₀ : ℝ) ^ (36 * e j₀) * (R' : ℝ) ^ 8 * (R' : ℝ) ^ 104 ≤ P_rest ^ 50 := by
    have hR_split : (R' : ℝ) ^ 8 * (R' : ℝ) ^ 104 = (R' : ℝ) ^ 112 := by rw [← pow_add]
    rw [mul_assoc, hR_split]
    dsimp only [R', P_rest]; push_cast
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ (q j : ℝ) ^ 112) hj₀_mem]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun j ↦ ((q j : ℝ) ^ (2 * e j + 1)) ^ 50) hj₀_mem]
    have hj₀_le : (q j₀ : ℝ) ^ (36 * e j₀) * (q j₀ : ℝ) ^ 112 ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 50 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j₀).one_le) (by have := he_pos j₀; omega)
    have hrest_le : ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 112 ≤
        ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 50 := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (hq_p j).one_le) (by have := he_pos j; omega)
    calc
      (q j₀ : ℝ) ^ (36 * e j₀) * ((q j₀ : ℝ) ^ 112 * ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 112)
          = ((q j₀ : ℝ) ^ (36 * e j₀) * (q j₀ : ℝ) ^ 112) *
              ∏ j ∈ (Finset.univ.erase i₀).erase j₀, (q j : ℝ) ^ 112 := by ring
      _ ≤ ((q j₀ : ℝ) ^ (2 * e j₀ + 1)) ^ 50 *
            ∏ j ∈ (Finset.univ.erase i₀).erase j₀, ((q j : ℝ) ^ (2 * e j + 1)) ^ 50 :=
          mul_le_mul hj₀_le hrest_le (by positivity) (by positivity)
  have hrad_lt : (radical P.index : ℝ) < 8 * M ^ 7 := by
    have hrad_r : (radical P.index : ℝ) = (q₀ : ℝ) * (R' : ℝ) := by exact_mod_cast hrad_eq.symm
    have hpos_f : (0 : ℝ) < (R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260 := by
      have : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
      have : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
      positivity
    have hL : (radical P.index : ℝ) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) <
        (2 : ℝ) ^ 18 * ((q₀ : ℝ) ^ 250 * P_rest ^ 50) := by
      rw [hrad_r, mul_pow]
      have h1 : (q₀ : ℝ) ^ 8 * (R' : ℝ) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) =
          (q₀ : ℝ) ^ 250 * (q₀ : ℝ) ^ 18 * ((R' : ℝ) ^ 8 * (R' : ℝ) ^ 104) := by ring
      rw [h1]
      have h2 : (q₀ : ℝ) ^ 250 * (q₀ : ℝ) ^ 18 * ((R' : ℝ) ^ 8 * (R' : ℝ) ^ 104) <
          (q₀ : ℝ) ^ 250 * ((2 : ℝ) ^ 18 * (q j₀ : ℝ) ^ (36 * e j₀)) * ((R' : ℝ) ^ 8 * (R' : ℝ) ^ 104) := by
        have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
        have hR'_rpos : (0 : ℝ) < (R' : ℝ) := Nat.cast_pos.mpr hR'_pos
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq0_18 (by positivity)) (by positivity)
      have h3 : (q₀ : ℝ) ^ 250 * ((2 : ℝ) ^ 18 * (q j₀ : ℝ) ^ (36 * e j₀)) *
          ((R' : ℝ) ^ 8 * (R' : ℝ) ^ 104) ≤ (2 : ℝ) ^ 18 * ((q₀ : ℝ) ^ 250 * P_rest ^ 50) := by
        calc
          (q₀ : ℝ) ^ 250 * ((2 : ℝ) ^ 18 * (q j₀ : ℝ) ^ (36 * e j₀)) *
              ((R' : ℝ) ^ 8 * (R' : ℝ) ^ 104)
              = (2 : ℝ) ^ 18 * (q₀ : ℝ) ^ 250 * ((q j₀ : ℝ) ^ (36 * e j₀) * (R' : ℝ) ^ 8 * (R' : ℝ) ^ 104) := by ring
          _ ≤ (2 : ℝ) ^ 18 * (q₀ : ℝ) ^ 250 * P_rest ^ 50 :=
              mul_le_mul_of_nonneg_left hP_low (by positivity)
          _ = (2 : ℝ) ^ 18 * ((q₀ : ℝ) ^ 250 * P_rest ^ 50) := by ring
      exact lt_of_lt_of_le h2 h3
    have hlt : (radical P.index : ℝ) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) <
        (8 * M ^ 7) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) := by
      have h2le : (2 : ℝ) ^ 18 ≤ (8 : ℝ) ^ 8 := by norm_num
      have hMle : M ^ 52 ≤ M ^ 56 := pow_le_pow_right₀ hM1 (by decide)
      calc
        (radical P.index : ℝ) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260)
            < (2 : ℝ) ^ 18 * ((q₀ : ℝ) ^ 250 * P_rest ^ 50) := hL
        _ < (2 : ℝ) ^ 18 * (M ^ 52 * (R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) :=
            mul_lt_mul_of_pos_left hcomb (by positivity)
        _ = ((2 : ℝ) ^ 18 * M ^ 52) * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) := by ring
        _ ≤ (8 * M ^ 7) ^ 8 * ((R' : ℝ) ^ 104 * (q₀ : ℝ) ^ 260) := by
            rw [mul_pow, ← pow_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2le hMle (by positivity) (by positivity)) (by positivity)
    exact lt_of_pow_lt_pow_left₀ 8 (by positivity) (lt_of_mul_lt_mul_right hlt hpos_f.le)
  have hrad_ceil : radical P.index ≤ Nat.ceil (8 * M ^ 7) :=
    Nat.cast_le.mp (le_trans hrad_lt.le (Nat.le_ceil _))
  exact ⟨hrad_lt, hB_fin n hodd hperf P hrad_ceil⟩

/-! ### Block 4 — Pure `ℕ` closure (`e₀ = 3, e₂ = 2, e₁ = 1, b = 1, q₂ = Φ₃(q₁)`) & anti-*spoof* -/

/-- **[Block 4 — Thm 8: Pure `ℕ` closure (zero `abc`, zero `Poly = 0`)]**:
In the case `e₀ = 3, e₂ = 2, e₁ = 1, b = 1, q₂ = Φ₃(q₁)` with an unramified divisor
`r ∈ {q₁, q₂}` of `σ(q₀⁶)` (`r ≡ 1 [MOD 7]`), pure `ℕ` contradiction (via `σ(5⁶) = 19531` prime
and `3 ∣ Φ₃(19531)`). -/
theorem alpha_one_omega_three_e1_one_e2_two_b1_phi3_impossible
    {q₁ q₂ q₀ c : ℕ}
    (hq₁ : q₁.Prime) (hq₁_odd : Odd q₁)
    (hq₂ : q₂.Prime) (_hq₀ : q₀.Prime)
    (hq₂_eq : q₂ = q₁ ^ 2 + q₁ + 1)
    (hσ₂ : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 = q₁ ^ c * q₀)
    (hunram : (q₁ % 7 = 1 ∧ q₁ ∣ q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) ∨
              (q₂ % 7 = 1 ∧ q₂ ∣ q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)) :
    False := by
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq₂_mod : q₂ ≡ 1 [MOD q₁] := by
    rw [hq₂_eq, show q₁ ^ 2 + q₁ + 1 = q₁ * (q₁ + 1) + 1 by ring]
    exact Nat.modEq_iff_dvd.mpr ⟨-((q₁ + 1 : ℤ)), by push_cast; ring⟩
  have hσ₂_mod : q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 ≡ 5 [MOD q₁] := by
    have h4 := hq₂_mod.pow 4
    have h3 := hq₂_mod.pow 3
    have h2 := hq₂_mod.pow 2
    have hsum := (((h4.add h3).add h2).add hq₂_mod).add_right 1
    exact hsum.trans (by rw [show 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 5 by decide])
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have hq₀_eq : q₀ = q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
      simpa only [pow_zero, one_mul] using hσ₂.symm
    have hq₀_mod_q₂ : q₀ ≡ 1 [MOD q₂] := by
      rw [hq₀_eq, show q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 = q₂ * (q₂ ^ 3 + q₂ ^ 2 + q₂ + 1) + 1 by ring]
      exact Nat.modEq_iff_dvd.mpr ⟨-((q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 : ℤ)), by push_cast; ring⟩
    have hσ₀_mod_q₂ : q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 7 [MOD q₂] := by
      have h6 := hq₀_mod_q₂.pow 6
      have h5 := hq₀_mod_q₂.pow 5
      have h4 := hq₀_mod_q₂.pow 4
      have h3 := hq₀_mod_q₂.pow 3
      have h2 := hq₀_mod_q₂.pow 2
      have hsum := (((((h6.add h5).add h4).add h3).add h2).add hq₀_mod_q₂).add_right 1
      exact hsum.trans (by rw [show 1 ^ 6 + 1 ^ 5 + 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 = 7 by decide])
    rcases hunram with ⟨_, hq₁_dvd⟩ | ⟨_, hq₂_dvd⟩
    · have hq₀_mod_q₁ : q₀ ≡ 5 [MOD q₁] := hq₀_eq ▸ hσ₂_mod
      have hσ₀_mod_q₁ : q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ≡ 19531 [MOD q₁] := by
        have h6 := hq₀_mod_q₁.pow 6
        have h5 := hq₀_mod_q₁.pow 5
        have h4 := hq₀_mod_q₁.pow 4
        have h3 := hq₀_mod_q₁.pow 3
        have h2 := hq₀_mod_q₁.pow 2
        have hsum := (((((h6.add h5).add h4).add h3).add h2).add hq₀_mod_q₁).add_right 1
        simpa only [show 5 ^ 6 + 5 ^ 5 + 5 ^ 4 + 5 ^ 3 + 5 ^ 2 + 5 + 1 = 19531 by decide] using hsum
      have hq₁_dvd_19531 : q₁ ∣ 19531 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₀_mod_q₁]; exact Nat.dvd_iff_mod_eq_zero.mp hq₁_dvd)
      have h19531_prime : Nat.Prime 19531 := by norm_num
      have hq₁_eq : q₁ = 19531 := (h19531_prime.eq_one_or_self_of_dvd q₁ hq₁_dvd_19531).resolve_left hq₁.ne_one
      have hq₂_val : q₂ = 381479493 := by rw [hq₂_eq, hq₁_eq]; decide
      have hnot_p : ¬ Nat.Prime 381479493 := by
        intro hp
        have h3_dvd : 3 ∣ 381479493 := by decide
        have := (hp.eq_one_or_self_of_dvd 3 h3_dvd).resolve_left (by decide)
        omega
      exact hnot_p (hq₂_val ▸ hq₂)
    · have hq₂_dvd_7 : q₂ ∣ 7 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₀_mod_q₂]; exact Nat.dvd_iff_mod_eq_zero.mp hq₂_dvd)
      have hq₂_le7 : q₂ ≤ 7 := Nat.le_of_dvd (by decide) hq₂_dvd_7
      have hq₂_ge13 : 13 ≤ q₂ := by nlinarith
      omega
  · have hq₁_dvd_σ₂ : q₁ ∣ q₂ ^ 4 + q₂ ^ 3 + q₂ ^ 2 + q₂ + 1 := by
      rw [hσ₂]; exact dvd_mul_of_dvd_left (dvd_pow_self q₁ hc_pos.ne') q₀
    have hq₁_dvd_5 : q₁ ∣ 5 :=
      Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hσ₂_mod]; exact Nat.dvd_iff_mod_eq_zero.mp hq₁_dvd_σ₂)
    have h5_prime : Nat.Prime 5 := by decide
    have hq₁_eq5 : q₁ = 5 := (h5_prime.eq_one_or_self_of_dvd q₁ hq₁_dvd_5).resolve_left hq₁.ne_one
    have hq₂_eq31 : q₂ = 31 := by rw [hq₂_eq, hq₁_eq5]; decide
    rcases hunram with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega

/-- **[Block 4 — Thm 9: Anti-*spoof* filter & `3E+` witnesses (`100% ℕ`)]**:
Certifies `descartesSpoof` (all exponents `e_q = 1 < 3`), `σ(31⁴) = 5 · 11 · 17351`,
`Nat.Prime 19531`, `3 ∣ Φ₃(19531)`, and the exact separation `N = 397` vs. `N = 444`. -/
theorem descartesSpoof_and_eo_ge_three_complete_filter :
    ((spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), (3003 : ℕ).factorization q = 1)) ∧
    (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1 = 5 * 11 * 17351 ∧
      Nat.Prime 19531 ∧ 3 ∣ 19531 ^ 2 + 19531 + 1) ∧
    (19 * 394 * 314 < 15 * 398 * 406 ∧ 15 * 445 * 453 < 19 * 441 * 361) := by
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, by norm_num, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro hp
    have h19 : 19 ∣ 22021 := by decide
    have := (hp.eq_one_or_self_of_dvd 19 h19).resolve_left (by decide)
    omega
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · have h1 : (3 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((3 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 3 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 3) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (7 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((7 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 7 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 7) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (11 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((11 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 11 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 11) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega
    · have h1 : (13 : ℕ) ^ 1 ∣ 3003 := by decide
      have h2 : ¬ ((13 : ℕ) ^ 2 ∣ 3003) := by decide
      have hp : Nat.Prime 13 := by decide
      have hge := (hp.pow_dvd_iff_le_factorization (by decide : 3003 ≠ 0)).mp h1
      have hlt : ¬ (2 ≤ (3003 : ℕ).factorization 13) := fun h ↦ h2 ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
      omega

end Strategy.Proofs
