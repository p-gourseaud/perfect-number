module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.LockBDrisDeepClosure
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockCAlphaGeFiveOmegaThreeEngine
import Strategy.Proofs.LockCAlphaGeFiveOmegaTwoClosure
import Strategy.Proofs.LockCOmegaGeThreeDeep
import Strategy.Proofs.LockCOmegaThreeTotalZeroPolyClosure
import Strategy.Proofs.SmallEulerPowerBounds

/-!
# Lock C (`∀ α ≥ 1`, `ω(d) ≤ 3`) — 100.00% Zero-`Poly`, Zero-`JRB` Total Closure

Self-contained Lean `v4.37.0` formalization (complete kernel-checked proofs, clean classical
foundations only, strictly `IMP-06`-clean and anti-`IMP-12`) closing
`P.α = 5 ∧ P.p ^ P.α < P.m ∧ omega P.index = 3` and thereby completing 100% of Lock C
`omega P.index ≤ 3` for ALL `P.α ≥ 1` under `EffectiveABCConjectureStmt K` and
`TruncatedVojtaSigmaSurfaceStmt` ALONE (ZERO `Poly = 0`, ZERO `JRB`!):

- **Block 0**: Pure-`ℕ` obstructions (`not_isSquare_phi3`,
  `no_v_prime_sigma_eq_euler_prime_alpha_five`) and shared `N = 240` *abc* / `ω(d) = 3` helpers.
- **Block 1 (`P.α = 5, ω(P.s) = 2`, `EffectiveABC` ALONE)**:
  `lock_c_alpha_five_omega_s_two_omega3_closed_of_effective_abc` via `P.p % 3 = 1` instant kill,
  Pillar U3 (`s₀ = 3` exact dichotomy `q₁² < K⁴ p` vs `4 q_u = 9 p + 7`), and all 3 placements
  `s ∈ {q₁ q₂, q₁ q₃, q₂ q₃}`.
- **Block 2 (`P.α = 5, ω(P.s) = 3, e₃ = 1`, `EffectiveABC` ALONE)**:
  `lock_c_alpha_five_omega_s_three_e3_one_closed_of_effective_abc`.
- **Block 3 (`P.α = 5, ω(P.s) = 3, 2 ≤ e₃`, `EffectiveABC + hTV`)**:
  `lock_c_alpha_five_omega_s_three_e3_ge_two_closed_of_hirzebruch_vojta` with Prober Guard #4
  (`s₀ ∈ {1, 3}` via `hTV` at `e = 2, ε = 1/12` vs `s₀ ∉ {1, 3}` via `half_add_one_e2_cap_u2d`).
- **Block 4 (Capstone Master Theorems & Anti-Spoof)**:
  - `lock_c_alpha_ge_five_omega_three_total_zero_poly_of_hirzebruch_vojta`;
  - `lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta` (ALL `α ≥ 1`, `ω(d) ≤ 3`,
    and simultaneous upgrade of `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`
    to `4 ≤ omega P.index`);
  - `descartes_and_voight_alpha_ge5_omega3_total_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Pure-`ℕ` Obstructions & Shared `N = 240` / `ω(d) = 3` Helpers -/

/-- For every `q ≥ 1`, `q ^ 2 + q + 1` lies strictly between `q ^ 2` and `(q + 1) ^ 2` and is
never a square. -/
theorem not_isSquare_phi3 {q : ℕ} (hq : 1 ≤ q) : ¬ IsSquare (q ^ 2 + q + 1) := by
  rintro ⟨a, ha⟩
  have h1 : q < a := by nlinarith
  have h2 : a < q + 1 := by nlinarith
  omega

/-- **Prober's 3-Line `α = 5` `v`-Prime Obstruction**:
For `P.α = 5`, no prime `w ∣ P.v` can satisfy `σ 1 (w ^ (2 * e)) = P.p` (`1 ≤ e`):
`P.p ≡ 1 [MOD w]` forces `(P.p + 1)(P.p² - P.p + 1)(P.p² + P.p + 1) ≡ 6 [MOD w]`, hence `w = 3`
and `P.p % 3 = 1`, contradicting `¬ (9 ∣ P.p ^ 2 + P.p + 1) ⇒ ¬ (3 ∣ P.v)`. -/
theorem no_v_prime_sigma_eq_euler_prime_alpha_five {n w e : ℕ}
    (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hw : w.Prime) (hw_v : w ∣ P.v) (_he : 1 ≤ e) :
    σ 1 (w ^ (2 * e)) ≠ P.p := by
  intro hσ
  have hw_odd : Odd w := by
    have hv_n : P.v ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v (P.s * P.u)) (by decide)) _
    rcases Nat.even_or_odd w with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) (dvd_trans hw_v hv_n)))
    · exact hod
  have hw3 : 3 ≤ w := by have := hw.two_le; have := Nat.odd_iff.mp hw_odd; omega
  have hp_mod_w : (P.p : ZMod w) = 1 := by
    have h1 : ((σ 1 (w ^ (2 * e)) : ℕ) : ZMod w) = 1 := by
      rw [sigma_one_prime_pow hw, Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
      have h0 : ∑ i ∈ Finset.range (2 * e), ((w ^ (i + 1) : ℕ) : ZMod w) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [pow_succ, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [h0, zero_add]
    rwa [hσ] at h1
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, _, _, _, _, _, _, _, _, _, _, _, _,
      hσ5, hF0, hF1, hF2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmod1, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  have hw_prod : w ∣ (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) :=
    hσ5 ▸ dvd_mul_of_dvd_right (dvd_pow hw_v (by decide)) (2 * P.s)
  have hw_6 : w ∣ 6 := by
    refine (ZMod.natCast_eq_zero_iff 6 w).mp ?_
    have h0 := (ZMod.natCast_eq_zero_iff _ w).mpr hw_prod
    have hle : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub hle,
      Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one, hp_mod_w] at h0
    rw [Nat.cast_ofNat]
    simpa only [show ((1 : ZMod w) + 1) * (1 ^ 2 - 1 + 1) * (1 ^ 2 + 1 + 1) = (6 : ZMod w) by norm_num] using h0
  have hw_eq3 : w = 3 := by
    have hle6 := Nat.le_of_dvd (by decide : 0 < 6) hw_6
    have hoddw := Nat.odd_iff.mp hw_odd
    have hne5 : w ≠ 5 := fun h5 ↦ by rw [h5] at hw_6; revert hw_6; decide
    omega
  subst hw_eq3
  have hp_mod3 : P.p % 3 = 1 := by
    have hsub : (3 : ℤ) ∣ (P.p : ℤ) - 1 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ?_
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, hp_mod_w, sub_self]
    have hnat : 3 ∣ P.p - 1 := Int.natCast_dvd_natCast.mp (by
      rw [Nat.cast_sub P.hp_prime.one_le, Nat.cast_one]; exact hsub)
    rcases hnat with ⟨k, hk⟩
    have := P.hp_prime.one_le
    omega
  have h3_s2 := (hmod1 hp_mod3).1
  have h3_not_v : ¬ 3 ∣ P.v := by
    rw [(hmod1 hp_mod3).2.2.1]
    intro h3
    rcases Nat.prime_three.dvd_mul.mp h3 with h12 | hz2
    · rcases Nat.prime_three.dvd_mul.mp h12 with hy0 | hz1
      · have h3p1 : 3 ∣ P.p + 1 := by
          have h2 : 2 * (s₀ * y₀ ^ 2) = P.p + 1 := by rw [← hF0]; have := P.hp4; omega
          exact h2 ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow hy0 (by decide)) s₀) 2
        rcases h3p1 with ⟨k, hk⟩; omega
      · have h3q1 : 3 ∣ P.p ^ 2 - P.p + 1 :=
          hF1.symm ▸ dvd_mul_of_dvd_right (dvd_pow hz1 (by decide)) s₁
        obtain ⟨k, hk⟩ : ∃ k : ℕ, P.p = 3 * k + 1 := ⟨P.p / 3, by omega⟩
        have heq : P.p ^ 2 - P.p + 1 = 3 * (3 * k ^ 2 + k) + 1 := by
          zify [show P.p ≤ P.p ^ 2 by nlinarith [P.hp_prime.two_le]]; rw [hk]; push_cast; ring
        rw [heq] at h3q1
        rcases h3q1 with ⟨m, hm⟩; omega
    · exact (not_nine_dvd_quad_pm_self_add_one_lc53 P.p).1 (hF2.symm ▸ (by
        rw [show (9 : ℕ) = 3 * 3 by decide, sq]
        exact mul_dvd_mul h3_s2 (dvd_trans hz2 (dvd_mul_right z₂ z₂))))
  exact h3_not_v hw_v

/-! ### Private Helpers (`_lc53z`) -/

private theorem triple_perm_lc53z {a b c : ℕ} :
    ({a, b, c} : Finset ℕ) = {b, a, c} ∧ ({a, b, c} : Finset ℕ) = {c, a, b} ∧
    ({a, b, c} : Finset ℕ) = {b, c, a} ∧ ({a, b, c} : Finset ℕ) = {c, b, a} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private theorem odd_of_dvd_odd_lc53z {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hab))
  · exact hod

private theorem omega_three_sorted_primes_lc53z {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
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
    have hqo := odd_of_dvd_odd_lc53z hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_dvd_n)
    exact ⟨hqp, hqo, by have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega⟩
  have h1 := hprop q₁ (by simp only [Finset.mem_insert, true_or])
  have h2 := hprop q₂ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h3 := hprop q₃ (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  exact ⟨q₁, q₂, q₃, h1.1, h2.1, h3.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, h12, h23, hpf'⟩

private theorem sigma_pos_lc53z {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_sq_eq_phi3_lc53z {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_pow4_eq_lc53z {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_lt_two_mul_lc53z {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq a
  have hq2 := hq.two_le
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (
    calc (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ a) := by ring)

private theorem pow_lt_sigma_lc53z {q : ℕ} (hq : q.Prime) {a : ℕ} (ha : 1 ≤ a) :
    q ^ a < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range a, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr ha⟩
  omega

private theorem prime_of_squarefree_omega_one_lc53z {t : ℕ} (hsf : Squarefree t)
    (hω : omega t = 1) : t.Prime := by
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hω
  have hq_mem : q ∈ t.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hteq : t = q := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf, hq_pf, Finset.prod_singleton]
  exact hteq ▸ hq_pr

private structure SigmaSupp3 {n : ℕ} (P : OddPerfectParams n) (qa qb qc : ℕ) : Prop where
  he1 : 1 ≤ P.m.factorization qa
  hp_ne_a : P.p ≠ qa
  hp_ne_b : P.p ≠ qb
  hp_ne_c : P.p ≠ qc
  hS_dvd : σ 1 (qa ^ (2 * P.m.factorization qa)) ∣ P.p ^ P.α * P.index
  hd_le : P.index.factorization qa ≤ 2 * P.m.factorization qa
  hd_s_le : qa ∣ P.s → P.index.factorization qa ≤ 2 * P.m.factorization qa - 1
  hd_s_e1 : qa ∣ P.s → P.m.factorization qa = 1 → P.index.factorization qa = 1
  hS_eq : σ 1 (qa ^ (2 * P.m.factorization qa)) =
    P.p ^ (σ 1 (qa ^ (2 * P.m.factorization qa))).factorization P.p *
    qb ^ (σ 1 (qa ^ (2 * P.m.factorization qa))).factorization qb *
    qc ^ (σ 1 (qa ^ (2 * P.m.factorization qa))).factorization qc
  hR_all : ∀ r ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, r ∣ P.p * qb * qc
  hR_np : ¬ P.p ∣ σ 1 (qa ^ (2 * P.m.factorization qa)) →
    ∀ r ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, r ∣ qb * qc
  hR_nb : ¬ qb ∣ σ 1 (qa ^ (2 * P.m.factorization qa)) →
    ∀ r ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, r ∣ P.p * qc
  hR_np_nb : ¬ P.p ∣ σ 1 (qa ^ (2 * P.m.factorization qa)) →
    ¬ qb ∣ σ 1 (qa ^ (2 * P.m.factorization qa)) →
    ∀ r ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, r ∣ qc

private theorem sigma_supp_three_lc53z {n qa qb qc : ℕ} (P : OddPerfectParams n)
    (hqa : qa.Prime) (hqb : qb.Prime) (hqc : qc.Prime)
    (hab : qa ≠ qb) (hac : qa ≠ qc) (hbc : qb ≠ qc)
    (hd_pf : P.index.primeFactors = {qa, qb, qc}) :
    SigmaSupp3 P qa qb qc := by
  set e := P.m.factorization qa
  set S := σ 1 (qa ^ (2 * e))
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
  have hS_pos : 0 < S := sigma_pos_lc53z hqa (2 * e)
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
  refine ⟨he1, hqa_m.2, hqb_m.2, hqc_m.2, hS_dvd, by omega,
    fun hqas ↦ by have := (hqa.dvd_iff_one_le_factorization P.hs_pos.ne').mp hqas; omega,
    fun hqas he1' ↦ by have := (hqa.dvd_iff_one_le_factorization P.hs_pos.ne').mp hqas; omega,
    hS_eq, fun r hr ↦ ?_, fun hnp r hr ↦ ?_, fun hnb r hr ↦ ?_, fun hnp hnb r hr ↦ ?_⟩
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
  · have hmem := hS_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnp
    · exact absurd (Nat.dvd_of_mem_primeFactors hr) hnb
    · exact dvd_rfl

private theorem sigma_triple_prod_dvd_lc53z {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n)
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
      hq1.factorization_pow, Finsupp.single_eq_of_ne h12.symm, zero_add] at h; exact h
  have hm1_f3 : m₁.factorization q₃ = e₃ := by
    have h := congrArg (fun x ↦ x.factorization q₃) hm1_eq
    rw [Nat.factorization_mul (pow_ne_zero e₁ hq1.ne_zero) hm1_pos.ne', add_apply,
      hq1.factorization_pow, Finsupp.single_eq_of_ne h13.symm, zero_add] at h; exact h
  set m₂ := ordCompl[q₂] m₁
  have hm2_eq : q₂ ^ e₂ * m₂ = m₁ := by rw [← hm1_f2]; exact Nat.ordProj_mul_ordCompl_eq_self m₁ q₂
  have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm2_eq; omega
  have hm2_f3 : m₂.factorization q₃ = e₃ := by
    have h := congrArg (fun x ↦ x.factorization q₃) hm2_eq
    rw [Nat.factorization_mul (pow_ne_zero e₂ hq2.ne_zero) hm2_pos.ne', add_apply,
      hq2.factorization_pow, Finsupp.single_eq_of_ne h23.symm, zero_add, hm1_f3] at h; exact h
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

private theorem sigma_triple_factorization_sum_le_lc53z {n q₁ q₂ q₃ r : ℕ} (P : OddPerfectParams n)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization r +
    (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization r +
    (σ 1 (q₃ ^ (2 * P.m.factorization q₃))).factorization r ≤
      (P.p ^ P.α * P.index).factorization r := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have h1 := sigma_pos_lc53z hq1 (2 * P.m.factorization q₁)
  have h2 := sigma_pos_lc53z hq2 (2 * P.m.factorization q₂)
  have h3 := sigma_pos_lc53z hq3 (2 * P.m.factorization q₃)
  have hle := (Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos h1 h2) h3).ne'
    (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) hd_pos).ne').mpr
    (sigma_triple_prod_dvd_lc53z P hq1 hq2 hq3 h12 h13 h23) r
  rwa [Nat.factorization_mul (Nat.mul_pos h1 h2).ne' h3.ne', add_apply,
    Nat.factorization_mul h1.ne' h2.ne', add_apply] at hle

private theorem rhs_fac_of_ne_p_lc53z {n q : ℕ} (P : OddPerfectParams n) (hp_ne : P.p ≠ q) :
    (P.p ^ P.α * P.index).factorization q = P.index.factorization q := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) hd_pos.ne', add_apply,
    P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hp_ne.symm, zero_add]

private theorem alpha5_vieta_q_lt_5p_lc53z {n q : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq : q.Prime) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hq_s : q ∣ P.s)
    (hp_ne_q : P.p ≠ q) (hp_dvd : P.p ∣ q ^ 2 + q + 1) :
    q < 5 * P.p := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hσ5 : 2 * P.s * P.v ^ 2 = (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h5, _⟩ :=
      alpha_five_exact_three_factorization n P hα5
    exact h5
  have hq_prod : q ∣ (P.p + 1) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) :=
    hσ5 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_s 2) (P.v ^ 2)
  have hV := reciprocal_phi3_vieta_jumping_pure_nat P.hp_prime.pos hq.pos
    ((Nat.coprime_primes P.hp_prime hq).mpr hp_ne_q) hp_dvd
  rcases hq.dvd_mul.mp hq_prod with h12 | h3
  · rcases hq.dvd_mul.mp h12 with h1 | h2
    · exfalso
      have hq_half : q ∣ (P.p + 1) / 2 :=
        (hq.coprime_iff_not_dvd.mpr fun h2d ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h2d; omega).dvd_of_dvd_mul_left
          (by rw [show 2 * ((P.p + 1) / 2) = P.p + 1 by have := P.hp4; omega]; exact h1)
      exact (odd_div_half_add_one_and_sub_one_phi3_reciprocity P.p q hp_odd hp5 hq_odd hq3).1 hq_half hp_dvd
    · have := (hV.2 h2).2.1 (by omega); omega
  · exact (hV.1 h3).2.1 (by omega)

private theorem p_pow5_lt_of_scaled_lc53z {p M : ℝ} (hp : 1 ≤ p) (hM : 1 < M)
    {A B D : ℕ} (h : p ^ A < M ^ B) (h5B : 5 * B < D * A) : p ^ 5 < M ^ D := by
  have hA_pos : 0 < A := by
    by_contra h0; rw [show A = 0 by omega, mul_zero] at h5B; omega
  refine lt_of_pow_lt_pow_left₀ A (by positivity) ?_
  calc (p ^ 5) ^ A = (p ^ A) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (M ^ B) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by decide)
    _ = M ^ (5 * B) := by rw [← pow_mul, mul_comm]
    _ < M ^ (D * A) := pow_lt_pow_right₀ hM h5B
    _ = (M ^ D) ^ A := by rw [← pow_mul]

private theorem abc240_s_bound_alpha5_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) :
    (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := by
  have h := euler_abc_240_s_bound_lc53 hABC P (by omega)
  rwa [hα5, show 239 * 5 - 484 = 711 by norm_num] at h

private theorem const_pow_lt_K240_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    (2 : ℝ) ^ 119 < K (1 / 240) ^ 30 ∧
    (2 : ℝ) ^ 718 < K (1 / 240) ^ 180 ∧
    (3 : ℝ) ^ 241 < K (1 / 240) ^ 92 ∧
    (10 : ℝ) ^ 241 < K (1 / 240) ^ 196 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have h2_4 : (2 : ℝ) ^ 4 < (19 : ℝ) := by norm_num
  have h2_119 : (2 : ℝ) ^ 119 < (19 : ℝ) ^ 30 := by
    have h116 : (2 : ℝ) ^ 116 < (19 : ℝ) ^ 29 := by
      calc (2 : ℝ) ^ 116 = ((2 : ℝ) ^ 4) ^ 29 := by rw [← pow_mul]
        _ < (19 : ℝ) ^ 29 := pow_lt_pow_left₀ h2_4 (by positivity) (by decide)
    calc (2 : ℝ) ^ 119 = (2 : ℝ) ^ 116 * (2 : ℝ) ^ 3 := by rw [← pow_add]
      _ < (19 : ℝ) ^ 29 * 19 := mul_lt_mul'' h116 (by norm_num) (by positivity) (by positivity)
      _ = (19 : ℝ) ^ 30 := by rw [← pow_succ]
  have h2_718 : (2 : ℝ) ^ 718 < (19 : ℝ) ^ 180 := by
    have h716 : (2 : ℝ) ^ 716 < (19 : ℝ) ^ 179 := by
      calc (2 : ℝ) ^ 716 = ((2 : ℝ) ^ 4) ^ 179 := by rw [← pow_mul]
        _ < (19 : ℝ) ^ 179 := pow_lt_pow_left₀ h2_4 (by positivity) (by decide)
    calc (2 : ℝ) ^ 718 = (2 : ℝ) ^ 716 * (2 : ℝ) ^ 2 := by rw [← pow_add]
      _ < (19 : ℝ) ^ 179 * 19 := mul_lt_mul'' h716 (by norm_num) (by positivity) (by positivity)
      _ = (19 : ℝ) ^ 180 := by rw [← pow_succ]
  have h3_241 : (3 : ℝ) ^ 241 < (19 : ℝ) ^ 92 := by
    have h3_8 : (3 : ℝ) ^ 8 < (19 : ℝ) ^ 3 := by norm_num
    have h240 : (3 : ℝ) ^ 240 < (19 : ℝ) ^ 90 := by
      calc (3 : ℝ) ^ 240 = ((3 : ℝ) ^ 8) ^ 30 := by rw [← pow_mul]
        _ < ((19 : ℝ) ^ 3) ^ 30 := pow_lt_pow_left₀ h3_8 (by positivity) (by decide)
        _ = (19 : ℝ) ^ 90 := by rw [← pow_mul]
    calc (3 : ℝ) ^ 241 = (3 : ℝ) ^ 240 * 3 := by rw [pow_succ]
      _ < (19 : ℝ) ^ 90 * (19 : ℝ) ^ 2 := mul_lt_mul'' h240 (by norm_num) (by positivity) (by positivity)
      _ = (19 : ℝ) ^ 92 := by rw [← pow_add]
  have h10_241 : (10 : ℝ) ^ 241 < (19 : ℝ) ^ 196 := by
    have h10_5 : (10 : ℝ) ^ 5 < (19 : ℝ) ^ 4 := by norm_num
    have h240 : (10 : ℝ) ^ 240 < (19 : ℝ) ^ 192 := by
      calc (10 : ℝ) ^ 240 = ((10 : ℝ) ^ 5) ^ 48 := by rw [← pow_mul]
        _ < ((19 : ℝ) ^ 4) ^ 48 := pow_lt_pow_left₀ h10_5 (by positivity) (by decide)
        _ = (19 : ℝ) ^ 192 := by rw [← pow_mul]
    calc (10 : ℝ) ^ 241 = (10 : ℝ) ^ 240 * 10 := by rw [pow_succ]
      _ < (19 : ℝ) ^ 192 * (19 : ℝ) ^ 4 := mul_lt_mul'' h240 (by norm_num) (by positivity) (by positivity)
      _ = (19 : ℝ) ^ 196 := by rw [← pow_add]
  exact ⟨lt_trans h2_119 (pow_lt_pow_left₀ h19 (by norm_num) (by decide)),
    lt_trans h2_718 (pow_lt_pow_left₀ h19 (by norm_num) (by decide)),
    lt_trans h3_241 (pow_lt_pow_left₀ h19 (by norm_num) (by decide)),
    lt_trans h10_241 (pow_lt_pow_left₀ h19 (by norm_num) (by decide))⟩

private theorem real_lt_K_mul_of_nat_lt_lc53z {a b c : ℕ} {K : ℝ} (h19 : (19 : ℝ) < K)
    (hc : c ≤ 19) (hb : 0 < b) (h : a < c * b) : (a : ℝ) < K * (b : ℝ) := by
  have hcK : (c : ℝ) < K := lt_of_le_of_lt (by exact_mod_cast hc) h19
  have ha : (a : ℝ) < (c : ℝ) * (b : ℝ) := by exact_mod_cast h
  exact lt_trans ha (mul_lt_mul_of_pos_right hcK (by exact_mod_cast hb))

private theorem real_lt_K_pow_of_le_5261_lc53z {p : ℕ} {K : ℝ} (h19 : (19 : ℝ) < K)
    (hp1 : 1 ≤ p) (h5261 : p ≤ 5261) : (p : ℝ) ^ 5 < K ^ 200 := by
  have hK : 1 < K := by linarith
  have hp_K3 : (p : ℝ) < K ^ 3 :=
    lt_of_le_of_lt (by exact_mod_cast h5261) (lt_trans (by norm_num : (5261 : ℝ) < (19 : ℝ) ^ 3)
      (pow_lt_pow_left₀ h19 (by norm_num) (by decide)))
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast hp1) hK (A := 1) (B := 3)
    (by simpa only [pow_one] using hp_K3) (by decide)

/-! ### Block 1 — `P.α = 5, ω(P.s) = 2` (`EffectiveABC` ALONE) -/

private theorem eq_of_sqfree_mul_sq_lc53z {a b x y : ℕ}
    (ha_sf : Squarefree a) (hb_sf : Squarefree b) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (heq : a * x ^ 2 = b * y ^ 2) : a = b := by
  have hfac : a.factorization = b.factorization := by
    ext r
    by_cases hr : r.Prime
    · have hle1 : a.factorization r ≤ 1 := by
        by_contra h; exact hr.not_isUnit (ha_sf r (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)))
      have hle2 : b.factorization r ≤ 1 := by
        by_contra h; exact hr.not_isUnit (hb_sf r (by rw [← sq]; exact (hr.pow_dvd_iff_le_factorization hb.ne').mpr (by omega)))
      have hEq := congrArg (fun t ↦ t.factorization r) heq
      rw [Nat.factorization_mul ha.ne' (pow_ne_zero 2 hx.ne'), add_apply,
        Nat.factorization_mul hb.ne' (pow_ne_zero 2 hy.ne'), add_apply,
        Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hEq
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime a hr, Nat.factorization_eq_zero_of_not_prime b hr]
  rw [← Nat.prod_factorization_pow_eq_self ha.ne', hfac, Nat.prod_factorization_pow_eq_self hb.ne']

private theorem alpha5_omega_s_two_structure_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) (hωs2 : omega P.s = 2) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
    (P.p % 3 = 2 ∧ ¬ 3 ∣ P.s ∧
      (∀ q : ℕ, q.Prime → q ∣ P.s → q < 2 * P.p ^ 2 ∧ (q ∣ P.p ^ 2 - P.p + 1 ∨ q ∣ P.p ^ 2 + P.p + 1)) ∧
      ∃ y₀ z₁ z₂ : ℕ, 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        (P.p + 1) / 2 = 3 * y₀ ^ 2 ∧ P.v = 3 * y₀ * z₁ * z₂ ∧ ¬ 3 ∣ z₁ ∧ ¬ 3 ∣ z₂ ∧
        z₁ ^ 2 ∣ P.p ^ 2 - P.p + 1 ∧ z₂ ^ 2 ∣ P.p ^ 2 + P.p + 1) := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0, hF1, hF2, _, hsBy2, hs_eq, hv_eq,
      hs₁_13, hs₂_3, _, _, _, _, hsB_7, _, _, _, hmod1, hmod2⟩ :=
    alpha_five_exact_three_factorization n P hα5
  have hcop_2B : Nat.Coprime s₂ sB := Nat.coprime_iff_gcd_eq_one.mpr <|
    Nat.isUnit_iff.mp <| P.hs_squarefree (Nat.gcd s₂ sB) <| by
      rw [hs_eq]; exact mul_dvd_mul (Nat.gcd_dvd_left s₂ sB) (Nat.gcd_dvd_right s₂ sB)
  have hω_sum : omega s₂ + omega sB = 2 := by
    rw [← hωs2]; unfold omega
    rw [hs_eq, Nat.primeFactors_mul hs₂_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint hcop_2B.disjoint_primeFactors]
  have hω2_1 : 1 ≤ omega s₂ := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hωB_1 : 1 ≤ omega sB := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hs₂_pr : s₂.Prime := prime_of_squarefree_omega_one_lc53z hs₂_sf (by omega)
  have hsB_pr : sB.Prime := prime_of_squarefree_omega_one_lc53z hsB_sf (by omega)
  have hp_ndvd3 : ¬ 3 ∣ P.p := fun h3 ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h3; omega
  rcases (by omega : P.p % 3 = 1 ∨ P.p % 3 = 2) with hp31 | hp32
  · left
    have h3_s2 := (hmod1 hp31).1
    have hs2_eq3 : s₂ = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs₂_pr).mp h3_s2).symm
    have hsB_eq : sB = s₀ * s₁ := Nat.mul_left_cancel hs₂_pos (by
      calc s₂ * sB = P.s := hs_eq.symm
        _ = s₀ * s₁ * s₂ := (hmod1 hp31).2.1
        _ = s₂ * (s₀ * s₁) := by ring)
    have hsB_eq_s1 : sB = s₁ := by
      rcases hsB_pr.eq_one_or_self_of_dvd s₁ ⟨s₀, by rw [hsB_eq, mul_comm]⟩ with h1 | hself
      · omega
      · exact hself.symm
    have hs_lt : P.s < 3 * P.p ^ 2 := by
      have hs1_lt : s₁ < P.p ^ 2 := by
        have h1 : s₁ ≤ s₁ * z₁ ^ 2 := Nat.le_mul_of_pos_right s₁ (pow_pos hz₁_pos 2)
        have h2 : P.p ^ 2 - P.p + 1 < P.p ^ 2 := by omega
        omega
      rw [hs_eq, hs2_eq3, hsB_eq_s1]; omega
    have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
    have h3K := (const_pow_lt_K240_lc53z hABC).2.2.1
    have hp229 : (P.p : ℝ) ^ 229 < K (1 / 240) ^ 572 := by
      refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 482) ?_ (by positivity)
      calc (P.p : ℝ) ^ 229 * (P.p : ℝ) ^ 482 = (P.p : ℝ) ^ 711 := by rw [← pow_add]
        _ < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := hEu
        _ < K (1 / 240) ^ 480 * (3 * (P.p : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by exact_mod_cast hs_lt) (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 480 * (3 : ℝ) ^ 241) * (P.p : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
        _ < (K (1 / 240) ^ 480 * K (1 / 240) ^ 92) * (P.p : ℝ) ^ 482 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3K (by positivity)) (by positivity)
        _ = K (1 / 240) ^ 572 * (P.p : ℝ) ^ 482 := by rw [← pow_add]
    exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp229 (by decide)
  · right
    have h3_s1 := (hmod2 hp32).1
    have h3_ns2 := (hmod2 hp32).2.2.1
    obtain ⟨t, ht_eq⟩ := h3_s1
    have ht_ge5 : 5 ≤ t := by omega
    have h3_nt : ¬ 3 ∣ t := fun h3t ↦ Nat.prime_three.not_isUnit (hs₁_sf 3 (ht_eq ▸ mul_dvd_mul_left 3 h3t))
    have ht_sf : Squarefree t := Squarefree.squarefree_of_dvd ⟨3, by rw [mul_comm, ← ht_eq]⟩ hs₁_sf
    have hgcd_dvd3 : ∀ r : ℕ, r.Prime → r ∣ s₀ → r ∣ s₁ → r = 3 := fun r hr hr0 hr1 ↦ by
      have hr_p1 : r ∣ P.p + 1 := by
        have h2 : 2 * (s₀ * y₀ ^ 2) = P.p + 1 := by rw [← hF0]; have := P.hp4; omega
        exact h2 ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr0 (y₀ ^ 2)) 2
      have hr_q1 : r ∣ P.p ^ 2 - P.p + 1 := dvd_trans hr1 ⟨z₁ ^ 2, hF1⟩
      have hid : (P.p + 1) * (P.p - 2) + 3 = P.p ^ 2 - P.p + 1 := by
        zify [show 2 ≤ P.p by omega, show P.p ≤ P.p ^ 2 by nlinarith]; ring
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
        ((Nat.dvd_add_right (dvd_mul_of_dvd_left hr_p1 (P.p - 2))).mp (hid.symm ▸ hr_q1))
    have h3_s0 : 3 ∣ s₀ := by
      by_contra h3_ns0
      have hcop_01 : Nat.Coprime s₀ s₁ := Nat.coprime_iff_gcd_eq_one.mpr <| by
        by_contra hne1
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne1
        have hr3 := hgcd_dvd3 r hr (dvd_trans hrd (Nat.gcd_dvd_left _ _)) (dvd_trans hrd (Nat.gcd_dvd_right _ _))
        exact h3_ns0 (hr3 ▸ dvd_trans hrd (Nat.gcd_dvd_left _ _))
      have hsB_eq := eq_of_sqfree_mul_sq_lc53z hsB_sf ((Nat.squarefree_mul hcop_01).mpr ⟨hs₀_sf, hs₁_sf⟩)
        hsB_pos (Nat.mul_pos hs₀_pos hs₁_pos) hy_pos (Nat.mul_pos hy₀_pos hz₁_pos) hsBy2
      rcases hsB_pr.eq_one_or_self_of_dvd 3 (hsB_eq ▸ dvd_mul_of_dvd_right (ht_eq ▸ dvd_mul_right 3 t) s₀) with h1 | h3
      · omega
      · omega
    obtain ⟨u_s, hu_eq⟩ := h3_s0
    have hu_pos : 0 < u_s := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hu_eq; omega
    have hu_sf : Squarefree u_s := Squarefree.squarefree_of_dvd ⟨3, by rw [mul_comm, ← hu_eq]⟩ hs₀_sf
    have hcop_ut : Nat.Coprime u_s t := Nat.coprime_iff_gcd_eq_one.mpr <| by
      by_contra hne1
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne1
      have hr0 : r ∣ s₀ := hu_eq ▸ dvd_mul_of_dvd_right (dvd_trans hrd (Nat.gcd_dvd_left _ _)) 3
      have hr1 : r ∣ s₁ := ht_eq ▸ dvd_mul_of_dvd_right (dvd_trans hrd (Nat.gcd_dvd_right _ _)) 3
      exact h3_nt (hgcd_dvd3 r hr hr0 hr1 ▸ dvd_trans hrd (Nat.gcd_dvd_right _ _))
    have hsBy2' : sB * y ^ 2 = (u_s * t) * (3 * y₀ * z₁) ^ 2 := by rw [hsBy2, hu_eq, ht_eq]; ring
    have hsB_eq_ut := eq_of_sqfree_mul_sq_lc53z hsB_sf ((Nat.squarefree_mul hcop_ut).mpr ⟨hu_sf, ht_sf⟩)
      hsB_pos (Nat.mul_pos hu_pos (by omega)) hy_pos (Nat.mul_pos (Nat.mul_pos (by decide) hy₀_pos) hz₁_pos) hsBy2'
    have hsB_eq_t : sB = t := by
      rcases hsB_pr.eq_one_or_self_of_dvd t ⟨u_s, by rw [hsB_eq_ut, mul_comm]⟩ with h1 | hself
      · omega
      · exact hself.symm
    have hu_eq1 : u_s = 1 := Nat.mul_right_cancel (by omega : 0 < t) (by rw [one_mul, ← hsB_eq_ut, hsB_eq_t])
    have hs0_eq3 : s₀ = 3 := by rw [hu_eq, hu_eq1, mul_one]
    have hy_eq : y = 3 * y₀ * z₁ := by
      rw [← hsB_eq_ut] at hsBy2'
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.mul_left_cancel hsB_pos hsBy2')
    have h3_ns : ¬ 3 ∣ P.s := by
      rw [hs_eq]; intro h3
      rcases Nat.prime_three.dvd_mul.mp h3 with h1 | h2
      · exact h3_ns2 h1
      · exact h3_nt (hsB_eq_t ▸ h2)
    have h3_nz1 : ¬ 3 ∣ z₁ := fun h3z ↦ (not_nine_dvd_quad_pm_self_add_one_lc53 P.p).2 <| by
      rw [hF1, ht_eq, show (9 : ℕ) = 3 * 3 by decide]
      exact mul_dvd_mul (dvd_mul_right 3 t) (dvd_trans h3z (dvd_pow_self z₁ (by decide)))
    have h3_nz2 : ¬ 3 ∣ z₂ := fun h3z ↦ by
      have h3F2 : 3 ∣ P.p ^ 2 + P.p + 1 := hF2.symm ▸ dvd_mul_of_dvd_right (dvd_pow h3z (by decide)) s₂
      obtain ⟨k, hk⟩ : ∃ k : ℕ, P.p = 3 * k + 2 := ⟨P.p / 3, by omega⟩
      have heq : P.p ^ 2 + P.p + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
      rw [heq] at h3F2; rcases h3F2 with ⟨m, hm⟩; omega
    refine ⟨hp32, h3_ns, fun q hq hqs ↦ ?_, y₀, z₁, z₂, hy₀_pos, hz₁_pos, hz₂_pos,
      hs0_eq3 ▸ hF0, by rw [hv_eq, hy_eq]; ring, h3_nz1, h3_nz2, ⟨s₁, by rw [hF1, mul_comm]⟩, ⟨s₂, by rw [hF2, mul_comm]⟩⟩
    rw [hs_eq] at hqs
    rcases hq.dvd_mul.mp hqs with hq2 | hqB
    · have hEq : q = s₂ := (Nat.prime_dvd_prime_iff_eq hq hs₂_pr).mp hq2
      rw [hEq]
      have h1 : s₂ ≤ s₂ * z₂ ^ 2 := Nat.le_mul_of_pos_right s₂ (pow_pos hz₂_pos 2)
      have h2 : P.p ^ 2 + P.p + 1 < 2 * P.p ^ 2 := by nlinarith only [hp5]
      exact ⟨lt_of_le_of_lt (hF2 ▸ h1) h2, Or.inr ⟨z₂ ^ 2, hF2⟩⟩
    · have hEq : q = sB := (Nat.prime_dvd_prime_iff_eq hq hsB_pr).mp hqB
      rw [hEq]
      have h1 : sB ≤ 3 * sB * z₁ ^ 2 := le_trans (by omega) (Nat.le_mul_of_pos_right (3 * sB) (pow_pos hz₁_pos 2))
      have hF1' : P.p ^ 2 - P.p + 1 = 3 * sB * z₁ ^ 2 := by rw [hF1, ht_eq, hsB_eq_t]
      have h2 : P.p ^ 2 - P.p + 1 < 2 * P.p ^ 2 := by
        have : P.p ≤ P.p ^ 2 := by nlinarith only [hp5]
        omega
      exact ⟨lt_of_le_of_lt (hF1' ▸ h1) h2, Or.inl ⟨3 * z₁ ^ 2, by rw [hF1']; ring⟩⟩

/-- **Pillar U3 (`P.α = 5, ω(P.s) = 2, P.p % 3 = 2`)**:
Either `(P.p : ℝ) ^ 5 < K (1 / 240) ^ 200`, OR `(q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ)`,
OR `4 * q_u = 9 * P.p + 7` for the unique prime `q_u ∈ {q₁, q₂, q₃}` not dividing `P.s`. -/
private theorem alpha5_omega_s_two_pillar_u3_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q_u y₀ z₁ z₂ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hp32 : P.p % 3 = 2) (h3_ns : ¬ 3 ∣ P.s)
    (hqu_pr : q_u.Prime)
    (hqu_uniq : ∀ r : ℕ, r.Prime → r ∣ P.index → ¬ r ∣ P.s → r = q_u)
    (hqs_quad : ∀ q : ℕ, q.Prime → q ∣ P.s → q < 2 * P.p ^ 2 ∧ (q ∣ P.p ^ 2 - P.p + 1 ∨ q ∣ P.p ^ 2 + P.p + 1))
    (hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁) (hz₂_pos : 0 < z₂)
    (hF0 : (P.p + 1) / 2 = 3 * y₀ ^ 2) (hv_eq : P.v = 3 * y₀ * z₁ * z₂)
    (h3_nz1 : ¬ 3 ∣ z₁) (h3_nz2 : ¬ 3 ∣ z₂)
    (hz1_dvd : z₁ ^ 2 ∣ P.p ^ 2 - P.p + 1) (hz2_dvd : z₂ ^ 2 ∣ P.p ^ 2 + P.p + 1) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
    (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) ∨
    4 * q_u = 9 * P.p + 7 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq1_le_mem : ∀ q ∈ P.index.primeFactors, q₁ ≤ q := fun q hq ↦ by
    rw [hd_pf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  have hsmall_of_193 : q₁ ≤ 193 → (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) := fun h193 ↦ by
    have h1 : (q₁ : ℝ) ^ 2 ≤ (193 : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left h193 2
    have h2 : (193 : ℝ) ^ 2 < K (1 / 240) ^ 4 :=
      lt_trans (by norm_num : (193 : ℝ) ^ 2 < (19 : ℝ) ^ 4) (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
    have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    calc (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 := lt_of_le_of_lt h1 h2
      _ = K (1 / 240) ^ 4 * 1 := (mul_one _).symm
      _ ≤ K (1 / 240) ^ 4 * (P.p : ℝ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
  by_cases h3_d : 3 ∈ P.index.primeFactors
  · exact Or.inr (Or.inl (hsmall_of_193 (le_trans (hq1_le_mem 3 h3_d) (by decide))))
  · have h3_nd : ¬ 3 ∣ P.index := fun hd ↦ h3_d (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hd_pos.ne'⟩)
    have h3_nu : ¬ 3 ∣ P.u := fun hu ↦ h3_nd (dvd_trans (dvd_pow hu (by decide)) ⟨P.s, mul_comm _ _⟩)
    set e3 := P.m.factorization 3
    have he3_eq : e3 = 1 + y₀.factorization 3 := by
      dsimp only [e3, OddPerfectParams.m]
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd h3_ns, Nat.factorization_eq_zero_of_not_dvd h3_nu,
        zero_add, zero_add, hv_eq,
        Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by decide) hy₀_pos.ne') hz₁_pos.ne') hz₂_pos.ne', add_apply,
        Nat.factorization_mul (mul_ne_zero (by decide) hy₀_pos.ne') hz₁_pos.ne', add_apply,
        Nat.factorization_mul (by decide) hy₀_pos.ne', add_apply,
        Nat.prime_three.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h3_nz1, Nat.factorization_eq_zero_of_not_dvd h3_nz2,
        add_zero, add_zero]
    have he3_1 : 1 ≤ e3 := by omega
    have hσ3_dvd : σ 1 (3 ^ (2 * e3)) ∣ P.p ^ 5 * P.index := by
      have hm2 : 3 ^ (2 * e3) * (ordCompl[3] P.m) ^ 2 = P.m ^ 2 := by
        rw [← mul_comm e3 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
      rw [← hα5, ← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
        simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
        ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl Nat.prime_three hm_pos.ne').pow _ _)]
      exact dvd_mul_right _ _
    have hσ3_pos : 0 < σ 1 (3 ^ (2 * e3)) := sigma_pos_lc53z Nat.prime_three (2 * e3)
    have hσ3_not_ppow : ∀ c : ℕ, σ 1 (3 ^ (2 * e3)) ≠ P.p ^ c := fun c hc ↦ by
      rcases Nat.even_or_odd c with ⟨t, rfl⟩ | hc_odd
      · conv_rhs at hc => rw [← two_mul, mul_comm 2 t, pow_mul]
        exact no_sq_sigma_three_even_pow_eq_one_mod_four P.hp_prime P.hp4 he3_1 hc
      · have hL : σ 1 (3 ^ (2 * e3)) % 3 = 1 := by
          rw [sigma_one_prime_pow Nat.prime_three, Finset.sum_range_succ', pow_zero]
          have h0 : 3 ∣ ∑ i ∈ Finset.range (2 * e3), 3 ^ (i + 1) :=
            Finset.dvd_sum fun i _ ↦ dvd_pow_self 3 (Nat.succ_ne_zero i)
          rcases h0 with ⟨k, hk⟩; rw [hk]; omega
        have hR : P.p ^ c % 3 = 2 := by
          rcases hc_odd with ⟨t, rfl⟩
          have hp2 : P.p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp32]
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hp2, one_pow, hp32]; norm_num
        rw [hc] at hL; omega
    have hσ3_has_d : ∃ q ∈ P.index.primeFactors, q ∣ σ 1 (3 ^ (2 * e3)) := by
      have hex : ∃ q ∈ (σ 1 (3 ^ (2 * e3))).primeFactors, q ≠ P.p := by
        by_contra hall; push Not at hall
        have hsub : (σ 1 (3 ^ (2 * e3))).factorization.support ⊆ {P.p} := fun q hq ↦ by
          rw [Nat.support_factorization] at hq; exact Finset.mem_singleton.mpr (hall q hq)
        have heq : σ 1 (3 ^ (2 * e3)) = P.p ^ (σ 1 (3 ^ (2 * e3))).factorization P.p := by
          rw [← Finset.prod_singleton (f := fun q ↦ q ^ (σ 1 (3 ^ (2 * e3))).factorization q) P.p,
            ← Finset.prod_subset hsub (fun q _ hq ↦ by rw [Finsupp.notMem_support_iff.mp hq, pow_zero])]
          exact (Nat.prod_factorization_pow_eq_self hσ3_pos.ne').symm
        exact hσ3_not_ppow _ heq
      obtain ⟨q, hqm, hqne⟩ := hex
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hqd_σ := Nat.dvd_of_mem_primeFactors hqm
      have hqd_d : q ∣ P.index := (hqp.dvd_mul.mp (dvd_trans hqd_σ hσ3_dvd)).resolve_left fun hqp' ↦
        hqne ((Nat.prime_dvd_prime_iff_eq hqp P.hp_prime).mp (hqp.dvd_of_dvd_pow hqp'))
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd_d, hd_pos.ne'⟩, hqd_σ⟩
    set u₀ := ordCompl[3] y₀
    have hy₀_split : 3 ^ (y₀.factorization 3) * u₀ = y₀ := Nat.ordProj_mul_ordCompl_eq_self y₀ 3
    have hu₀_pos : 0 < u₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy₀_split; omega
    have hu₀_odd : Odd u₀ := by
      have hhalf_odd : Odd ((P.p + 1) / 2) := Nat.odd_iff.mpr (by have := P.hp4; omega)
      have hu₀_dvd : u₀ ∣ (P.p + 1) / 2 := hF0 ▸ dvd_mul_of_dvd_right (dvd_trans ⟨3 ^ y₀.factorization 3, by rw [mul_comm, hy₀_split]⟩ (dvd_pow_self y₀ (by decide))) 3
      exact odd_of_dvd_odd_lc53z hhalf_odd hu₀_dvd
    by_cases hu₀_gt1 : 1 < u₀
    · obtain ⟨w, hw_pr, hw_u₀⟩ := Nat.exists_prime_and_dvd (by omega : u₀ ≠ 1)
      have hw_ne3 : w ≠ 3 := by
        intro h; subst h; exact Nat.not_dvd_ordCompl Nat.prime_three hy₀_pos.ne' hw_u₀
      have hw_odd : Odd w := odd_of_dvd_odd_lc53z hu₀_odd hw_u₀
      have hw5 : 5 ≤ w := by have := hw_pr.two_le; have := Nat.odd_iff.mp hw_odd; omega
      have hw_y₀ : w ∣ y₀ := dvd_trans hw_u₀ ⟨3 ^ y₀.factorization 3, by rw [mul_comm, hy₀_split]⟩
      have hw2_half : w ^ 2 ∣ (P.p + 1) / 2 := hF0 ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw_y₀ 2) 3
      by_cases hw_d : w ∈ P.index.primeFactors
      · right; left
        have hq1_sq : q₁ ^ 2 < P.p := by
          have hle1 : q₁ ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (hq1_le_mem w hw_d) 2
          have hle2 : w ^ 2 ≤ (P.p + 1) / 2 := Nat.le_of_dvd (by omega) hw2_half
          omega
        have h1K : (1 : ℝ) < K (1 / 240) ^ 4 :=
          lt_trans (by norm_num : (1 : ℝ) < (19 : ℝ) ^ 4) (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
        calc (q₁ : ℝ) ^ 2 < (P.p : ℝ) := by exact_mod_cast hq1_sq
          _ = 1 * (P.p : ℝ) := (one_mul _).symm
          _ < K (1 / 240) ^ 4 * (P.p : ℝ) := mul_lt_mul_of_pos_right h1K (by exact_mod_cast P.hp_prime.pos)
      · right; left
        have hw_nd : ¬ w ∣ P.index := fun hd ↦ hw_d (Nat.mem_primeFactors.mpr ⟨hw_pr, hd, hd_pos.ne'⟩)
        have hw_ns : ¬ w ∣ P.s := fun hs ↦ hw_nd (dvd_trans hs ⟨P.u ^ 2, rfl⟩)
        have hw_nu : ¬ w ∣ P.u := fun hu ↦ hw_nd (dvd_trans (dvd_pow hu (by decide)) ⟨P.s, mul_comm _ _⟩)
        have hw_p1 : w ∣ P.p + 1 := by
          have h2 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
          exact h2 ▸ dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self w (by decide)) hw2_half) 2
        have hw_nz1 : ¬ w ∣ z₁ := fun h ↦ by
          have hd : w ∣ P.p ^ 2 - P.p + 1 := dvd_trans (dvd_pow h (by decide)) hz1_dvd
          have hid : (P.p + 1) * (P.p - 2) + 3 = P.p ^ 2 - P.p + 1 := by
            zify [show 2 ≤ P.p by omega, show P.p ≤ P.p ^ 2 by nlinarith]; ring
          have hw3 : w ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hw_p1 (P.p - 2))).mp (hid.symm ▸ hd)
          have := Nat.le_of_dvd (by decide : 0 < 3) hw3; omega
        have hw_nz2 : ¬ w ∣ z₂ := fun h ↦ by
          have hd : w ∣ P.p ^ 2 + P.p + 1 := dvd_trans (dvd_pow h (by decide)) hz2_dvd
          have hid : (P.p + 1) * P.p + 1 = P.p ^ 2 + P.p + 1 := by ring
          exact hw_pr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hw_p1 P.p)).mp (hid.symm ▸ hd))
        set ew := P.m.factorization w
        have hew_eq : ew = y₀.factorization w := by
          dsimp only [ew, OddPerfectParams.m]
          rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
            Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply,
            Nat.factorization_eq_zero_of_not_dvd hw_ns, Nat.factorization_eq_zero_of_not_dvd hw_nu,
            zero_add, zero_add, hv_eq,
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by decide) hy₀_pos.ne') hz₁_pos.ne') hz₂_pos.ne', add_apply,
            Nat.factorization_mul (mul_ne_zero (by decide) hy₀_pos.ne') hz₁_pos.ne', add_apply,
            Nat.factorization_mul (by decide) hy₀_pos.ne', add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun h3 ↦ by have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega),
            Nat.factorization_eq_zero_of_not_dvd hw_nz1, Nat.factorization_eq_zero_of_not_dvd hw_nz2,
            zero_add, add_zero, add_zero]
        have hew_1 : 1 ≤ ew := by rw [hew_eq]; exact (hw_pr.dvd_iff_one_le_factorization hy₀_pos.ne').mp hw_y₀
        have hprod_dvd_half : 3 ^ (2 * e3 - 1) * w ^ (2 * ew) ∣ (P.p + 1) / 2 := by
          have hcop_3w : Nat.Coprime (3 ^ (2 * e3 - 1)) (w ^ (2 * ew)) :=
            ((Nat.coprime_primes Nat.prime_three hw_pr).mpr hw_ne3.symm).pow _ _
          have hd3 : 3 ^ (2 * e3 - 1) ∣ (P.p + 1) / 2 := by
            rw [hF0, show 2 * e3 - 1 = 1 + 2 * y₀.factorization 3 by omega, pow_add, pow_one, mul_comm 2, pow_mul]
            exact mul_dvd_mul_left 3 (pow_dvd_pow_of_dvd (Nat.ordProj_dvd y₀ 3) 2)
          have hdw : w ^ (2 * ew) ∣ (P.p + 1) / 2 := by
            rw [hF0, hew_eq, mul_comm 2, pow_mul]
            exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.ordProj_dvd y₀ w) 2) 3
          exact hcop_3w.mul_dvd_of_dvd_of_dvd hd3 hdw
        have hprod_le : 3 ^ (2 * e3 - 1) * w ^ (2 * ew) ≤ (P.p + 1) / 2 :=
          Nat.le_of_dvd (by omega) hprod_dvd_half
        have hσw_lt_p : σ 1 (w ^ (2 * ew)) < P.p := by
          have h1 := sigma_lt_two_mul_lc53z hw_pr (2 * ew)
          have h2 : 3 * w ^ (2 * ew) ≤ (P.p + 1) / 2 := le_trans
            (Nat.mul_le_mul_right _ (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 2 * e3 - 1)))
            hprod_le
          omega
        have hσw_dvd : σ 1 (w ^ (2 * ew)) ∣ P.index := by
          have hσw_all : σ 1 (w ^ (2 * ew)) ∣ P.p ^ 5 * P.index := by
            have hm2 : w ^ (2 * ew) * (ordCompl[w] P.m) ^ 2 = P.m ^ 2 := by
              rw [← mul_comm ew 2, pow_mul, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
            rw [← hα5, ← show σ 1 (P.m ^ 2) = P.p ^ P.α * P.index by
              simpa only [OddPerfectParams.m, OddPerfectParams.index, mul_assoc] using P.hsigma_m,
              ← hm2, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hw_pr hm_pos.ne').pow _ _)]
            exact dvd_mul_right _ _
          have hcop_p : Nat.Coprime (σ 1 (w ^ (2 * ew))) (P.p ^ 5) :=
            (P.hp_prime.coprime_iff_not_dvd.mpr fun hpd ↦ by
              have := Nat.le_of_dvd (sigma_pos_lc53z hw_pr (2 * ew)) hpd; omega).symm.pow_right 5
          exact hcop_p.dvd_of_dvd_mul_left hσw_all
        have hσw_gt1 : 1 < σ 1 (w ^ (2 * ew)) :=
          lt_of_le_of_lt (Nat.one_le_pow _ _ hw_pr.pos) (pow_lt_sigma_lc53z hw_pr (by omega))
        obtain ⟨qw, hqw_pr, hqw_dvd⟩ := Nat.exists_prime_and_dvd (by omega : σ 1 (w ^ (2 * ew)) ≠ 1)
        have hqw_d : qw ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hqw_pr, dvd_trans hqw_dvd hσw_dvd, hd_pos.ne'⟩
        obtain ⟨q3, hq3_d, hq3_dvd⟩ := hσ3_has_d
        have hq1_le_σw : q₁ ≤ σ 1 (w ^ (2 * ew)) := le_trans (hq1_le_mem qw hqw_d) (Nat.le_of_dvd (sigma_pos_lc53z hw_pr _) hqw_dvd)
        have hq1_le_σ3 : q₁ ≤ σ 1 (3 ^ (2 * e3)) := le_trans (hq1_le_mem q3 hq3_d) (Nat.le_of_dvd hσ3_pos hq3_dvd)
        have h2σ3_lt : 2 * σ 1 (3 ^ (2 * e3)) < 9 * 3 ^ (2 * e3 - 1) := by
          have hg := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e3)
          have hpow : 3 ^ (2 * e3 + 1) = 9 * 3 ^ (2 * e3 - 1) := by
            rw [show 2 * e3 + 1 = 2 + (2 * e3 - 1) by omega, pow_add]; norm_num
          omega
        have h2q1_sq : 2 * q₁ ^ 2 < 9 * (P.p + 1) := by
          calc 2 * q₁ ^ 2 = (2 * q₁) * q₁ := by ring
            _ ≤ (2 * σ 1 (3 ^ (2 * e3))) * σ 1 (w ^ (2 * ew)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hq1_le_σ3) hq1_le_σw
            _ < (9 * 3 ^ (2 * e3 - 1)) * (2 * w ^ (2 * ew)) :=
                Nat.mul_lt_mul'' h2σ3_lt (sigma_lt_two_mul_lc53z hw_pr (2 * ew))
            _ = 18 * (3 ^ (2 * e3 - 1) * w ^ (2 * ew)) := by ring
            _ ≤ 18 * ((P.p + 1) / 2) := Nat.mul_le_mul_left 18 hprod_le
            _ = 9 * (2 * ((P.p + 1) / 2)) := by ring
            _ = 9 * (P.p + 1) := by have := P.hp4; omega
        have hq1_lt6p : q₁ ^ 2 < 6 * P.p := by omega
        have h6K : (6 : ℝ) < K (1 / 240) ^ 4 :=
          lt_trans (by norm_num : (6 : ℝ) < (19 : ℝ) ^ 4) (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
        calc (q₁ : ℝ) ^ 2 < (6 : ℝ) * (P.p : ℝ) := by exact_mod_cast hq1_lt6p
          _ < K (1 / 240) ^ 4 * (P.p : ℝ) := mul_lt_mul_of_pos_right h6K (by exact_mod_cast P.hp_prime.pos)
    · -- `u₀ = 1`: `(P.p + 1) / 2 = 3 ^ (2 * e3 - 1)`, so `9 * P.p + 7 = 4 * σ 1 (3 ^ (2 * e3))`.
      have hu₀_eq1 : u₀ = 1 := by omega
      have hy₀_eq : y₀ = 3 ^ y₀.factorization 3 := by
        conv_lhs => rw [← hy₀_split, hu₀_eq1, mul_one]
      have hhalf_eq : (P.p + 1) / 2 = 3 ^ (2 * e3 - 1) := by
        rw [hF0]; conv_lhs => rw [hy₀_eq]
        rw [← pow_mul, show 2 * e3 - 1 = 1 + y₀.factorization 3 * 2 by omega, pow_add, pow_one]
      have h9p7 : 9 * P.p + 7 = 4 * σ 1 (3 ^ (2 * e3)) := by
        have hg := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e3)
        have h2half : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
        have hpow : 3 ^ (2 * e3 + 1) = 9 * 3 ^ (2 * e3 - 1) := by
          rw [show 2 * e3 + 1 = 2 + (2 * e3 - 1) by omega, pow_add]; norm_num
        omega
      have hp_ndvd_σ3 : ¬ P.p ∣ σ 1 (3 ^ (2 * e3)) := fun hpd ↦ by
        have hp7 : P.p ∣ 7 := (Nat.dvd_add_right (dvd_mul_left P.p 9)).mp (h9p7.symm ▸ dvd_mul_of_dvd_right hpd 4)
        have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp7
        have := P.hp4; omega
      have hσ3_dvd_d : σ 1 (3 ^ (2 * e3)) ∣ P.index :=
        ((P.hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_σ3).symm.pow_right 5).dvd_of_dvd_mul_left hσ3_dvd
      by_cases hex_s : ∃ q : ℕ, q.Prime ∧ q ∣ P.s ∧ q ∣ σ 1 (3 ^ (2 * e3))
      · right; left
        obtain ⟨q, hq_pr, hq_s, hq_σ3⟩ := hex_s
        have hq_d : q ∈ P.index.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_s ⟨P.u ^ 2, rfl⟩, hd_pos.ne'⟩
        have hq_9p7 : q ∣ 9 * P.p + 7 := h9p7.symm ▸ dvd_mul_of_dvd_right hq_σ3 4
        have hq_le193 : q ≤ 193 := by
          rcases (hqs_quad q hq_pr hq_s).2 with hminus | hplus
          · have hid : ((81 * (P.p ^ 2 - P.p + 1) : ℕ) : ℤ) =
                ((9 * P.p + 7 : ℕ) : ℤ) * (9 * (P.p : ℤ) - 16) + 193 := by
              zify [show P.p ≤ P.p ^ 2 by nlinarith]; ring
            have hq193 : q ∣ 193 := Int.natCast_dvd_natCast.mp <|
              (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_9p7) _)).mp
                (hid ▸ Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hminus 81))
            exact Nat.le_of_dvd (by decide) hq193
          · have hid : ((81 * (P.p ^ 2 + P.p + 1) : ℕ) : ℤ) =
                ((9 * P.p + 7 : ℕ) : ℤ) * (9 * (P.p : ℤ) + 2) + 67 := by
              push_cast; ring
            have hq67 : q ∣ 67 := Int.natCast_dvd_natCast.mp <|
              (dvd_add_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_9p7) _)).mp
                (hid ▸ Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hplus 81))
            exact le_trans (Nat.le_of_dvd (by decide) hq67) (by decide)
        exact hsmall_of_193 (le_trans (hq1_le_mem q hq_d) hq_le193)
      · push Not at hex_s
        set b := (σ 1 (3 ^ (2 * e3))).factorization q_u
        have hσ3_eq_qu : σ 1 (3 ^ (2 * e3)) = q_u ^ b := by
          have hsub : (σ 1 (3 ^ (2 * e3))).factorization.support ⊆ {q_u} := fun r hr ↦ by
            rw [Nat.support_factorization] at hr
            have hrp := Nat.prime_of_mem_primeFactors hr
            have hrd := Nat.dvd_of_mem_primeFactors hr
            exact Finset.mem_singleton.mpr (hqu_uniq r hrp (dvd_trans hrd hσ3_dvd_d) fun hrs ↦ hex_s r hrp hrs hrd)
          rw [← Finset.prod_singleton (f := fun r ↦ r ^ (σ 1 (3 ^ (2 * e3))).factorization r) q_u,
            ← Finset.prod_subset hsub (fun r _ hr ↦ by rw [Finsupp.notMem_support_iff.mp hr, pow_zero])]
          exact (Nat.prod_factorization_pow_eq_self hσ3_pos.ne').symm
        have hb1 : 1 ≤ b := by
          by_contra h0
          have h1 : σ 1 (3 ^ (2 * e3)) = 1 := by rw [hσ3_eq_qu, show b = 0 by omega, pow_zero]
          have := pow_lt_sigma_lc53z Nat.prime_three (a := 2 * e3) (by omega)
          have := Nat.one_le_pow (2 * e3) 3 (by decide)
          omega
        rcases (by omega : b = 1 ∨ 2 ≤ b) with hb_eq1 | hb2
        · right; right; rw [h9p7, hσ3_eq_qu, hb_eq1, pow_one]
        · left
          set C : ℕ := 3 ^ (2 * e3 + 1)
          have hC_eq : 1 + 2 * q_u ^ b = C := by
            have hg := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e3)
            rw [hσ3_eq_qu] at hg; exact hg
          have hrad : radical (1 * (2 * q_u ^ b) * C) ≤ 6 * q_u := by
            refine rad_le_of_dvd_pow_lc53 (k := max b (2 * e3 + 1)) (Nat.mul_pos (by decide) hqu_pr.pos) ?_
            rw [show 6 * q_u = 2 * 3 * q_u by ring, mul_pow, mul_pow, one_mul]
            have h2d : 2 ∣ 2 ^ max b (2 * e3 + 1) := dvd_pow_self 2 (by omega)
            have h3d : C ∣ 3 ^ max b (2 * e3 + 1) := pow_dvd_pow 3 (le_max_right _ _)
            have hqd : q_u ^ b ∣ q_u ^ max b (2 * e3 + 1) := pow_dvd_pow q_u (le_max_left _ _)
            rw [show 2 * q_u ^ b * C = 2 * C * q_u ^ b by ring]
            exact mul_dvd_mul (mul_dvd_mul h2d h3d) hqd
          have hC240 : (C : ℝ) ^ 240 < K (1 / 240) ^ 240 * ((6 * q_u : ℕ) : ℝ) ^ 241 :=
            abc240_pow_of_rad_le_lc53 hABC Nat.zero_lt_one (Nat.mul_pos (by decide) (pow_pos hqu_pr.pos b))
              hC_eq (Nat.coprime_one_left _) hrad
          have h6qu_sq : ((6 * q_u : ℕ) : ℝ) ^ 2 < (18 : ℝ) * (C : ℝ) ^ 1 := by
            rw [pow_one]
            have hnat : (6 * q_u) ^ 2 < 18 * C := by
              have hq2 : 2 * q_u ^ 2 < C := by
                have := Nat.pow_le_pow_right hqu_pr.pos hb2; omega
              calc (6 * q_u) ^ 2 = 18 * (2 * q_u ^ 2) := by ring
                _ < 18 * C := Nat.mul_lt_mul_of_pos_left hq2 (by decide)
            exact_mod_cast hnat
          have hC239 : (C : ℝ) ^ 239 < K (1 / 240) ^ 721 := by
            have h1 := elim_pow_lc53 (a := 240) (b := 241) (c := 2) (d := 1)
              (by exact_mod_cast (pow_pos (by decide : 0 < 3) (2 * e3 + 1)))
              (by exact_mod_cast (Nat.mul_pos (by decide : 0 < 6) hqu_pr.pos))
              (by decide) (by decide) (by decide) hC240 h6qu_sq
            rw [show 240 * 2 - 1 * 241 = 239 by decide, ← pow_mul] at h1
            have h18K : (18 : ℝ) ^ 241 < K (1 / 240) ^ 241 :=
              pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
            calc (C : ℝ) ^ 239 < K (1 / 240) ^ 480 * (18 : ℝ) ^ 241 := h1
              _ < K (1 / 240) ^ 480 * K (1 / 240) ^ 241 := mul_lt_mul_of_pos_left h18K (by positivity)
              _ = K (1 / 240) ^ 721 := by rw [← pow_add]
          have hp_lt_C : (P.p : ℝ) < (C : ℝ) := by
            have hnat : P.p < C := by
              have h2half : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
              have hpow : C = 9 * 3 ^ (2 * e3 - 1) := by
                dsimp only [C]; rw [show 2 * e3 + 1 = 2 + (2 * e3 - 1) by omega, pow_add]; norm_num
              omega
            exact_mod_cast hnat
          exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK
            (lt_trans (pow_lt_pow_left₀ hp_lt_C (by positivity) (by decide : 239 ≠ 0)) hC239) (by decide)

private theorem four_qu_eq_nine_p_add_seven_obstructions_lc53z {p q_u : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 1) (hqu : q_u.Prime) (heq : 4 * q_u = 9 * p + 7) :
    2 * p < q_u ∧ q_u < 3 * p ∧ ¬ p ∣ q_u ^ 2 + q_u + 1 ∧ (p ∣ σ 1 (q_u ^ 4) → p ≤ 5261) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  refine ⟨by omega, by omega, fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have hid : 16 * (q_u ^ 2 + q_u + 1) = (4 * q_u) ^ 2 + 4 * (4 * q_u) + 16 := by ring
    rw [heq] at hid
    have hp93 : p ∣ 93 := (Nat.dvd_add_right (show p ∣ 81 * p ^ 2 + 162 * p by
      exact ⟨81 * p + 162, by ring⟩)).mp (by
        rw [show 81 * p ^ 2 + 162 * p + 93 = (9 * p + 7) ^ 2 + 4 * (9 * p + 7) + 16 by ring, ← hid]
        exact dvd_mul_of_dvd_right hd 16)
    rcases hp.dvd_mul.mp (show p ∣ 3 * 31 from hp93) with h3 | h31
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h31; omega
  · rw [sigma_pow4_eq_lc53z hqu] at hd
    have hid : 256 * (q_u ^ 4 + q_u ^ 3 + q_u ^ 2 + q_u + 1) =
        (4 * q_u) ^ 4 + 4 * (4 * q_u) ^ 3 + 16 * (4 * q_u) ^ 2 + 64 * (4 * q_u) + 256 := by ring
    rw [heq] at hid
    have hsplit : (9 * p + 7) ^ 4 + 4 * (9 * p + 7) ^ 3 + 16 * (9 * p + 7) ^ 2 + 64 * (9 * p + 7) + 256 =
        p * (6561 * p ^ 3 + 23328 * p ^ 2 + 31914 * p + 20232) + 5261 := by ring
    have hp5261 : p ∣ 5261 := (Nat.dvd_add_right ⟨6561 * p ^ 3 + 23328 * p ^ 2 + 31914 * p + 20232, rfl⟩).mp
      (hsplit ▸ hid ▸ dvd_mul_of_dvd_right hd 256)
    exact Nat.le_of_dvd (by decide) hp5261

private theorem alpha5_omega_s_two_e3_ge2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hωs2 : omega P.s = 2) (he3 : 2 ≤ P.m.factorization q₃) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  have hq3_236 : (q₃ : ℝ) ^ 236 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
    have h718 : (q₃ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p * q₁ * q₂ : ℕ) : ℝ) ^ 241 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq3.one_le) (by omega))
        (sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq2.pos)
          hF3.hR_all)
    have hq12 : ((P.p * q₁ * q₂ : ℕ) : ℝ) < (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by
      exact_mod_cast (calc P.p * q₁ * q₂ = P.p * (q₁ * q₂) := by ring
        _ < P.p * (q₃ * q₃) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' (lt_trans h12 h23) h23) P.hp_prime.pos
        _ = P.p * q₃ ^ 2 := by ring)
    refine lt_of_mul_lt_mul_right (a := (q₃ : ℝ) ^ 482) ?_ (by positivity)
    calc (q₃ : ℝ) ^ 236 * (q₃ : ℝ) ^ 482 = (q₃ : ℝ) ^ 718 := by rw [← pow_add]
      _ < K (1 / 240) ^ 240 * ((P.p * q₁ * q₂ : ℕ) : ℝ) ^ 241 := h718
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq12 (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  have hs_le : P.s ≤ q₃ ^ 2 := by
    have hsub : P.s.primeFactors ⊆ {q₁, q₂, q₃} :=
      hd_pf ▸ Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'
    calc P.s = ∏ r ∈ P.s.primeFactors, r := (Nat.prod_primeFactors_of_squarefree P.hs_squarefree).symm
      _ ≤ ∏ _r ∈ P.s.primeFactors, q₃ := Finset.prod_le_prod fun r hr ↦ by
          have hm := hsub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> omega
      _ = q₃ ^ P.s.primeFactors.card := Finset.prod_const q₃
      _ = q₃ ^ 2 := by rw [show P.s.primeFactors.card = 2 from hωs2]
  have hEu : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 482 :=
    lt_of_lt_of_le (abc240_s_bound_alpha5_lc53z hABC P hα5) (by
      rw [show (q₃ : ℝ) ^ 482 = ((q₃ : ℝ) ^ 2) ^ 241 by rw [← pow_mul]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs_le) 241) (by positivity))
  have hp_bd : (P.p : ℝ) ^ 51634 < K (1 / 240) ^ 228960 := by
    have h := elim_pow_lc53 (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hq3.pos)
      (by decide) (by decide) (by decide) hEu hq3_236
    rwa [show 711 * 236 - 241 * 482 = 51634 by decide, ← pow_mul, ← pow_mul, ← pow_add,
      show 480 * 236 + 240 * 482 = 228960 by decide] at h
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp_bd (by decide)

private theorem alpha5_omega_s_two_small_s_pair_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q_a q_b : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hs_eq : P.s = q_a * q_b)
    (hsmall : (q_a : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ))
    (hqb_lt : q_b < 2 * P.p ^ 2) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hqb_K : (q_b : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hqb_lt
  have hs2 : (P.s : ℝ) ^ 2 < K (1 / 240) ^ 6 * (P.p : ℝ) ^ 5 := by
    rw [show (P.s : ℝ) = (q_a : ℝ) * (q_b : ℝ) by exact_mod_cast hs_eq, mul_pow]
    have hqb_sq := pow_lt_pow_left₀ hqb_K (by positivity) (by decide : 2 ≠ 0)
    calc (q_a : ℝ) ^ 2 * (q_b : ℝ) ^ 2 < (K (1 / 240) ^ 4 * (P.p : ℝ)) * (K (1 / 240) * (P.p : ℝ) ^ 2) ^ 2 :=
          mul_lt_mul'' hsmall hqb_sq (by positivity) (by positivity)
      _ = K (1 / 240) ^ 6 * (P.p : ℝ) ^ 5 := by ring
  have hEu2 := pow_lt_pow_left₀ (abc240_s_bound_alpha5_lc53z hABC P hα5) (by positivity) (by decide : 2 ≠ 0)
  have hp217 : (P.p : ℝ) ^ 217 < K (1 / 240) ^ 2406 := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 1205) ?_ (by positivity)
    calc (P.p : ℝ) ^ 217 * (P.p : ℝ) ^ 1205 = ((P.p : ℝ) ^ 711) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 2 := hEu2
      _ = K (1 / 240) ^ 960 * ((P.s : ℝ) ^ 2) ^ 241 := by ring
      _ < K (1 / 240) ^ 960 * (K (1 / 240) ^ 6 * (P.p : ℝ) ^ 5) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs2 (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 2406 * (P.p : ℝ) ^ 1205 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp217 (by decide)

private theorem alpha5_omega_s_two_s_lt_10p2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) (hs_lt : P.s < 10 * P.p ^ 2) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hs_r : (P.s : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hs_lt
  have hp229 : (P.p : ℝ) ^ 229 < K (1 / 240) ^ 721 := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 482) ?_ (by positivity)
    calc (P.p : ℝ) ^ 229 * (P.p : ℝ) ^ 482 = (P.p : ℝ) ^ 711 := by rw [← pow_add]
      _ < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := abc240_s_bound_alpha5_lc53z hABC P hα5
      _ < K (1 / 240) ^ 480 * (K (1 / 240) * (P.p : ℝ) ^ 2) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_r (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 721 * (P.p : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp229 (by decide)

private theorem alpha5_omega_s_two_placement1_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq3 : q₃.Prime) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hs_eq : P.s = q₁ * q₂)
    (hq2_lt : q₂ < 2 * P.p ^ 2)
    (hU3 : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
      (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) ∨ 4 * q₃ = 9 * P.p + 7) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  rcases hU3 with hbd | hsmall | hqu
  · exact hbd
  · exact alpha5_omega_s_two_small_s_pair_lc53z hABC P hα5 hs_eq hsmall hq2_lt
  · have hq3_lt := (four_qu_eq_nine_p_add_seven_obstructions_lc53z P.hp_prime P.hp4 hq3 hqu).2.1
    exact alpha5_omega_s_two_s_lt_10p2_lc53z hABC P hα5 <| by
      calc P.s = q₁ * q₂ := hs_eq
        _ < (3 * P.p) * (3 * P.p) := Nat.mul_lt_mul'' (by omega) (by omega)
        _ < 10 * P.p ^ 2 := by nlinarith [P.hp_prime.pos]

private theorem alpha5_omega_s_two_kill_factor_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q_a q_b : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hqa : q_a.Prime) (hs_eq : P.s = q_a * q_b)
    {D_b E_b A B C : ℕ} (hA : 0 < A)
    (hqb_bd : (q_b : ℝ) < K (1 / 240) ^ D_b * (P.p : ℝ) ^ E_b)
    (hE_lt : 241 * E_b < 711)
    (hAC : 241 * C < (711 - 241 * E_b) * A)
    (h5B : 5 * ((480 + 241 * D_b) * A + 241 * B) < 200 * ((711 - 241 * E_b) * A - 241 * C))
    (hqa_bd : (q_a : ℝ) ^ A < K (1 / 240) ^ B * (P.p : ℝ) ^ C) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hp_qa : (P.p : ℝ) ^ (711 - 241 * E_b) < K (1 / 240) ^ (480 + 241 * D_b) * (q_a : ℝ) ^ 241 := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ (241 * E_b)) ?_ (by positivity)
    calc (P.p : ℝ) ^ (711 - 241 * E_b) * (P.p : ℝ) ^ (241 * E_b)
        = (P.p : ℝ) ^ 711 := by rw [← pow_add, Nat.sub_add_cancel hE_lt.le]
      _ < K (1 / 240) ^ 480 * ((q_a : ℝ) * (q_b : ℝ)) ^ 241 := by
          rwa [show (P.s : ℝ) = (q_a : ℝ) * (q_b : ℝ) by exact_mod_cast hs_eq] at hEu
      _ < K (1 / 240) ^ 480 * ((q_a : ℝ) * (K (1 / 240) ^ D_b * (P.p : ℝ) ^ E_b)) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hqb_bd (by exact_mod_cast hqa.pos))
            (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ (480 + 241 * D_b) * (q_a : ℝ) ^ 241) * (P.p : ℝ) ^ (241 * E_b) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
  have helim := elim_pow_lc53 (a := 711 - 241 * E_b) (b := 241) (c := A) (d := C)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hqa.pos) (by decide) hA
    (by rw [mul_comm]; exact hAC.le) hp_qa hqa_bd
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm C 241, mul_comm B 241] at helim
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK helim h5B

private theorem alpha5_omega_s_two_placement2_qu_e2_two_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₃) (hq3_lt : q₃ < 2 * P.p ^ 2)
    (he2_2 : P.m.factorization q₂ = 2) (he3_1 : P.m.factorization q₃ = 1)
    (hqu : 4 * q₂ = 9 * P.p + 7)
    (hb31_pos : 1 ≤ (σ 1 (q₃ ^ 2)).factorization q₁) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hobs := four_qu_eq_nine_p_add_seven_obstructions_lc53z P.hp_prime P.hp4 hq2 hqu
  have hq2_K : (q₂ : ℝ) < K (1 / 240) * (P.p : ℝ) :=
    real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hobs.2.1
  have hq1_K : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) := lt_trans (by exact_mod_cast h12) hq2_K
  have hq3_K : (q₃ : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hq3_lt
  have hp_lt_q2 : (P.p : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : P.p < q₂)
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  have hq1_s : q₁ ∣ P.s := hs_eq ▸ dvd_mul_right q₁ q₃
  have hq3_s : q₃ ∣ P.s := hs_eq ▸ dvd_mul_left q₃ q₁
  by_cases hc2 : P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))
  · exact real_lt_K_pow_of_le_5261_lc53z h19 P.hp_prime.one_le (hobs.2.2.2 (by rwa [he2_2] at hc2))
  · by_cases hq3_S2 : q₃ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))
    · have hq3_nS1 : ¬ q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1] at hsum
        have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
        have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hq3_S2
        omega
      rcases (by have := hF1.he1; omega : 2 ≤ P.m.factorization q₁ ∨ P.m.factorization q₁ = 1) with he1_2 | he1_1
      · have hF1' := sigma_supp_three_lc53z P hq1 hq3 hq2 (lt_trans h12 h23).ne h12.ne h23.ne'
          (hd_pf.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
        have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le)
          (show 718 ≤ 480 * P.m.factorization q₁ - 242 by omega))
          (sigma_even_abc_240_lc53 hABC hq1 (by omega) (Nat.mul_pos P.hp_prime.pos hq2.pos) (hF1'.hR_nb hq3_nS1))
        have hq1_718 : (q₁ : ℝ) ^ 718 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
          calc (q₁ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
            _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq2_K hp_pos)
                  (by positivity) (by decide)) (by positivity)
            _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
        exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq1 hs_eq (D_b := 1) (E_b := 2)
          (by decide) (by simpa only [pow_one] using hq3_K) (by decide) (by decide) (by decide) hq1_718
      · have hq1_nS2 : ¬ q₁ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
          have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
          rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, hF1.hd_s_e1 hq1_s he1_1, he3_1, mul_one] at hsum
          have h2 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd
          omega
        have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega) hq3.pos (hF2.hR_np_nb hc2 hq1_nS2)
        rw [he2_2, show 480 * 2 - 242 = 718 by decide] at h0
        have hp236 : (P.p : ℝ) ^ 236 < K (1 / 240) ^ 481 := by
          refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 482) ?_ (by positivity)
          calc (P.p : ℝ) ^ 236 * (P.p : ℝ) ^ 482 = (P.p : ℝ) ^ 718 := by rw [← pow_add]
            _ < (q₂ : ℝ) ^ 718 := pow_lt_pow_left₀ hp_lt_q2 (by positivity) (by decide)
            _ < K (1 / 240) ^ 240 * (q₃ : ℝ) ^ 241 := h0
            _ < K (1 / 240) ^ 240 * (K (1 / 240) * (P.p : ℝ) ^ 2) ^ 241 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_K (by positivity) (by decide)) (by positivity)
            _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp236 (by decide)
    · have hF2' := sigma_supp_three_lc53z P hq2 hq3 hq1 h23.ne h12.ne' (lt_trans h12 h23).ne'
        (hd_pf.trans triple_perm_lc53z.2.2.1)
      have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega) hq1.pos (hF2'.hR_np_nb hc2 hq3_S2)
      rw [he2_2, show 480 * 2 - 242 = 718 by decide] at h0
      have hp477 : (P.p : ℝ) ^ 477 < K (1 / 240) ^ 481 := by
        refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 241) ?_ (by positivity)
        calc (P.p : ℝ) ^ 477 * (P.p : ℝ) ^ 241 = (P.p : ℝ) ^ 718 := by rw [← pow_add]
          _ < (q₂ : ℝ) ^ 718 := pow_lt_pow_left₀ hp_lt_q2 (by positivity) (by decide)
          _ < K (1 / 240) ^ 240 * (q₁ : ℝ) ^ 241 := h0
          _ < K (1 / 240) ^ 240 * (K (1 / 240) * (P.p : ℝ)) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_K (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 241 := by rw [mul_pow]; ring
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp477 (by decide)

private theorem alpha5_omega_s_two_placement2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₃) (hq3_lt : q₃ < 2 * P.p ^ 2) (he3_1 : P.m.factorization q₃ = 1)
    (hU3 : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
      (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) ∨ 4 * q₂ = 9 * P.p + 7) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  rcases hU3 with hbd | hsmall | hqu
  · exact hbd
  · exact alpha5_omega_s_two_small_s_pair_lc53z hABC P hα5 hs_eq hsmall hq3_lt
  · have hobs := four_qu_eq_nine_p_add_seven_obstructions_lc53z P.hp_prime P.hp4 hq2 hqu
    have hq2_K : (q₂ : ℝ) < K (1 / 240) * (P.p : ℝ) :=
      real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hobs.2.1
    have hq1_K : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) := lt_trans (by exact_mod_cast h12) hq2_K
    have hq3_K : (q₃ : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
      simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hq3_lt
    have hp_lt_q2 : (P.p : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : P.p < q₂)
    have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
    have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
      (hd_pf.trans triple_perm_lc53z.1)
    have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
      (hd_pf.trans triple_perm_lc53z.2.1)
    have hq3_s : q₃ ∣ P.s := hs_eq ▸ dvd_mul_left q₃ q₁
    have hq3_ge3 : 3 ≤ q₃ := by have := hq3.two_le; have := Nat.odd_iff.mp hq3_odd; omega
    by_cases hc3 : P.p ∣ σ 1 (q₃ ^ 2)
    · rw [sigma_sq_eq_phi3_lc53z hq3] at hc3
      have hq3_5p := alpha5_vieta_q_lt_5p_lc53z P hα5 hq3 hq3_odd hq3_ge3 hq3_s hF1.hp_ne_c hc3
      have hq3_Kp : (q₃ : ℝ) ^ 1 < K (1 / 240) ^ 1 * (P.p : ℝ) ^ 1 := by
        simpa only [pow_one] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq3_5p
      exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq3 (hs_eq.trans (mul_comm _ _)) (D_b := 1) (E_b := 1)
        (by decide) (by simpa only [pow_one] using hq1_K) (by decide) (by decide) (by decide) hq3_Kp
    · set b31 := (σ 1 (q₃ ^ 2)).factorization q₁
      set b32 := (σ 1 (q₃ ^ 2)).factorization q₂
      have hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32 := by
        have h := hF3.hS_eq; rw [he3_1, mul_one] at h
        conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq3, h]
        rw [Nat.factorization_eq_zero_of_not_dvd hc3, pow_zero, one_mul]
      rcases (by omega : b31 + b32 ≤ 3 ∨ 5 ≤ b31 + b32 ∨ b31 + b32 = 4) with hle3 | hge5 | heq4
      · have hq3_sq : (q₃ : ℝ) ^ 2 < K (1 / 240) ^ 3 * (P.p : ℝ) ^ 3 := by
          have h1 : (q₃ : ℝ) ^ 2 < (q₂ : ℝ) ^ 3 := by
            exact_mod_cast (calc q₃ ^ 2 < q₃ ^ 2 + q₃ + 1 := by nlinarith
              _ = q₁ ^ b31 * q₂ ^ b32 := hS3_eq
              _ ≤ q₂ ^ b31 * q₂ ^ b32 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h12.le b31)
              _ = q₂ ^ (b31 + b32) := (pow_add q₂ b31 b32).symm
              _ ≤ q₂ ^ 3 := Nat.pow_le_pow_right hq2.pos hle3)
          calc (q₃ : ℝ) ^ 2 < (q₂ : ℝ) ^ 3 := h1
            _ < (K (1 / 240) * (P.p : ℝ)) ^ 3 := pow_lt_pow_left₀ hq2_K (by positivity) (by decide)
            _ = K (1 / 240) ^ 3 * (P.p : ℝ) ^ 3 := by ring
        exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq3 (hs_eq.trans (mul_comm _ _)) (D_b := 1) (E_b := 1)
          (by decide) (by simpa only [pow_one] using hq1_K) (by decide) (by decide) (by decide) hq3_sq
      · have hq1_5 : (q₁ : ℝ) ^ 5 < K (1 / 240) ^ 1 * (P.p : ℝ) ^ 4 := by
          have h1 : q₁ ^ 5 < 8 * P.p ^ 4 := by
            calc q₁ ^ 5 ≤ q₁ ^ (b31 + b32) := Nat.pow_le_pow_right hq1.pos hge5
              _ = q₁ ^ b31 * q₁ ^ b32 := pow_add q₁ b31 b32
              _ ≤ q₁ ^ b31 * q₂ ^ b32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h12.le b32)
              _ = q₃ ^ 2 + q₃ + 1 := hS3_eq.symm
              _ < 2 * q₃ ^ 2 := by nlinarith [hq3.two_le]
              _ < 2 * (2 * P.p ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq3_lt (by decide)) (by decide)
              _ = 8 * P.p ^ 4 := by ring
          simpa only [pow_one, Nat.cast_pow] using
            real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 4) h1
        exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq1 hs_eq (D_b := 1) (E_b := 2)
          (by decide) (by simpa only [pow_one] using hq3_K) (by decide) (by decide) (by decide) hq1_5
      · have hb31_pos : 1 ≤ b31 := by
          by_contra h0
          have hb31_0 : b31 = 0 := by omega
          rw [hb31_0, show b32 = 4 by omega, pow_zero, one_mul] at hS3_eq
          exact not_isSquare_phi3 hq3.one_le ⟨q₂ ^ 2, by rw [hS3_eq]; ring⟩
        rcases (by have := hF2.he1; omega : P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2 ∨ 3 ≤ P.m.factorization q₂)
          with he2_1 | he2_2 | he2_3
        · have hS2_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ (σ 1 (q₂ ^ 2)).factorization q₁ * q₃ ^ (σ 1 (q₂ ^ 2)).factorization q₃ := by
            have h := hF2.hS_eq; rw [he2_1, mul_one] at h
            conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq2, h]
            rw [Nat.factorization_eq_zero_of_not_dvd (by rw [sigma_sq_eq_phi3_lc53z hq2]; exact hobs.2.2.1),
              pow_zero, one_mul]
          set b21 := (σ 1 (q₂ ^ 2)).factorization q₁; set b23 := (σ 1 (q₂ ^ 2)).factorization q₃
          have hb23_le1 : b23 ≤ 1 := by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1, he2_1, mul_one] at hsum; omega
          rcases (by omega : b23 = 0 ∨ b23 = 1) with hb23_0 | hb23_1
          · rw [hb23_0, pow_zero, mul_one] at hS2_eq
            have hb21_3 : 3 ≤ b21 := by
              rcases (by omega : b21 = 0 ∨ b21 = 1 ∨ b21 = 2 ∨ 3 ≤ b21) with h0 | h1 | h2 | h3
              · rw [h0, pow_zero] at hS2_eq; nlinarith [hq2.two_le]
              · rw [h1, pow_one] at hS2_eq; nlinarith [hq2.two_le]
              · exact absurd ⟨q₁, by rw [hS2_eq, h2, sq]⟩ (not_isSquare_phi3 hq2.one_le)
              · exact h3
            have hq2_4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq2 hq1 hb21_3 hS2_eq
            exact p_pow5_lt_of_scaled_lc53z hp1 hK (A := 1) (B := 4)
              (by simpa only [pow_one] using lt_trans hp_lt_q2 hq2_4) (by decide)
          · rw [hb23_1, pow_one] at hS2_eq
            rcases Nat.eq_zero_or_pos b21 with hb21_0 | hb21_pos
            · exfalso; rw [hb21_0, pow_zero, one_mul] at hS2_eq; nlinarith [hobs.1]
            · exact alpha5_omega_s_two_s_lt_10p2_lc53z hABC P hα5 <| by
                have h1 : q₁ * q₃ ≤ q₁ ^ b21 * q₃ :=
                  Nat.mul_le_mul_right q₃ (by simpa only [pow_one] using Nat.pow_le_pow_right hq1.pos hb21_pos)
                have h2 : q₂ ^ 2 + q₂ + 1 < 10 * P.p ^ 2 := by nlinarith [hobs.2.1, P.hp_prime.two_le]
                omega
        · exact alpha5_omega_s_two_placement2_qu_e2_two_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf
            hs_eq hq3_lt he2_2 he3_1 hqu hb31_pos
        · have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le)
            (show 1198 ≤ 480 * P.m.factorization q₂ - 242 by omega))
            (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos)
              hF2.hR_all)
          have hp234 : (P.p : ℝ) ^ 234 < K (1 / 240) ^ 722 := by
            refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 964) ?_ (by positivity)
            calc (P.p : ℝ) ^ 234 * (P.p : ℝ) ^ 964 = (P.p : ℝ) ^ 1198 := by rw [← pow_add]
              _ < (q₂ : ℝ) ^ 1198 := pow_lt_pow_left₀ hp_lt_q2 (by positivity) (by decide)
              _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
              _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ)) * (K (1 / 240) * (P.p : ℝ) ^ 2)) ^ 241 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' (mul_lt_mul_of_pos_left hq1_K hp_pos) hq3_K
                    (by positivity) (by positivity)) (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964 := by ring
          exact p_pow5_lt_of_scaled_lc53z hp1 hK hp234 (by decide)

private theorem alpha5_omega_s_two_placement3_A2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₂ * q₃) (_hq2_lt : q₂ < 2 * P.p ^ 2) (hq3_lt : q₃ < 2 * P.p ^ 2)
    (he2_2 : 2 ≤ P.m.factorization q₂) (he3_1 : P.m.factorization q₃ = 1)
    (hqu : 4 * q₁ = 9 * P.p + 7) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hobs := four_qu_eq_nine_p_add_seven_obstructions_lc53z P.hp_prime P.hp4 hq1 hqu
  have hq1_K : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) :=
    real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hobs.2.1
  have hq3_K : (q₃ : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hq3_lt
  have hp_lt_q1 : (P.p : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : P.p < q₁)
  have hq3_s : q₃ ∣ P.s := hs_eq ▸ dvd_mul_left q₃ q₂
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  rcases (by omega : 3 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 2) with he2_3 | he2_eq2
  · have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le)
      (show 1198 ≤ 480 * P.m.factorization q₂ - 242 by omega))
      (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos)
        hF2.hR_all)
    have hq2_1198 : (q₂ : ℝ) ^ 1198 < K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964 := by
      calc (q₂ : ℝ) ^ 1198 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ)) * (K (1 / 240) * (P.p : ℝ) ^ 2)) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' (mul_lt_mul_of_pos_left hq1_K hp_pos) hq3_K
              (by positivity) (by positivity)) (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964 := by ring
    exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq2 hs_eq (D_b := 1) (E_b := 2)
      (by decide) (by simpa only [pow_one] using hq3_K) (by decide) (by decide) (by decide) hq2_1198
  · have hq2_718 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964 := by
      have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega)
        (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos) hF2.hR_all
      rw [he2_eq2, show 480 * 2 - 242 = 718 by decide] at h0
      calc (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ)) * (K (1 / 240) * (P.p : ℝ) ^ 2)) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' (mul_lt_mul_of_pos_left hq1_K hp_pos) hq3_K
              (by positivity) (by positivity)) (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964 := by ring
    rcases (by have := hF1.he1; omega : P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2 ∨ 3 ≤ P.m.factorization q₁)
      with he1_1 | he1_2 | he1_3
    · have hS1_eq : q₁ ^ 2 + q₁ + 1 = q₂ ^ (σ 1 (q₁ ^ 2)).factorization q₂ * q₃ ^ (σ 1 (q₁ ^ 2)).factorization q₃ := by
        have h := hF1.hS_eq; rw [he1_1, mul_one] at h
        conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq1, h]
        rw [Nat.factorization_eq_zero_of_not_dvd (by rw [sigma_sq_eq_phi3_lc53z hq1]; exact hobs.2.2.1),
          pow_zero, one_mul]
      set b12 := (σ 1 (q₁ ^ 2)).factorization q₂; set b13 := (σ 1 (q₁ ^ 2)).factorization q₃
      have hb13_le1 : b13 ≤ 1 := by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1, he1_1, mul_one] at hsum; omega
      rcases (by omega : b13 = 0 ∨ b13 = 1) with hb13_0 | hb13_1
      · rw [hb13_0, pow_zero, mul_one] at hS1_eq
        rcases (by omega : b12 = 0 ∨ b12 = 1 ∨ b12 = 2 ∨ 3 ≤ b12) with h0 | h1 | h2 | hb12_3
        · rw [h0, pow_zero] at hS1_eq; nlinarith [hq1.two_le]
        · exfalso; rw [h1, pow_one] at hS1_eq; nlinarith [hobs.1]
        · exact absurd ⟨q₂, by rw [hS1_eq, h2, sq]⟩ (not_isSquare_phi3 hq1.one_le)
        · have hq1_4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq1 hq2 hb12_3 hS1_eq
          exact p_pow5_lt_of_scaled_lc53z hp1 hK (A := 1) (B := 4)
            (by simpa only [pow_one] using lt_trans hp_lt_q1 hq1_4) (by decide)
      · rw [hb13_1, pow_one] at hS1_eq
        rcases Nat.eq_zero_or_pos b12 with hb12_0 | hb12_pos
        · exfalso; rw [hb12_0, pow_zero, one_mul] at hS1_eq; nlinarith [hobs.1]
        · exact alpha5_omega_s_two_s_lt_10p2_lc53z hABC P hα5 <| by
            have h1 : q₂ * q₃ ≤ q₂ ^ b12 * q₃ :=
              Nat.mul_le_mul_right q₃ (by simpa only [pow_one] using Nat.pow_le_pow_right hq2.pos hb12_pos)
            have h2 : q₁ ^ 2 + q₁ + 1 < 10 * P.p ^ 2 := by nlinarith [hobs.2.1, P.hp_prime.two_le]
            omega
    · by_cases hc1 : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
      · exact real_lt_K_pow_of_le_5261_lc53z h19 P.hp_prime.one_le (hobs.2.2.2 (by rwa [he1_2] at hc1))
      · by_cases hq3_S1 : q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
        · have hq3_nS2 : ¬ q₃ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1] at hsum
            have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hq3_S1
            have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd; omega
          have hF2' := sigma_supp_three_lc53z P hq2 hq3 hq1 h23.ne h12.ne' (lt_trans h12 h23).ne'
            (hd_pf.trans triple_perm_lc53z.2.2.1)
          have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos P.hp_prime.pos hq1.pos)
            (hF2'.hR_nb hq3_nS2)
          rw [he2_eq2, show 480 * 2 - 242 = 718 by decide] at h0
          have hq2_bd : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
            calc (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
              _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq1_K hp_pos)
                    (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
          exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq2 hs_eq (D_b := 1) (E_b := 2)
            (by decide) (by simpa only [pow_one] using hq3_K) (by decide) (by decide) (by decide) hq2_bd
        · have hF1' := sigma_supp_three_lc53z P hq1 hq3 hq2 (lt_trans h12 h23).ne h12.ne h23.ne'
            (hd_pf.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
          have h0 := sigma_even_abc_240_lc53 hABC hq1 (by omega) hq2.pos (hF1'.hR_np_nb hc1 hq3_S1)
          rw [he1_2, show 480 * 2 - 242 = 718 by decide] at h0
          have hp_bd : (P.p : ℝ) ^ 283200 < K (1 / 240) ^ 346322 := by
            refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 232324) ?_ (by positivity)
            calc (P.p : ℝ) ^ 283200 * (P.p : ℝ) ^ 232324 = ((P.p : ℝ) ^ 718) ^ 718 := by rw [← pow_add, ← pow_mul]
              _ < ((q₁ : ℝ) ^ 718) ^ 718 := pow_lt_pow_left₀ (pow_lt_pow_left₀ hp_lt_q1 (by positivity) (by decide)) (by positivity) (by decide)
              _ < (K (1 / 240) ^ 240 * (q₂ : ℝ) ^ 241) ^ 718 := pow_lt_pow_left₀ h0 (by positivity) (by decide)
              _ = K (1 / 240) ^ 172320 * ((q₂ : ℝ) ^ 718) ^ 241 := by ring
              _ < K (1 / 240) ^ 172320 * (K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964) ^ 241 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_718 (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 346322 * (P.p : ℝ) ^ 232324 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
          exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le)
        (show 1198 ≤ 480 * P.m.factorization q₁ - 242 by omega))
        (sigma_even_abc_240_lc53 hABC hq1 (by omega) (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq2.pos) hq3.pos)
          hF1.hR_all)
      have hq1_1198 : (q₁ : ℝ) ^ 1198 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 241 := by
        calc (q₁ : ℝ) ^ 1198 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
          _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ) * (K (1 / 240) * (P.p : ℝ) ^ 2)) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq3_K (mul_pos hp_pos hq2_pos))
                (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 241 := by ring
      have hp_bd : (P.p : ℝ) ^ 108726 < K (1 / 240) ^ 519360 := by
        refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 751438) ?_ (by positivity)
        calc (P.p : ℝ) ^ 108726 * (P.p : ℝ) ^ 751438 = ((P.p : ℝ) ^ 1198) ^ 718 := by rw [← pow_add, ← pow_mul]
          _ < ((q₁ : ℝ) ^ 1198) ^ 718 := pow_lt_pow_left₀ (pow_lt_pow_left₀ hp_lt_q1 (by positivity) (by decide)) (by positivity) (by decide)
          _ < (K (1 / 240) ^ 481 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 241) ^ 718 := pow_lt_pow_left₀ hq1_1198 (by positivity) (by decide)
          _ = K (1 / 240) ^ 345358 * (P.p : ℝ) ^ 519114 * ((q₂ : ℝ) ^ 718) ^ 241 := by ring
          _ < K (1 / 240) ^ 345358 * (P.p : ℝ) ^ 519114 * (K (1 / 240) ^ 722 * (P.p : ℝ) ^ 964) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_718 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 519360 * (P.p : ℝ) ^ 751438 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)

private theorem alpha5_omega_s_two_placement3_B_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (hq1_ge3 : 3 ≤ q₁) (hq2_odd : Odd q₂)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₂ * q₃) (hq3_lt : q₃ < 2 * P.p ^ 2)
    (he2_1 : P.m.factorization q₂ = 1) (he3_1 : P.m.factorization q₃ = 1)
    (hc3 : ¬ P.p ∣ σ 1 (q₃ ^ 2))
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241)
    (hU3 : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
      (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) ∨ 4 * q₁ = 9 * P.p + 7) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hq3_K : (q₃ : ℝ) < K (1 / 240) * (P.p : ℝ) ^ 2 := by
    simpa only [Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) (pow_pos P.hp_prime.pos 2) hq3_lt
  have hq2_s : q₂ ∣ P.s := hs_eq ▸ dvd_mul_right q₂ q₃
  have hq3_s : q₃ ∣ P.s := hs_eq ▸ dvd_mul_left q₃ q₂
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  set b31 := (σ 1 (q₃ ^ 2)).factorization q₁
  set b32 := (σ 1 (q₃ ^ 2)).factorization q₂
  have hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32 := by
    have h := hF3.hS_eq; rw [he3_1, mul_one] at h
    conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq3, h]
    rw [Nat.factorization_eq_zero_of_not_dvd hc3, pow_zero, one_mul]
  have hb32_le1 : b32 ≤ 1 := by
    have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
    rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1, he3_1, mul_one] at hsum; omega
  rcases (by omega : b32 = 0 ∨ b32 = 1) with hb32_0 | hb32_1
  · left; rw [hb32_0, pow_zero, mul_one] at hS3_eq
    have hb31_3 : 3 ≤ b31 := by
      rcases (by omega : b31 = 0 ∨ b31 = 1 ∨ b31 = 2 ∨ 3 ≤ b31) with h0 | h1 | h2 | h3
      · rw [h0, pow_zero] at hS3_eq; nlinarith [hq3.two_le]
      · rw [h1, pow_one] at hS3_eq; nlinarith [hq3.two_le]
      · exact absurd ⟨q₁, by rw [hS3_eq, h2, sq]⟩ (not_isSquare_phi3 hq3.one_le)
      · exact h3
    have hq3_4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq3 hq1 hb31_3 hS3_eq
    have hs_8 : (P.s : ℝ) < K (1 / 240) ^ 8 := by
      rw [show (P.s : ℝ) = (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq]
      exact lt_of_lt_of_eq (mul_lt_mul'' (lt_trans (by exact_mod_cast h23) hq3_4) hq3_4 (by positivity) (by positivity)) (by ring)
    have hp711 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 2408 := lt_of_lt_of_eq (lt_trans hEu
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_8 (by positivity) (by decide)) (by positivity))) (by ring)
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp711 (by decide)
  · have hq2_nS1 : ¬ q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
      have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
      rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1, he3_1, mul_one] at hsum
      have h1 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd; omega
    have hb31_le : b31 ≤ 2 * P.m.factorization q₁ := by
      have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
      rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, he3_1, mul_one] at hsum
      exact le_trans (by omega) hF1.hd_le
    by_cases hq3_S1 : q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
    · have hq3_nS2 : ¬ q₃ ∣ σ 1 (q₂ ^ 2) := fun hd ↦ by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1, he2_1, mul_one] at hsum
        have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hq3_S1
        have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd; omega
      left
      by_cases hc2 : P.p ∣ σ 1 (q₂ ^ 2)
      · rw [sigma_sq_eq_phi3_lc53z hq2] at hc2
        have hq2_5p := alpha5_vieta_q_lt_5p_lc53z P hα5 hq2 hq2_odd (by omega) hq2_s hF1.hp_ne_b hc2
        have hq2_Kp : (q₂ : ℝ) < K (1 / 240) * (P.p : ℝ) :=
          real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq2_5p
        rcases hU3 with hbd | hsmall | hqu
        · exact hbd
        · have hq3_476 : (q₃ : ℝ) ^ 476 < K (1 / 240) ^ 1926 * (P.p : ℝ) ^ 723 := by
            have hsq := pow_lt_pow_left₀ hC3_np (by positivity) (by decide : 2 ≠ 0)
            calc (q₃ : ℝ) ^ 476 = ((q₃ : ℝ) ^ 238) ^ 2 := by rw [← pow_mul]
              _ < (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 2 := hsq
              _ = K (1 / 240) ^ 480 * ((q₁ : ℝ) ^ 2) ^ 241 * (q₂ : ℝ) ^ 482 := by ring
              _ < K (1 / 240) ^ 480 * (K (1 / 240) ^ 4 * (P.p : ℝ)) ^ 241 * (K (1 / 240) * (P.p : ℝ)) ^ 482 :=
                  mul_lt_mul'' (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsmall (by positivity) (by decide)) (by positivity))
                    (pow_lt_pow_left₀ hq2_Kp (by positivity) (by decide)) (by positivity) (by positivity)
              _ = K (1 / 240) ^ 1926 * (P.p : ℝ) ^ 723 := by rw [mul_pow, mul_pow, ← pow_mul]; ring
          have hs_476 : (P.s : ℝ) ^ 476 < K (1 / 240) ^ 2402 * (P.p : ℝ) ^ 1199 := by
            rw [show (P.s : ℝ) = (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow]
            exact lt_of_lt_of_eq (mul_lt_mul'' (pow_lt_pow_left₀ hq2_Kp (by positivity) (by decide))
              hq3_476 (by positivity) (by positivity)) (by ring)
          have hp_bd : (P.p : ℝ) ^ 49477 < K (1 / 240) ^ 807362 := by
            have h := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_476
            rwa [show 711 * 476 - 1199 * 241 = 49477 by decide, ← pow_mul, ← pow_mul, ← pow_add,
              show 480 * 476 + 2402 * 241 = 807362 by decide] at h
          exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
        · have hobs := four_qu_eq_nine_p_add_seven_obstructions_lc53z P.hp_prime P.hp4 hq1 hqu
          have hp_lt_q1 : (P.p : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : P.p < q₁)
          have hS1_fac3 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₃ = 1 := by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1] at hsum
            have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hq3_S1; omega
          rcases (by have := hF1.he1; omega : P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2 ∨ 3 ≤ P.m.factorization q₁)
            with he1_1 | he1_2 | he1_3
          · exfalso
            have hS1_eq : q₁ ^ 2 + q₁ + 1 = q₃ := by
              have h := hF1.hS_eq
              rw [he1_1, mul_one] at h hq2_nS1 hS1_fac3
              conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq1, h]
              rw [Nat.factorization_eq_zero_of_not_dvd (by rw [sigma_sq_eq_phi3_lc53z hq1]; exact hobs.2.2.1),
                Nat.factorization_eq_zero_of_not_dvd hq2_nS1, hS1_fac3, pow_zero, pow_zero, pow_one, one_mul, one_mul]
            nlinarith [hobs.1]
          · by_cases hc1 : P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
            · exact real_lt_K_pow_of_le_5261_lc53z h19 P.hp_prime.one_le (hobs.2.2.2 (by rwa [he1_2] at hc1))
            · exfalso
              have hS1_eq : σ 1 (q₁ ^ 4) = q₃ := by
                have h := hF1.hS_eq
                rw [he1_2] at h hc1 hq2_nS1 hS1_fac3
                conv_lhs => rw [h]
                rw [Nat.factorization_eq_zero_of_not_dvd hc1,
                  Nat.factorization_eq_zero_of_not_dvd hq2_nS1, hS1_fac3, pow_zero, pow_zero, pow_one, one_mul, one_mul]
              have hgt : q₁ ^ 4 < q₃ := hS1_eq ▸ pow_lt_sigma_lc53z hq1 (by decide)
              have h4 : 16 * P.p ^ 4 < q₁ ^ 4 := by
                have : (2 * P.p) ^ 4 < q₁ ^ 4 := Nat.pow_lt_pow_left hobs.1 (by decide)
                linarith
              have hp2 : 2 * P.p ^ 2 < 16 * P.p ^ 4 := by nlinarith [P.hp_prime.two_le]
              omega
          · have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le)
              (show 1198 ≤ 480 * P.m.factorization q₁ - 242 by omega))
              (sigma_even_abc_240_lc53 hABC hq1 (by omega) (Nat.mul_pos P.hp_prime.pos hq3.pos)
                (hF1.hR_nb hq2_nS1))
            have hp475 : (P.p : ℝ) ^ 475 < K (1 / 240) ^ 481 := by
              refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 723) ?_ (by positivity)
              calc (P.p : ℝ) ^ 475 * (P.p : ℝ) ^ 723 = (P.p : ℝ) ^ 1198 := by rw [← pow_add]
                _ < (q₁ : ℝ) ^ 1198 := pow_lt_pow_left₀ hp_lt_q1 (by positivity) (by decide)
                _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
                _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ) ^ 2)) ^ 241 :=
                    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq3_K hp_pos)
                      (by positivity) (by decide)) (by positivity)
                _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 723 := by ring
            exact p_pow5_lt_of_scaled_lc53z hp1 hK hp475 (by decide)
      · set b21 := (σ 1 (q₂ ^ 2)).factorization q₁
        have hS2_eq : q₂ ^ 2 + q₂ + 1 = q₁ ^ b21 := by
          have h := hF2.hS_eq; rw [he2_1, mul_one] at h
          conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq2, h]
          rw [Nat.factorization_eq_zero_of_not_dvd hc2,
            Nat.factorization_eq_zero_of_not_dvd hq3_nS2, pow_zero, pow_zero, one_mul, mul_one]
        have hb21_3 : 3 ≤ b21 := by
          rcases (by omega : b21 = 0 ∨ b21 = 1 ∨ b21 = 2 ∨ 3 ≤ b21) with h0 | h1 | h2 | h3
          · rw [h0, pow_zero] at hS2_eq; nlinarith [hq2.two_le]
          · rw [h1, pow_one] at hS2_eq; nlinarith [hq2.two_le]
          · exact absurd ⟨q₁, by rw [hS2_eq, h2, sq]⟩ (not_isSquare_phi3 hq2.one_le)
          · exact h3
        have hq2_4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq2 hq1 hb21_3 hS2_eq
        exact alpha5_omega_s_two_kill_factor_lc53z hABC P hα5 hq2 hs_eq (D_b := 1) (E_b := 2) (A := 1) (B := 4) (C := 0)
          (by decide) (by simpa only [pow_one] using hq3_K) (by decide) (by decide) (by decide)
          (by simpa only [pow_one, pow_zero, mul_one] using hq2_4)
    · -- `¬ q₃ ∣ S₁`: `S₁ = P.p ^ c₁` (`c₁ = 1` ⇒ `q₃ < P.p` ⇒ `P.s < P.p ^ 2`; `2 ≤ c₁` ⇒ `abc48`).
      set c₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p
      have hS1_eq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = P.p ^ c₁ := by
        have h := hF1.hS_eq
        conv_lhs => rw [h]
        rw [Nat.factorization_eq_zero_of_not_dvd hq2_nS1, Nat.factorization_eq_zero_of_not_dvd hq3_S1,
          pow_zero, pow_zero, mul_one, mul_one]
      rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ 2 ≤ c₁) with hc0 | hc1 | hc2
      · exfalso; rw [hc0, pow_zero] at hS1_eq
        have := pow_lt_sigma_lc53z hq1 (a := 2 * P.m.factorization q₁) (by have := hF1.he1; omega)
        have := Nat.one_le_pow (2 * P.m.factorization q₁) q₁ hq1.pos; omega
      · left; rw [hc1, pow_one] at hS1_eq
        have hq1_pow_lt_p : q₁ ^ (2 * P.m.factorization q₁) < P.p :=
          hS1_eq ▸ pow_lt_sigma_lc53z hq1 (by have := hF1.he1; omega)
        have hq3_lt_p : q₃ < P.p := Nat.lt_of_mul_lt_mul_right (a := q₃) <| by
          calc q₃ * q₃ < q₃ ^ 2 + q₃ + 1 := by nlinarith
            _ = q₁ ^ b31 * q₂ := by rw [hS3_eq, hb32_1, pow_one]
            _ < q₁ ^ (2 * P.m.factorization q₁) * q₃ :=
                Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right hq1.pos hb31_le) h23 (pow_pos hq1.pos _)
            _ < P.p * q₃ := Nat.mul_lt_mul_of_pos_right hq1_pow_lt_p hq3.pos
        exact alpha5_omega_s_two_s_lt_10p2_lc53z hABC P hα5 <| by
          calc P.s = q₂ * q₃ := hs_eq
            _ < P.p * P.p := Nat.mul_lt_mul'' (lt_trans h23 hq3_lt_p) hq3_lt_p
            _ < 10 * P.p ^ 2 := by nlinarith [P.hp_prime.pos]
      · right
        exact (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hq1 hq1_ge3 P.hp_prime hF1.he1 hc2 hS1_eq).2

private theorem alpha5_omega_s_two_placement3_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (hq1_ge3 : 3 ≤ q₁) (hq2_odd : Odd q₂) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₂ * q₃) (hq2_lt : q₂ < 2 * P.p ^ 2) (hq3_lt : q₃ < 2 * P.p ^ 2)
    (he3_1 : P.m.factorization q₃ = 1)
    (hU3 : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨
      (q₁ : ℝ) ^ 2 < K (1 / 240) ^ 4 * (P.p : ℝ) ∨ 4 * q₁ = 9 * P.p + 7) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq3.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hq3_s : q₃ ∣ P.s := hs_eq ▸ dvd_mul_left q₃ q₂
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  by_cases hc3 : P.p ∣ σ 1 (q₃ ^ 2)
  · left; rw [sigma_sq_eq_phi3_lc53z hq3] at hc3
    have hlt5 := alpha5_vieta_q_lt_5p_lc53z P hα5 hq3 hq3_odd (by omega) hq3_s hF1.hp_ne_c hc3
    have hs_lt : (P.s : ℝ) < K (1 / 240) ^ 2 * (P.p : ℝ) ^ 2 := by
      have h1 : P.s < 25 * P.p ^ 2 := by
        calc P.s = q₂ * q₃ := hs_eq
          _ < (5 * P.p) * (5 * P.p) := Nat.mul_lt_mul'' (lt_trans h23 hlt5) hlt5
          _ = 25 * P.p ^ 2 := by ring
      have h25 : (25 : ℝ) < K (1 / 240) ^ 2 := lt_trans (by norm_num : (25 : ℝ) < (19 : ℝ) ^ 2)
        (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
      calc (P.s : ℝ) < (25 : ℝ) * (P.p : ℝ) ^ 2 := by exact_mod_cast h1
        _ < K (1 / 240) ^ 2 * (P.p : ℝ) ^ 2 := mul_lt_mul_of_pos_right h25 (pow_pos hp_pos 2)
    have hp229 : (P.p : ℝ) ^ 229 < K (1 / 240) ^ 962 := by
      refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 482) ?_ (by positivity)
      calc (P.p : ℝ) ^ 229 * (P.p : ℝ) ^ 482 = (P.p : ℝ) ^ 711 := by rw [← pow_add]
        _ < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := hEu
        _ < K (1 / 240) ^ 480 * (K (1 / 240) ^ 2 * (P.p : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 962 * (P.p : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp229 (by decide)
  · have hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := by
      have h0 := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos hq1.pos hq2.pos)
        (hF3.hR_np (by rwa [he3_1, mul_one]))
      rw [he3_1, show 480 * 1 - 242 = 238 by decide] at h0
      simpa only [Nat.cast_mul] using h0
    rcases (by have := hF2.he1; omega : 2 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 1) with he2_2 | he2_1
    · left
      rcases hU3 with hbd | hsmall | hqu
      · exact hbd
      · have hC2 : (q₂ : ℝ) ^ 1436 < (K (1 / 240) ^ 1444 * (P.p : ℝ) ^ 723) * (q₃ : ℝ) ^ 482 := by
          have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le)
            (show 718 ≤ 480 * P.m.factorization q₂ - 242 by omega))
            (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos)
              hF2.hR_all)
          have hsq := pow_lt_pow_left₀ h0 (by positivity) (by decide : 2 ≠ 0)
          calc (q₂ : ℝ) ^ 1436 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_mul]
            _ < (K (1 / 240) ^ 240 * ((P.p * q₁ * q₃ : ℕ) : ℝ) ^ 241) ^ 2 := hsq
            _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * ((q₁ : ℝ) ^ 2) ^ 241 * (q₃ : ℝ) ^ 482 := by push_cast; ring
            _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (K (1 / 240) ^ 4 * (P.p : ℝ)) ^ 241 * (q₃ : ℝ) ^ 482 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsmall (by positivity) (by decide))
                  (by positivity)) (by positivity)
            _ = (K (1 / 240) ^ 1444 * (P.p : ℝ) ^ 723) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
        have hC3 : (q₃ : ℝ) ^ 476 < (K (1 / 240) ^ 1444 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 482 := by
          have hsq := pow_lt_pow_left₀ hC3_np (by positivity) (by decide : 2 ≠ 0)
          calc (q₃ : ℝ) ^ 476 = ((q₃ : ℝ) ^ 238) ^ 2 := by rw [← pow_mul]
            _ < (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 2 := hsq
            _ = K (1 / 240) ^ 480 * ((q₁ : ℝ) ^ 2) ^ 241 * (q₂ : ℝ) ^ 482 := by ring
            _ < K (1 / 240) ^ 480 * (K (1 / 240) ^ 4 * (P.p : ℝ)) ^ 241 * (q₂ : ℝ) ^ 482 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsmall (by positivity) (by decide))
                  (by positivity)) (by positivity)
            _ = (K (1 / 240) ^ 1444 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
        have hq2_bd : (q₂ : ℝ) ^ 451212 < K (1 / 240) ^ 1383352 * (P.p : ℝ) ^ 460310 := by
          have h := elim_pow_lc53 hq2_pos hq3_pos (by decide) (by decide) (by decide) hC2 hC3
          rw [show 1436 * 476 - 482 * 482 = 451212 by decide] at h
          exact lt_of_lt_of_eq h (by ring)
        have hq3_bd : (q₃ : ℝ) ^ 451212 < K (1 / 240) ^ 2769592 * (P.p : ℝ) ^ 694562 := by
          have h := elim_pow_lc53 hq3_pos hq2_pos (by decide) (by decide) (by decide) hC3 hC2
          rw [show 476 * 1436 - 482 * 482 = 451212 by decide] at h
          exact lt_of_lt_of_eq h (by ring)
        have hs_bd : (P.s : ℝ) ^ 451212 < K (1 / 240) ^ 4152944 * (P.p : ℝ) ^ 1154872 := by
          rw [show (P.s : ℝ) = (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow]
          exact lt_of_lt_of_eq (mul_lt_mul'' hq2_bd hq3_bd (by positivity) (by positivity)) (by ring)
        have hp_bd : (P.p : ℝ) ^ 42487580 < K (1 / 240) ^ 1217441264 := by
          have h := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_bd
          rwa [show 711 * 451212 - 1154872 * 241 = 42487580 by decide, ← pow_mul, ← pow_mul, ← pow_add,
            show 480 * 451212 + 4152944 * 241 = 1217441264 by decide] at h
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
      · exact alpha5_omega_s_two_placement3_A2_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf
          hs_eq hq2_lt hq3_lt he2_2 he3_1 hqu
    · exact alpha5_omega_s_two_placement3_B_lc53z hABC P hα5 hq1 hq2 hq3 hq1_ge3 hq2_odd h12 h23 hd_pf
        hs_eq hq3_lt he2_1 he3_1 hc3 hC3_np hU3

/-- **[Block 1 — Master Closure of `P.α = 5, ω(P.s) = 2, ω(P.index) = 3` under `EffectiveABC` ALONE]**
(0 `Poly`, 0 `JRB`, 0 `hTV`, anti-`IMP-12`):
Every odd perfect number with `P.α = 5`, `P.p ^ P.α < P.m`, `omega P.index = 3`, and `omega P.s = 2`
is effectively bounded `n < B(K)` under `EffectiveABCConjectureStmt K` alone. -/
theorem lock_c_alpha_five_omega_s_two_omega3_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.p ^ P.α < P.m → omega P.index = 3 → omega P.s = 2 → n < B := by
  set X₁ : ℕ := Nat.ceil (K (1 / 240) ^ 200)
  set X₂ : ℕ := Nat.ceil ((2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1) ^ 5)
  set X : ℕ := max X₁ X₂
  refine ⟨2 ^ (4 ^ (1 + 3 + Nat.log 9 X)), fun n hodd hperf P hα5 _hp_lt hω3 hωs2 ↦ ?_⟩
  have hfinish : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 →
      n < 2 ^ (4 ^ (1 + 3 + Nat.log 9 X)) := fun hbd ↦ by
    have hX : P.p ^ P.α < X := by
      rw [hα5]
      have hr : ((P.p ^ 5 : ℕ) : ℝ) < (X : ℝ) := by
        rw [Nat.cast_pow]
        rcases hbd with h1 | h2
        · exact lt_of_lt_of_le h1 (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left X₁ X₂)))
        · exact lt_of_lt_of_le (pow_lt_pow_left₀ h2 (by positivity) (by decide : 5 ≠ 0))
            (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right X₁ X₂)))
      exact_mod_cast hr
    exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 3 X (le_of_eq hω3) hX).2
  obtain ⟨q₁, q₂, q₃, hq1, hq2, hq3, _, hq2_odd, hq3_odd, hq1_3, h12, h23, hd_pf⟩ :=
    omega_three_sorted_primes_lc53z hodd P hω3
  rcases (by have := (sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
      (hd_pf.trans triple_perm_lc53z.2.1)).he1; omega : 2 ≤ P.m.factorization q₃ ∨ P.m.factorization q₃ = 1) with he3_2 | he3_1
  · exact hfinish (Or.inl (alpha5_omega_s_two_e3_ge2_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf hωs2 he3_2))
  · rcases alpha5_omega_s_two_structure_lc53z hABC P hα5 hωs2 with hbd |
      ⟨hp32, h3_ns, hqs_quad, y₀, z₁, z₂, hy₀_pos, hz₁_pos, hz₂_pos, hF0, hv_eq, h3_nz1, h3_nz2, hz1_dvd, hz2_dvd⟩
    · exact hfinish (Or.inl hbd)
    · have hsub_s : P.s.primeFactors ⊆ {q₁, q₂, q₃} :=
        hd_pf ▸ Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'
      have hcard_s : P.s.primeFactors.card = 2 := hωs2
      have hmem_s : ∀ q : ℕ, q.Prime → (q ∣ P.s ↔ q ∈ P.s.primeFactors) := fun q hq ↦
        ⟨fun hd ↦ Nat.mem_primeFactors.mpr ⟨hq, hd, P.hs_pos.ne'⟩, fun hm ↦ Nat.dvd_of_mem_primeFactors hm⟩
      have hprod_two : ∀ a b : ℕ, a ≠ b → P.s.primeFactors = {a, b} → P.s = a * b := fun a b hab hpf ↦ by
        rw [← Nat.prod_primeFactors_of_squarefree P.hs_squarefree, hpf, Finset.prod_pair hab]
      by_cases hq3_s : q₃ ∣ P.s
      · by_cases hq2_s : q₂ ∣ P.s
        · have hq1_ns : ¬ q₁ ∣ P.s := fun h1 ↦ by
            have hsub3 : ({q₁, q₂, q₃} : Finset ℕ) ⊆ P.s.primeFactors := fun r hr ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with hr1 | hr2 | hr3
              · rw [hr1]; exact (hmem_s q₁ hq1).mp h1
              · rw [hr2]; exact (hmem_s q₂ hq2).mp hq2_s
              · rw [hr3]; exact (hmem_s q₃ hq3).mp hq3_s
            have hc := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton] at hc
            omega
          have hpf_s : P.s.primeFactors = {q₂, q₃} := Finset.eq_of_subset_of_card_le
            (fun r hr ↦ by
              have hm := hsub_s hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact absurd (Nat.dvd_of_mem_primeFactors hr) hq1_ns
              · exact Or.inl rfl
              · exact Or.inr rfl)
            (by rw [Finset.card_pair h23.ne, hcard_s])
          have hs_eq : P.s = q₂ * q₃ := hprod_two q₂ q₃ h23.ne hpf_s
          have hU3 := alpha5_omega_s_two_pillar_u3_lc53z hABC P hα5 h12 h23 hd_pf hp32 h3_ns hq1
            (fun r hr hrd hrns ↦ by
              have hm : r ∈ ({q₁, q₂, q₃} : Finset ℕ) := hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hr, hrd, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · rfl
              · exact absurd hq2_s hrns
              · exact absurd hq3_s hrns)
            hqs_quad hy₀_pos hz₁_pos hz₂_pos hF0 hv_eq h3_nz1 h3_nz2 hz1_dvd hz2_dvd
          exact hfinish (alpha5_omega_s_two_placement3_lc53z hABC P hα5 hq1 hq2 hq3 hq1_3 hq2_odd hq3_odd
            h12 h23 hd_pf hs_eq (hqs_quad q₂ hq2 hq2_s).1 (hqs_quad q₃ hq3 hq3_s).1 he3_1 hU3)
        · have hpf_s : P.s.primeFactors = {q₁, q₃} := Finset.eq_of_subset_of_card_le
            (fun r hr ↦ by
              have hm := hsub_s hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
              rcases hm with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd (Nat.dvd_of_mem_primeFactors hr) hq2_s
              · exact Or.inr rfl)
            (by rw [Finset.card_pair (lt_trans h12 h23).ne, hcard_s])
          have hs_eq : P.s = q₁ * q₃ := hprod_two q₁ q₃ (lt_trans h12 h23).ne hpf_s
          have hq1_s : q₁ ∣ P.s := hs_eq ▸ dvd_mul_right q₁ q₃
          have hU3 := alpha5_omega_s_two_pillar_u3_lc53z hABC P hα5 h12 h23 hd_pf hp32 h3_ns hq2
            (fun r hr hrd hrns ↦ by
              have hm : r ∈ ({q₁, q₂, q₃} : Finset ℕ) := hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hr, hrd, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact absurd hq1_s hrns
              · rfl
              · exact absurd hq3_s hrns)
            hqs_quad hy₀_pos hz₁_pos hz₂_pos hF0 hv_eq h3_nz1 h3_nz2 hz1_dvd hz2_dvd
          exact hfinish (Or.inl (alpha5_omega_s_two_placement2_lc53z hABC P hα5 hq1 hq2 hq3 hq3_odd
            h12 h23 hd_pf hs_eq (hqs_quad q₃ hq3 hq3_s).1 he3_1 hU3))
      · have hpf_s : P.s.primeFactors = {q₁, q₂} := Finset.eq_of_subset_of_card_le
          (fun r hr ↦ by
            have hm := hsub_s hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd (Nat.dvd_of_mem_primeFactors hr) hq3_s)
          (by rw [Finset.card_pair h12.ne, hcard_s])
        have hs_eq : P.s = q₁ * q₂ := hprod_two q₁ q₂ h12.ne hpf_s
        have hq1_s : q₁ ∣ P.s := hs_eq ▸ dvd_mul_right q₁ q₂
        have hq2_s : q₂ ∣ P.s := hs_eq ▸ dvd_mul_left q₂ q₁
        have hU3 := alpha5_omega_s_two_pillar_u3_lc53z hABC P hα5 h12 h23 hd_pf hp32 h3_ns hq3
          (fun r hr hrd hrns ↦ by
            have hm : r ∈ ({q₁, q₂, q₃} : Finset ℕ) := hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hr, hrd, (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)).ne'⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact absurd hq1_s hrns
            · exact absurd hq2_s hrns
            · rfl)
          hqs_quad hy₀_pos hz₁_pos hz₂_pos hF0 hv_eq h3_nz1 h3_nz2 hz1_dvd hz2_dvd
        exact hfinish (Or.inl (alpha5_omega_s_two_placement1_lc53z hABC P hα5 hq3
          h12 h23 hs_eq (hqs_quad q₂ hq2 hq2_s).1 hU3))

/-! ### Block 2 — `P.α = 5, ω(P.s) = 3, e₃ = 1` (`EffectiveABC` ALONE) -/

private theorem sorted_primes_props_lc53z {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃}) :
    q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧ 3 ≤ q₁ ∧ omega P.index = 3 := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact dvd_mul_of_dvd_right this _
  have hprop : ∀ q ∈ ({q₁, q₂, q₃} : Finset ℕ), q.Prime ∧ Odd q ∧ 3 ≤ q := fun q hq ↦ by
    rw [← hd_pf] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqo := odd_of_dvd_odd_lc53z hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_dvd_n)
    exact ⟨hqp, hqo, by have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega⟩
  have h1 := hprop q₁ (by simp only [Finset.mem_insert, true_or])
  have h2 := hprop q₂ (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h3 := hprop q₃ (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hω3 : omega P.index = 3 := by
    unfold omega; rw [hd_pf,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
  exact ⟨h1.1, h2.1, h3.1, h1.2.1, h2.2.1, h3.2.1, h1.2.2, hω3⟩

private theorem omega_s_three_eq_prod_lc53z {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hωs3 : omega P.s = 3) :
    P.s = q₁ * q₂ * q₃ ∧ q₁ ∣ P.s ∧ q₂ ∣ P.s ∧ q₃ ∣ P.s := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hsub : P.s.primeFactors ⊆ {q₁, q₂, q₃} :=
    hd_pf ▸ Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ hd_pos.ne'
  have hcard : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega), Finset.card_singleton]
  have hpf : P.s.primeFactors = {q₁, q₂, q₃} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; unfold omega at hωs3; omega)
  have hprod : P.s = q₁ * q₂ * q₃ := by
    rw [← Nat.prod_primeFactors_of_squarefree P.hs_squarefree, hpf,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton, mul_assoc]
  exact ⟨hprod, hprod ▸ ⟨q₂ * q₃, by ring⟩, hprod ▸ ⟨q₁ * q₃, by ring⟩, hprod ▸ ⟨q₁ * q₂, by ring⟩⟩

private theorem alpha5_s3_all_e_one_false_lc53z {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hp_lt : P.p ^ P.α < P.m)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he1 : P.m.factorization q₁ = 1) (he2 : P.m.factorization q₂ = 1) (he3 : P.m.factorization q₃ = 1) :
    False := by
  have hu_eq1 : P.u = 1 := by
    by_contra hu_ne1
    obtain ⟨r, hr_pr, hr_u⟩ := Nat.exists_prime_and_dvd hu_ne1
    have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
    have hr_d : r ∈ ({q₁, q₂, q₃} : Finset ℕ) :=
      hd_pf ▸ Nat.mem_primeFactors.mpr ⟨hr_pr, dvd_trans (dvd_pow hr_u (by decide)) ⟨P.s, mul_comm _ _⟩, hd_pos.ne'⟩
    have hm_fac : ∀ q : ℕ, q.Prime → q ∣ P.s → q ∣ P.u → 2 ≤ P.m.factorization q := fun q hq hqs hqu ↦ by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
      have h1 := (hq.dvd_iff_one_le_factorization P.hs_pos.ne').mp hqs
      have h2 := (hq.dvd_iff_one_le_factorization P.hu_pos.ne').mp hqu
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl
    · have := hm_fac r hq1 hq1_s hr_u; omega
    · have := hm_fac r hq2 hq2_s hr_u; omega
    · have := hm_fac r hq3 hq3_s hr_u; omega
  have h8v := (small_euler_power_unconditional_structure n hodd hperf P hp_lt).1
  have := P.hv_pos
  omega

private theorem alpha5_s3_kill_factor_under_5p_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n qa qb qc : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hqa : qa.Prime) (hs_eq : P.s = qa * qb * qc)
    (hqb_K : (qb : ℝ) < K (1 / 240) * (P.p : ℝ)) (hqc_K : (qc : ℝ) < K (1 / 240) * (P.p : ℝ))
    {A B C : ℕ} (hA : 0 < A) (hAC : 241 * C < 229 * A)
    (h5B : 5 * (962 * A + 241 * B) < 200 * (229 * A - 241 * C))
    (hqa_bd : (qa : ℝ) ^ A < K (1 / 240) ^ B * (P.p : ℝ) ^ C) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hp229 : (P.p : ℝ) ^ 229 < K (1 / 240) ^ 962 * (qa : ℝ) ^ 241 := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 482) ?_ (by positivity)
    calc (P.p : ℝ) ^ 229 * (P.p : ℝ) ^ 482 = (P.p : ℝ) ^ 711 := by rw [← pow_add]
      _ < K (1 / 240) ^ 480 * ((qa : ℝ) * (qb : ℝ) * (qc : ℝ)) ^ 241 := by
          rwa [show (P.s : ℝ) = (qa : ℝ) * (qb : ℝ) * (qc : ℝ) by exact_mod_cast hs_eq] at hEu
      _ < K (1 / 240) ^ 480 * ((qa : ℝ) * (K (1 / 240) * (P.p : ℝ)) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' (mul_lt_mul_of_pos_left hqb_K (by exact_mod_cast hqa.pos))
            hqc_K (by positivity) (by positivity)) (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 962 * (qa : ℝ) ^ 241) * (P.p : ℝ) ^ 482 := by ring
  have helim := elim_pow_lc53 (a := 229) (b := 241) (c := A) (d := C)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hqa.pos) (by decide) hA
    (by rw [mul_comm]; exact hAC.le) hp229 hqa_bd
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm C 241, mul_comm B 241] at helim
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK helim h5B

private theorem alpha5_s3_e3_one_c3_pos_one_ge2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n qa qb qm : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hqa : qa.Prime) (hqb : qb.Prime) (hqm : qm.Prime)
    (hab : qa < qb) (ham : qa ≠ qm) (hbm : qb ≠ qm)
    (hd_pf : P.index.primeFactors = {qa, qb, qm})
    (hs_eq : P.s = qa * qb * qm)
    (hqa_s : qa ∣ P.s) (hqb_s : qb ∣ P.s)
    (hea : P.m.factorization qa = 1) (heb : P.m.factorization qb = 1) (hem : 2 ≤ P.m.factorization qm)
    (hqa_5p : qa < 5 * P.p) (hqb_5p : qb < 5 * P.p) (hqm_5p : qm < 5 * P.p) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hqa_K : (qa : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hqa_5p
  have hqb_K : (qb : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hqb_5p
  have hqm_K : (qm : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hqm_5p
  have hFa := sigma_supp_three_lc53z P hqa hqb hqm hab.ne ham hbm hd_pf
  have hFb := sigma_supp_three_lc53z P hqb hqa hqm hab.ne' hbm ham (hd_pf.trans triple_perm_lc53z.1)
  have hFm := sigma_supp_three_lc53z P hqm hqa hqb ham.symm hbm.symm hab.ne (hd_pf.trans triple_perm_lc53z.2.1)
  have hkill_not_div : ∀ r s : ℕ, r.Prime → s.Prime →
      (r : ℝ) < K (1 / 240) * (P.p : ℝ) →
      (∀ t ∈ (σ 1 (qm ^ (2 * P.m.factorization qm))).primeFactors, t ∣ P.p * r) →
      (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := fun r _s hr _ hr_K hR ↦ by
    have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hqm.one_le)
      (show 718 ≤ 480 * P.m.factorization qm - 242 by omega))
      (sigma_even_abc_240_lc53 hABC hqm (by omega) (Nat.mul_pos P.hp_prime.pos hr.pos) hR)
    have hqm_718 : (qm : ℝ) ^ 718 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
      calc (qm : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (r : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hr_K hp_pos)
              (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
    exact alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hqm (by rw [hs_eq]; ring) hqa_K hqb_K
      (by decide) (by decide) (by decide) hqm_718
  by_cases ha_Sm : qa ∣ σ 1 (qm ^ (2 * P.m.factorization qm))
  · by_cases hb_Sm : qb ∣ σ 1 (qm ^ (2 * P.m.factorization qm))
    · -- Both `qa` and `qb` are exhausted in `S_m`, so `¬ qb ∣ S_a` and `¬ qa ∣ S_b`.
      have hqb_nSa : ¬ qb ∣ σ 1 (qa ^ 2) := fun hd ↦ by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hqa hqb hqm hab.ne ham hbm (r := qb)
        rw [rhs_fac_of_ne_p_lc53z P hFa.hp_ne_b, hFb.hd_s_e1 hqb_s heb, hea, mul_one] at hsum
        have h1 := (hqb.dvd_iff_one_le_factorization (sigma_pos_lc53z hqa _).ne').mp hd
        have h2 := (hqb.dvd_iff_one_le_factorization (sigma_pos_lc53z hqm _).ne').mp hb_Sm; omega
      have hqa_nSb : ¬ qa ∣ σ 1 (qb ^ 2) := fun hd ↦ by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hqa hqb hqm hab.ne ham hbm (r := qa)
        rw [rhs_fac_of_ne_p_lc53z P hFa.hp_ne_a, hFa.hd_s_e1 hqa_s hea, heb, mul_one] at hsum
        have h1 := (hqa.dvd_iff_one_le_factorization (sigma_pos_lc53z hqb _).ne').mp hd
        have h2 := (hqa.dvd_iff_one_le_factorization (sigma_pos_lc53z hqm _).ne').mp ha_Sm; omega
      have hpin : ∀ x : ℕ, x.Prime → x < 5 * P.p →
          (∀ A B C : ℕ, 0 < A → 241 * C < 229 * A →
            5 * (962 * A + 241 * B) < 200 * (229 * A - 241 * C) →
            (x : ℝ) ^ A < K (1 / 240) ^ B * (P.p : ℝ) ^ C → (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200) →
          ∀ c b : ℕ, x ^ 2 + x + 1 = P.p ^ c * qm ^ b →
          (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ x ^ 2 + x + 1 = P.p * qm := fun x hx hx5 hkx c b hEq ↦ by
        rcases (by omega : c + b = 0 ∨ c + b = 1 ∨ c + b = 2 ∨ 3 ≤ c + b) with h0 | h1 | h2 | h3
        · exfalso; rw [show c = 0 by omega, show b = 0 by omega, pow_zero, pow_zero, mul_one] at hEq
          nlinarith [hx.two_le]
        · left
          have hx2 : (x : ℝ) ^ 2 < K (1 / 240) ^ 1 * (P.p : ℝ) ^ 1 := by
            have hnat : x ^ 2 < 5 * P.p := by
              rcases (by omega : (c = 1 ∧ b = 0) ∨ (c = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [pow_one, pow_zero, mul_one] at hEq; nlinarith [hx.pos]
              · rw [pow_zero, pow_one, one_mul] at hEq; nlinarith [hx.pos, hqm_5p]
            simpa only [pow_one, Nat.cast_pow] using real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hnat
          exact hkx 2 1 1 (by decide) (by decide) (by decide) hx2
        · rcases (by omega : (c = 2 ∧ b = 0) ∨ (c = 0 ∧ b = 2) ∨ (c = 1 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd ⟨P.p, by rw [hEq, pow_zero, mul_one, sq]⟩ (not_isSquare_phi3 hx.one_le)
          · exact absurd ⟨qm, by rw [hEq, pow_zero, one_mul, sq]⟩ (not_isSquare_phi3 hx.one_le)
          · rw [pow_one, pow_one] at hEq; exact Or.inr hEq
        · left
          have h50 : P.p ^ c * qm ^ b < 50 * P.p ^ 2 := by
            rw [← hEq]
            have h1 : x ^ 2 + x + 1 < 2 * x ^ 2 := by nlinarith [hx.two_le]
            have h2 : x ^ 2 < 25 * P.p ^ 2 := by
              have := Nat.pow_lt_pow_left hx5 (by decide : 2 ≠ 0); linarith
            omega
          rcases le_or_gt P.p qm with hpm | hmp
          · have hp3 : P.p ^ 3 < 50 * P.p ^ 2 := lt_of_le_of_lt (by
              calc P.p ^ 3 ≤ P.p ^ (c + b) := Nat.pow_le_pow_right P.hp_prime.pos h3
                _ = P.p ^ c * P.p ^ b := pow_add P.p c b
                _ ≤ P.p ^ c * qm ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpm b)) h50
            have hp50 : P.p < 50 := Nat.lt_of_mul_lt_mul_right (a := P.p ^ 2) (by linarith)
            exact real_lt_K_pow_of_le_5261_lc53z h19 P.hp_prime.one_le (by omega)
          · have hqm3 : qm ^ 3 < 50 * P.p ^ 2 := lt_of_le_of_lt (by
              calc qm ^ 3 ≤ qm ^ (c + b) := Nat.pow_le_pow_right hqm.pos h3
                _ = qm ^ c * qm ^ b := pow_add qm c b
                _ ≤ P.p ^ c * qm ^ b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmp.le c)) h50
            have hqm3_r : (qm : ℝ) ^ 3 < K (1 / 240) ^ 2 * (P.p : ℝ) ^ 2 := by
              have h50K : (50 : ℝ) < K (1 / 240) ^ 2 := lt_trans (by norm_num : (50 : ℝ) < (19 : ℝ) ^ 2)
                (pow_lt_pow_left₀ h19 (by norm_num) (by decide))
              calc (qm : ℝ) ^ 3 < (50 : ℝ) * (P.p : ℝ) ^ 2 := by exact_mod_cast hqm3
                _ < K (1 / 240) ^ 2 * (P.p : ℝ) ^ 2 := mul_lt_mul_of_pos_right h50K (pow_pos hp_pos 2)
            exact alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hqm (by rw [hs_eq]; ring) hqa_K hqb_K
              (by decide) (by decide) (by decide) hqm3_r
      have hSa_eq : qa ^ 2 + qa + 1 = P.p ^ (σ 1 (qa ^ 2)).factorization P.p * qm ^ (σ 1 (qa ^ 2)).factorization qm := by
        have h := hFa.hS_eq; rw [hea, mul_one] at h
        conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hqa, h]
        rw [Nat.factorization_eq_zero_of_not_dvd hqb_nSa, pow_zero, mul_one]
      have hSb_eq : qb ^ 2 + qb + 1 = P.p ^ (σ 1 (qb ^ 2)).factorization P.p * qm ^ (σ 1 (qb ^ 2)).factorization qm := by
        have h := hFb.hS_eq; rw [heb, mul_one] at h
        conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hqb, h]
        rw [Nat.factorization_eq_zero_of_not_dvd hqa_nSb, pow_zero, mul_one]
      rcases hpin qa hqa hqa_5p (fun A B C hA hAC h5B hbd ↦ alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hqa hs_eq hqb_K hqm_K hA hAC h5B hbd)
        _ _ hSa_eq with hbd | hEqa
      · exact hbd
      · rcases hpin qb hqb hqb_5p (fun A B C hA hAC h5B hbd ↦ alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hqb (by rw [hs_eq]; ring) hqa_K hqm_K hA hAC h5B hbd)
          _ _ hSb_eq with hbd | hEqb
        · exact hbd
        · exfalso; nlinarith [hab]
    · have hFm' := sigma_supp_three_lc53z P hqm hqb hqa hbm.symm ham.symm hab.ne' (hd_pf.trans triple_perm_lc53z.2.2.2)
      exact hkill_not_div qa qb hqa hqb hqa_K (hFm'.hR_nb hb_Sm)
  · exact hkill_not_div qb qa hqb hqa hqb_K (hFm.hR_nb ha_Sm)

private theorem alpha5_s3_e3_one_c3_pos_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hp_lt : P.p ^ P.α < P.m)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he3_1 : P.m.factorization q₃ = 1) (hc3 : P.p ∣ σ 1 (q₃ ^ 2)) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne (hd_pf.trans triple_perm_lc53z.2.1)
  have hq3_ge3 : 3 ≤ q₃ := by have := hq3.two_le; have := Nat.odd_iff.mp hq3_odd; omega
  have hq3_5p : q₃ < 5 * P.p := by
    rw [sigma_sq_eq_phi3_lc53z hq3] at hc3
    exact alpha5_vieta_q_lt_5p_lc53z P hα5 hq3 hq3_odd hq3_ge3 hq3_s hF1.hp_ne_c hc3
  have hq1_5p : q₁ < 5 * P.p := lt_trans (lt_trans h12 h23) hq3_5p
  have hq2_5p : q₂ < 5 * P.p := lt_trans h23 hq3_5p
  have hq1_K : (q₁ : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq1_5p
  have hq2_K : (q₂ : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq2_5p
  have hq3_K : (q₃ : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq3_5p
  rcases (by have := hF1.he1; omega : P.m.factorization q₁ = 1 ∨ 2 ≤ P.m.factorization q₁) with he1_1 | he1_2 <;>
    rcases (by have := hF2.he1; omega : P.m.factorization q₂ = 1 ∨ 2 ≤ P.m.factorization q₂) with he2_1 | he2_2
  · exact absurd (alpha5_s3_all_e_one_false_lc53z hodd hperf P hp_lt hq1 hq2 hq3 hd_pf hq1_s hq2_s hq3_s he1_1 he2_1 he3_1) False.elim
  · exact alpha5_s3_e3_one_c3_pos_one_ge2_lc53z hABC P hα5 hq1 hq3 hq2 (lt_trans h12 h23) h12.ne h23.ne'
      (hd_pf.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      (by rw [hs_eq]; ring) hq1_s hq3_s he1_1 he3_1 he2_2 hq1_5p hq3_5p hq2_5p
  · exact alpha5_s3_e3_one_c3_pos_one_ge2_lc53z hABC P hα5 hq2 hq3 hq1 h23 h12.ne' (lt_trans h12 h23).ne'
      (hd_pf.trans triple_perm_lc53z.2.2.1) (by rw [hs_eq]; ring) hq2_s hq3_s he2_1 he3_1 he1_2 hq2_5p hq3_5p hq1_5p
  · -- Both `2 ≤ e₁` and `2 ≤ e₂`: `v_{q₃}(d) = 1` ⇒ `¬ q₃ ∣ S₁ ∨ ¬ q₃ ∣ S₂`.
    have hnot_both : ¬ q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∨ ¬ q₃ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := by
      by_contra h; push Not at h
      have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
      rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1] at hsum
      have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp h.1
      have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp h.2; omega
    rcases hnot_both with hnq3_1 | hnq3_2
    · have hF1' := sigma_supp_three_lc53z P hq1 hq3 hq2 (lt_trans h12 h23).ne h12.ne h23.ne'
        (hd_pf.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
      have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le)
        (show 718 ≤ 480 * P.m.factorization q₁ - 242 by omega))
        (sigma_even_abc_240_lc53 hABC hq1 (by omega) (Nat.mul_pos P.hp_prime.pos hq2.pos) (hF1'.hR_nb hnq3_1))
      have hq1_718 : (q₁ : ℝ) ^ 718 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
        calc (q₁ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
          _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq2_K hp_pos)
                (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
      exact alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hq1 hs_eq hq2_K hq3_K
        (by decide) (by decide) (by decide) hq1_718
    · have hF2' := sigma_supp_three_lc53z P hq2 hq3 hq1 h23.ne h12.ne' (lt_trans h12 h23).ne'
        (hd_pf.trans triple_perm_lc53z.2.2.1)
      have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le)
        (show 718 ≤ 480 * P.m.factorization q₂ - 242 by omega))
        (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos P.hp_prime.pos hq1.pos) (hF2'.hR_nb hnq3_2))
      have hq2_718 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by
        calc (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
          _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq1_K hp_pos)
                (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 481 * (P.p : ℝ) ^ 482 := by ring
      exact alpha5_s3_kill_factor_under_5p_lc53z hABC P hα5 hq2 (by rw [hs_eq]; ring) hq1_K hq3_K
        (by decide) (by decide) (by decide) hq2_718

private theorem alpha5_s3_c3_zero_q2_small_kill_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (h12 : q₁ < q₂) (hs_eq : P.s = q₁ * q₂ * q₃)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241)
    (hq2_lt : (q₂ : ℝ) < K (1 / 240) ^ 4) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hq1_lt : (q₁ : ℝ) < K (1 / 240) ^ 4 := lt_trans (by exact_mod_cast h12) hq2_lt
  have hq3_10 : (q₃ : ℝ) < K (1 / 240) ^ 10 := lt_of_pow_lt_pow_left₀ 238 (by positivity) <| by
    calc (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := hC3_np
      _ < K (1 / 240) ^ 240 * (K (1 / 240) ^ 4 * K (1 / 240) ^ 4) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' hq1_lt hq2_lt (by positivity) (by positivity))
            (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 2168 := by ring
      _ < (K (1 / 240) ^ 10) ^ 238 := by rw [← pow_mul]; exact pow_lt_pow_right₀ hK (by decide)
  have hs_18 : (P.s : ℝ) < K (1 / 240) ^ 18 := by
    rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq]
    exact lt_of_lt_of_eq (mul_lt_mul'' (mul_lt_mul'' hq1_lt hq2_lt (by positivity) (by positivity))
      hq3_10 (by positivity) (by positivity)) (by ring)
  have hp711 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 4818 := lt_of_lt_of_eq (lt_trans (abc240_s_bound_alpha5_lc53z hABC P hα5)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_18 (by positivity) (by decide)) (by positivity))) (by ring)
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp711 (by decide)

private theorem alpha5_s3_c3_zero_pow119_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {q₁ q₂ q₃ b31 b32 : ℕ} (hq3 : q₃.Prime)
    (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) :
    ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := by
  have h2K := (const_pow_lt_K240_lc53z hABC).1
  have hlt2 : (q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32 < 2 * (q₃ : ℝ) ^ 2 := by
    have hnat : q₁ ^ b31 * q₂ ^ b32 < 2 * q₃ ^ 2 := by rw [← hS3_eq]; nlinarith [hq3.two_le]
    exact_mod_cast hnat
  calc ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 < (2 * (q₃ : ℝ) ^ 2) ^ 119 :=
        pow_lt_pow_left₀ hlt2 (by positivity) (by decide)
    _ = (2 : ℝ) ^ 119 * (q₃ : ℝ) ^ 238 := by rw [mul_pow, ← pow_mul]
    _ < K (1 / 240) ^ 30 * (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) :=
        mul_lt_mul'' h2K hC3_np (by positivity) (by positivity)
    _ = K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := by rw [mul_pow]; ring

private theorem alpha5_s3_B2b_q1_354_kill_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq2 : q₂.Prime) (hs_eq : P.s = q₁ * q₂ * q₃)
    (hC2 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241)
    (hq1_354 : (q₁ : ℝ) ^ 354 < K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hq3_354 : (q₃ : ℝ) ^ 354 < K (1 / 240) ^ 1178 * (q₂ : ℝ) ^ 482 := by
    refine lt_of_pow_lt_pow_left₀ 238 (by positivity) ?_
    calc ((q₃ : ℝ) ^ 354) ^ 238 = ((q₃ : ℝ) ^ 238) ^ 354 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 354 := pow_lt_pow_left₀ hC3_np (by positivity) (by decide)
      _ = K (1 / 240) ^ 84960 * ((q₁ : ℝ) ^ 354) ^ 241 * (q₂ : ℝ) ^ 85314 := by ring
      _ < K (1 / 240) ^ 84960 * (K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122) ^ 241 * (q₂ : ℝ) ^ 85314 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_354 (by positivity) (by decide)) (by positivity)) (by positivity)
      _ = K (1 / 240) ^ 280170 * ((q₂ : ℝ) ^ 482) ^ 238 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ < (K (1 / 240) ^ 1178) ^ 238 * ((q₂ : ℝ) ^ 482) ^ 238 :=
          mul_lt_mul_of_pos_right (by rw [← pow_mul]; exact pow_lt_pow_right₀ hK (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 1178 * (q₂ : ℝ) ^ 482) ^ 238 := by rw [mul_pow]
  have hq2_bd : (q₂ : ℝ) ^ 108608 < K (1 / 240) ^ 564068 * (P.p : ℝ) ^ 85314 := by
    refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 145564) ?_ (by positivity)
    calc (q₂ : ℝ) ^ 108608 * (q₂ : ℝ) ^ 145564 = ((q₂ : ℝ) ^ 718) ^ 354 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) ^ 354 := pow_lt_pow_left₀ hC2 (by positivity) (by decide)
      _ = K (1 / 240) ^ 84960 * (P.p : ℝ) ^ 85314 * ((q₁ : ℝ) ^ 354) ^ 241 * ((q₃ : ℝ) ^ 354) ^ 241 := by ring
      _ < K (1 / 240) ^ 84960 * (P.p : ℝ) ^ 85314 * (K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122) ^ 241 *
          (K (1 / 240) ^ 1178 * (q₂ : ℝ) ^ 482) ^ 241 :=
          mul_lt_mul'' (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_354 (by positivity) (by decide)) (by positivity))
            (pow_lt_pow_left₀ hq3_354 (by positivity) (by decide)) (by positivity) (by positivity)
      _ = (K (1 / 240) ^ 564068 * (P.p : ℝ) ^ 85314) * (q₂ : ℝ) ^ 145564 := by ring
  have hs_354 : (P.s : ℝ) ^ 354 < K (1 / 240) ^ 1988 * (q₂ : ℝ) ^ 958 := by
    rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
    calc (q₁ : ℝ) ^ 354 * (q₂ : ℝ) ^ 354 * (q₃ : ℝ) ^ 354
        < (K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122) * (q₂ : ℝ) ^ 354 * (K (1 / 240) ^ 1178 * (q₂ : ℝ) ^ 482) :=
          mul_lt_mul'' (mul_lt_mul_of_pos_right hq1_354 (by positivity)) hq3_354 (by positivity) (by positivity)
      _ = K (1 / 240) ^ 1988 * (q₂ : ℝ) ^ 958 := by ring
  have hp_q2 : (P.p : ℝ) ^ 251694 < K (1 / 240) ^ 649028 * (q₂ : ℝ) ^ 230878 := by
    have h := pow_lt_pow_left₀ (abc240_s_bound_alpha5_lc53z hABC P hα5) (by positivity) (by decide : 354 ≠ 0)
    calc (P.p : ℝ) ^ 251694 = ((P.p : ℝ) ^ 711) ^ 354 := by rw [← pow_mul]
      _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 354 := h
      _ = K (1 / 240) ^ 169920 * ((P.s : ℝ) ^ 354) ^ 241 := by ring
      _ < K (1 / 240) ^ 169920 * (K (1 / 240) ^ 1988 * (q₂ : ℝ) ^ 958) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_354 (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 649028 * (q₂ : ℝ) ^ 230878 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
  rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp_bd (by decide)

private theorem alpha5_s3_B2b_b12_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq1_ge3 : 3 ≤ q₁)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq2_s : q₂ ∣ P.s)
    (he1_2 : 2 ≤ P.m.factorization q₁) (he2_2 : 2 ≤ P.m.factorization q₂) (he3_1 : P.m.factorization q₃ = 1)
    (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ * q₂ ^ 2)
    (hC1_nq3 : (q₁ : ℝ) ^ (480 * P.m.factorization q₁ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241)
    (hC2_gen : (q₂ : ℝ) ^ (480 * P.m.factorization q₂ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241)
    (hq3_nS1 : ¬ q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hq3_sq : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) * (q₂ : ℝ) ^ 2 := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ * q₂ ^ 2)
  rcases (by omega : 3 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 2) with he2_3 | he2_eq2
  · left
    have hC2' : (q₂ : ℝ) ^ 1198 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) hC2_gen
    have hq2_1191 : (q₂ : ℝ) ^ 1191 < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 := by
      refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 1205) ?_ (by positivity)
      have hsq := pow_lt_pow_left₀ hC2' (by positivity) (by decide : 2 ≠ 0)
      have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
      calc (q₂ : ℝ) ^ 1191 * (q₂ : ℝ) ^ 1205 = ((q₂ : ℝ) ^ 1198) ^ 2 := by rw [← pow_add, ← pow_mul]
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := hsq
        _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
        _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_sq (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 723 * (q₂ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
        _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₂ : ℝ) ^ 723 * (q₂ : ℝ) ^ 482 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity)) (by positivity)
        _ = (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₂ : ℝ) ^ 1205 := by ring
    have hs2 : (P.s : ℝ) ^ 2 < (q₂ : ℝ) ^ 7 := by
      rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
      have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
      calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
          < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 2) := mul_lt_mul_of_pos_left hq3_sq (by positivity)
        _ = (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := by ring
        _ < (q₂ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity)
        _ = (q₂ : ℝ) ^ 7 := by rw [← pow_add]
    have hp_q2 : (P.p : ℝ) ^ 1422 < K (1 / 240) ^ 960 * (q₂ : ℝ) ^ 1687 := by
      have hsq := pow_lt_pow_left₀ hEu (by positivity) (by decide : 2 ≠ 0)
      calc (P.p : ℝ) ^ 1422 = ((P.p : ℝ) ^ 711) ^ 2 := by rw [← pow_mul]
        _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 2 := hsq
        _ = K (1 / 240) ^ 960 * ((P.s : ℝ) ^ 2) ^ 241 := by ring
        _ < K (1 / 240) ^ 960 * ((q₂ : ℝ) ^ 7) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs2 (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 960 * (q₂ : ℝ) ^ 1687 := by rw [← pow_mul]
    have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_1191
    rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
  · have hq2_954 : (q₂ : ℝ) ^ 954 < (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 723 := by
      have hC2' : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 := by
        simpa only [he2_eq2, show 480 * 2 - 242 = 718 by decide] using hC2_gen
      refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 482) ?_ (by positivity)
      have hsq := pow_lt_pow_left₀ hC2' (by positivity) (by decide : 2 ≠ 0)
      calc (q₂ : ℝ) ^ 954 * (q₂ : ℝ) ^ 482 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_add, ← pow_mul]
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := hsq
        _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
        _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_sq (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 723 * (q₂ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
    rcases (by omega : 3 ≤ P.m.factorization q₁ ∨ P.m.factorization q₁ = 2) with he1_3 | he1_eq2
    · left
      have hC1' : (q₁ : ℝ) ^ 1198 < (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by
        have h := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le)
          (show 1198 ≤ 480 * P.m.factorization q₁ - 242 by omega)) hC1_nq3
        exact lt_of_lt_of_eq h (by ring)
      have hq2_bd : (q₂ : ℝ) ^ 968649 < K (1 / 240) ^ 748560 * (P.p : ℝ) ^ 751679 := by
        have h := elim_pow_lc53 hq2_pos hq1_pos (by decide) (by decide) (by decide) hq2_954 hC1'
        rw [show 954 * 1198 - 241 * 723 = 968649 by decide] at h; exact lt_of_lt_of_eq h (by ring)
      have hs_2396 : (P.s : ℝ) ^ 2396 < K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 5515 := by
        have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := by
          rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
          calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
              < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 2) := mul_lt_mul_of_pos_left hq3_sq (by positivity)
            _ = (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := by ring
        calc (P.s : ℝ) ^ 2396 = ((P.s : ℝ) ^ 2) ^ 1198 := by rw [← pow_mul]
          _ < ((q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4) ^ 1198 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
          _ = ((q₁ : ℝ) ^ 1198) ^ 3 * (q₂ : ℝ) ^ 4792 := by ring
          _ < ((K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 3 * (q₂ : ℝ) ^ 4792 :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hC1' (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 5515 := by ring
      have hp_q2 : (P.p : ℝ) ^ 1529313 < K (1 / 240) ^ 1323600 * (q₂ : ℝ) ^ 1329115 := by
        refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 174243) ?_ (by positivity)
        have h := pow_lt_pow_left₀ hEu (by positivity) (by decide : 2396 ≠ 0)
        calc (P.p : ℝ) ^ 1529313 * (P.p : ℝ) ^ 174243 = ((P.p : ℝ) ^ 711) ^ 2396 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 2396 := h
          _ = K (1 / 240) ^ 1150080 * ((P.s : ℝ) ^ 2396) ^ 241 := by ring
          _ < K (1 / 240) ^ 1150080 * (K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 5515) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_2396 (by positivity) (by decide)) (by positivity)
          _ = (K (1 / 240) ^ 1323600 * (q₂ : ℝ) ^ 1329115) * (P.p : ℝ) ^ 174243 := by ring
      have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
      rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · -- `e₁ = 2 ∧ e₂ = 2`: `b₁₂ ≤ 1` (since `v_{q₂}(d) ≤ 3` and `b₃₂ = 2`).
      have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
      have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
      set c₁ := (σ 1 (q₁ ^ 4)).factorization P.p
      set b₁₂ := (σ 1 (q₁ ^ 4)).factorization q₂
      have hS1_eq : σ 1 (q₁ ^ 4) = P.p ^ c₁ * q₂ ^ b₁₂ := by
        have h := hF1.hS_eq; rw [he1_eq2] at h hq3_nS1
        conv_lhs => rw [h]
        rw [Nat.factorization_eq_zero_of_not_dvd hq3_nS1, pow_zero, mul_one]
      have hb12_le1 : b₁₂ ≤ 1 := by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, he1_eq2, show 2 * 2 = 4 by decide, he3_1, mul_one] at hsum
        have hd3 : P.index.factorization q₂ ≤ 3 := by have := hF2.hd_s_le hq2_s; omega
        have hb32 : (σ 1 (q₃ ^ 2)).factorization q₂ = 2 := by
          rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, Nat.factorization_mul hq1.pos.ne' (pow_ne_zero 2 hq2.ne_zero),
            add_apply, hq1.factorization, Finsupp.single_eq_of_ne h12.ne', hq2.factorization_pow,
            Finsupp.single_eq_same, zero_add]
        omega
      rcases (by omega : c₁ ≤ 1 ∨ (2 ≤ c₁ ∧ b₁₂ = 0) ∨ (2 ≤ c₁ ∧ b₁₂ = 1)) with hc1_le1 | ⟨hc1_2, hb12_0⟩ | ⟨hc1_2, hb12_1⟩
      · left
        have hq1_4 : (q₁ : ℝ) ^ 4 < (P.p : ℝ) * (q₂ : ℝ) := by
          have hnat : q₁ ^ 4 < P.p * q₂ := by
            calc q₁ ^ 4 < σ 1 (q₁ ^ 4) := pow_lt_sigma_lc53z hq1 (by decide)
              _ = P.p ^ c₁ * q₂ ^ b₁₂ := hS1_eq
              _ ≤ P.p ^ 1 * q₂ ^ 1 := Nat.mul_le_mul (Nat.pow_le_pow_right P.hp_prime.pos hc1_le1)
                  (Nat.pow_le_pow_right hq2.pos hb12_le1)
              _ = P.p * q₂ := by ring
          exact_mod_cast hnat
        have hq2_3093 : (q₂ : ℝ) ^ 3093 < K (1 / 240) ^ 1920 * (P.p : ℝ) ^ 2651 := by
          refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 723) ?_ (by positivity)
          calc (q₂ : ℝ) ^ 3093 * (q₂ : ℝ) ^ 723 = ((q₂ : ℝ) ^ 954) ^ 4 := by rw [← pow_add, ← pow_mul]
            _ < ((K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 723) ^ 4 := pow_lt_pow_left₀ hq2_954 (by positivity) (by decide)
            _ = K (1 / 240) ^ 1920 * (P.p : ℝ) ^ 1928 * ((q₁ : ℝ) ^ 4) ^ 723 := by ring
            _ < K (1 / 240) ^ 1920 * (P.p : ℝ) ^ 1928 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 723 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_4 (by positivity) (by decide)) (by positivity)
            _ = (K (1 / 240) ^ 1920 * (P.p : ℝ) ^ 2651) * (q₂ : ℝ) ^ 723 := by rw [mul_pow]; ring
        have hs8 : (P.s : ℝ) ^ 8 < (P.p : ℝ) ^ 3 * (q₂ : ℝ) ^ 19 := by
          have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := by
            rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
            calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
                < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 2) := mul_lt_mul_of_pos_left hq3_sq (by positivity)
              _ = (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4 := by ring
          calc (P.s : ℝ) ^ 8 = ((P.s : ℝ) ^ 2) ^ 4 := by rw [← pow_mul]
            _ < ((q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 4) ^ 4 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
            _ = ((q₁ : ℝ) ^ 4) ^ 3 * (q₂ : ℝ) ^ 16 := by ring
            _ < ((P.p : ℝ) * (q₂ : ℝ)) ^ 3 * (q₂ : ℝ) ^ 16 :=
                mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq1_4 (by positivity) (by decide)) (by positivity)
            _ = (P.p : ℝ) ^ 3 * (q₂ : ℝ) ^ 19 := by rw [mul_pow]; ring
        have hp_q2 : (P.p : ℝ) ^ 4965 < K (1 / 240) ^ 3840 * (q₂ : ℝ) ^ 4579 := by
          refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 723) ?_ (by positivity)
          calc (P.p : ℝ) ^ 4965 * (P.p : ℝ) ^ 723 = ((P.p : ℝ) ^ 711) ^ 8 := by rw [← pow_add, ← pow_mul]
            _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 8 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
            _ = K (1 / 240) ^ 3840 * ((P.s : ℝ) ^ 8) ^ 241 := by ring
            _ < K (1 / 240) ^ 3840 * ((P.p : ℝ) ^ 3 * (q₂ : ℝ) ^ 19) ^ 241 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs8 (by positivity) (by decide)) (by positivity)
            _ = (K (1 / 240) ^ 3840 * (q₂ : ℝ) ^ 4579) * (P.p : ℝ) ^ 723 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
        have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_3093
        rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
      · right; rw [hb12_0, pow_zero, mul_one] at hS1_eq
        exact (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hq1 hq1_ge3 P.hp_prime (e := 2) (by decide) hc1_2
          (by simpa only [show 2 * 2 = 4 by decide] using hS1_eq)).2
      · left
        have hC1' : (q₁ : ℝ) ^ 718 < (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by
          have h := hC1_nq3; rw [he1_eq2, show 480 * 2 - 242 = 718 by decide] at h; exact lt_of_lt_of_eq h (by ring)
        have hq2_510 : (q₂ : ℝ) ^ 510729 < K (1 / 240) ^ 518160 * (P.p : ℝ) ^ 520319 := by
          have h := elim_pow_lc53 hq2_pos hq1_pos (by decide) (by decide) (by decide) hq2_954 hC1'
          rw [show 954 * 718 - 241 * 723 = 510729 by decide] at h; exact lt_of_lt_of_eq h (by ring)
        have hp2q2 : (P.p : ℝ) ^ 2 * (q₂ : ℝ) < 2 * (q₁ : ℝ) ^ 4 := by
          have hnat : P.p ^ 2 * q₂ < 2 * q₁ ^ 4 := by
            calc P.p ^ 2 * q₂ ≤ P.p ^ c₁ * q₂ ^ 1 := Nat.mul_le_mul (Nat.pow_le_pow_right P.hp_prime.pos hc1_2) (by rw [pow_one])
              _ = σ 1 (q₁ ^ 4) := by rw [hS1_eq, hb12_1]
              _ < 2 * q₁ ^ 4 := sigma_lt_two_mul_lc53z hq1 4
          exact_mod_cast hnat
        have h2K := (const_pow_lt_K240_lc53z hABC).2.1
        have hp472 : (P.p : ℝ) ^ 472 < K (1 / 240) ^ 1140 * (q₂ : ℝ) ^ 246 := by
          refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 964 * (q₂ : ℝ) ^ 718) ?_ (by positivity)
          calc (P.p : ℝ) ^ 472 * ((P.p : ℝ) ^ 964 * (q₂ : ℝ) ^ 718)
              = ((P.p : ℝ) ^ 2 * (q₂ : ℝ)) ^ 718 := by ring
            _ < (2 * (q₁ : ℝ) ^ 4) ^ 718 := pow_lt_pow_left₀ hp2q2 (by positivity) (by decide)
            _ = (2 : ℝ) ^ 718 * ((q₁ : ℝ) ^ 718) ^ 4 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 718]
            _ < K (1 / 240) ^ 180 * ((K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 4 :=
                mul_lt_mul'' h2K (pow_lt_pow_left₀ hC1' (by positivity) (by decide)) (by positivity) (by positivity)
            _ = (K (1 / 240) ^ 1140 * (q₂ : ℝ) ^ 246) * ((P.p : ℝ) ^ 964 * (q₂ : ℝ) ^ 718) := by ring
        have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp472 hq2_510
        rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)

private theorem alpha5_s3_B2b_b341_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hs_eq : P.s = q₁ * q₂ * q₃)
    (he1_3 : 3 ≤ P.m.factorization q₁)
    (hq3_sq : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ 4 * (q₂ : ℝ))
    (hC1_nq3 : (q₁ : ℝ) ^ (480 * P.m.factorization q₁ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241)
    (hC2 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hC1' : (q₁ : ℝ) ^ 1198 < (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 :=
    lt_of_lt_of_eq (lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega)) hC1_nq3) (by ring)
  have hq2_1195 : (q₂ : ℝ) ^ 1195 < (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 1446 := by
    refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 241) ?_ (by positivity)
    calc (q₂ : ℝ) ^ 1195 * (q₂ : ℝ) ^ 241 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := pow_lt_pow_left₀ hC2 (by positivity) (by decide)
      _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
      _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₁ : ℝ) ^ 4 * (q₂ : ℝ)) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_sq (by positivity) (by decide)) (by positivity)
      _ = ((K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 1446) * (q₂ : ℝ) ^ 241 := by rw [mul_pow, ← pow_mul]; ring
  have hq2_bd : (q₂ : ℝ) ^ 1083124 < K (1 / 240) ^ 922080 * (P.p : ℝ) ^ 925922 := by
    have h := elim_pow_lc53 hq2_pos hq1_pos (by decide) (by decide) (by decide) hq2_1195 hC1'
    rw [show 1195 * 1198 - 241 * 1446 = 1083124 by decide] at h; exact lt_of_lt_of_eq h (by ring)
  have hs_1198 : (P.s : ℝ) ^ 1198 < K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 2520 := by
    have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 6 * (q₂ : ℝ) ^ 3 := by
      rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
      calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
          < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) ^ 4 * (q₂ : ℝ)) := mul_lt_mul_of_pos_left hq3_sq (by positivity)
        _ = (q₁ : ℝ) ^ 6 * (q₂ : ℝ) ^ 3 := by ring
    calc (P.s : ℝ) ^ 1198 = ((P.s : ℝ) ^ 2) ^ 599 := by rw [← pow_mul]
      _ < ((q₁ : ℝ) ^ 6 * (q₂ : ℝ) ^ 3) ^ 599 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
      _ = ((q₁ : ℝ) ^ 1198) ^ 3 * (q₂ : ℝ) ^ 1797 := by ring
      _ < ((K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 3 * (q₂ : ℝ) ^ 1797 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hC1' (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 2520 := by ring
  have hp_q2 : (P.p : ℝ) ^ 677535 < K (1 / 240) ^ 748560 * (q₂ : ℝ) ^ 607320 := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 174243) ?_ (by positivity)
    calc (P.p : ℝ) ^ 677535 * (P.p : ℝ) ^ 174243 = ((P.p : ℝ) ^ 711) ^ 1198 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 1198 := pow_lt_pow_left₀ (abc240_s_bound_alpha5_lc53z hABC P hα5) (by positivity) (by decide)
      _ = K (1 / 240) ^ 575040 * ((P.s : ℝ) ^ 1198) ^ 241 := by ring
      _ < K (1 / 240) ^ 575040 * (K (1 / 240) ^ 720 * (P.p : ℝ) ^ 723 * (q₂ : ℝ) ^ 2520) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_1198 (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 748560 * (q₂ : ℝ) ^ 607320) * (P.p : ℝ) ^ 174243 := by ring
  have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
  rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
  exact p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp_bd (by decide)

private theorem alpha5_s3_e3_one_c3_zero_B2_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq1_ge3 : 3 ≤ q₁)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he1_2 : 2 ≤ P.m.factorization q₁) (he2_2 : 2 ≤ P.m.factorization q₂) (he3_1 : P.m.factorization q₃ = 1)
    (b31 b32 : ℕ) (hb31 : 1 ≤ b31) (hb32 : 1 ≤ b32) (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne (hd_pf.trans triple_perm_lc53z.2.1)
  by_cases hq3_S2 : q₃ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))
  · -- `q₃ ∣ S₂` exhausts `v_{q₃}(d) = 1`, so `¬ q₃ ∣ S₁`.
    have hq3_nS1 : ¬ q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
      have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
      rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1] at hsum
      have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
      have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hq3_S2; omega
    have hF1' := sigma_supp_three_lc53z P hq1 hq3 hq2 (lt_trans h12 h23).ne h12.ne h23.ne'
      (hd_pf.trans (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    have hC1_nq3 : (q₁ : ℝ) ^ (480 * P.m.factorization q₁ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241 := by
      simpa only [Nat.cast_mul] using sigma_even_abc_240_lc53 hABC hq1 (by omega)
        (Nat.mul_pos P.hp_prime.pos hq2.pos) (hF1'.hR_nb hq3_nS1)
    have hC1_718 : (q₁ : ℝ) ^ 718 < (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 :=
      lt_of_lt_of_eq (lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega)) hC1_nq3) (by ring)
    have hC2_gen : (q₂ : ℝ) ^ (480 * P.m.factorization q₂ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 := by
      simpa only [Nat.cast_mul] using sigma_even_abc_240_lc53 hABC hq2 (by omega)
        (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq3.pos) hF2.hR_all
    have hC2_718 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) hC2_gen
    have h119 := alpha5_s3_c3_zero_pow119_lc53z hABC hq3 hS3_eq hC3_np
    rcases (by omega :
      (b31 = 1 ∧ b32 = 1) ∨ (b31 = 2 ∧ b32 = 2) ∨
      ((2 ≤ b31 ∧ 3 ≤ b32) ∨ 4 ≤ b32) ∨
      ((5 ≤ b31 ∧ b32 = 1) ∨ (3 ≤ b31 ∧ b32 = 2)) ∨
      (b31 = 1 ∧ b32 = 3) ∨ (b31 = 2 ∧ b32 = 1) ∨
      (b31 = 4 ∧ b32 = 1) ∨ (b31 = 3 ∧ b32 = 1) ∨ (b31 = 1 ∧ b32 = 2))
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hbig | hq1small | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; rw [pow_one, pow_one] at hS3_eq
      have : q₁ * q₂ < q₃ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' (lt_trans h12 h23) h23
      omega
    · exact absurd ⟨q₁ * q₂, by rw [hS3_eq]; ring⟩ (not_isSquare_phi3 hq3.one_le)
    · left
      have hq2_113 : (q₂ : ℝ) ^ 113 < K (1 / 240) ^ 270 := by
        have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
        rcases hbig with ⟨h31, h32⟩ | h32
        · refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) ?_ (by positivity)
          have hpow : (q₁ : ℝ) ^ 238 * (q₂ : ℝ) ^ 357 ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega))
              (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) (by positivity) (by positivity)
          calc (q₂ : ℝ) ^ 113 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241)
              = (q₁ : ℝ) ^ 238 * (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 354 := by ring
            _ < (q₁ : ℝ) ^ 238 * (q₂ : ℝ) ^ 3 * (q₂ : ℝ) ^ 354 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity)) (by positivity)
            _ = (q₁ : ℝ) ^ 238 * (q₂ : ℝ) ^ 357 := by ring
            _ ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 := hpow
            _ < K (1 / 240) ^ 270 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) := by linarith
        · refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) ?_ (by positivity)
          have hpow : (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 476 ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega))
              (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) (by positivity) (by positivity)
          calc (q₂ : ℝ) ^ 113 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241)
              = (q₁ : ℝ) ^ 119 * (q₁ : ℝ) ^ 122 * (q₂ : ℝ) ^ 354 := by ring
            _ < (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 122 * (q₂ : ℝ) ^ 354 :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity)) (by positivity)
            _ = (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 476 := by ring
            _ ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ b32) ^ 119 := hpow
            _ < K (1 / 240) ^ 270 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) := by linarith
      have hq2_4 : (q₂ : ℝ) < K (1 / 240) ^ 4 := lt_of_pow_lt_pow_left₀ 113 (by positivity) <|
        lt_trans hq2_113 (by rw [← pow_mul]; exact pow_lt_pow_right₀ hK (by decide))
      exact alpha5_s3_c3_zero_q2_small_kill_lc53z hABC P hα5 h12 hs_eq hC3_np hq2_4
    · left
      have hq1_354 : (q₁ : ℝ) ^ 354 < K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122 := by
        rcases hq1small with ⟨h31, rfl⟩ | ⟨h31, rfl⟩
        · have h1 : (q₁ : ℝ) ^ 354 < K (1 / 240) ^ 270 * (q₂ : ℝ) ^ 122 := by
            refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 119) ?_ (by positivity)
            have hpow : (q₁ : ℝ) ^ 595 * (q₂ : ℝ) ^ 119 ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ 1) ^ 119 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega)) (by positivity)
            calc (q₁ : ℝ) ^ 354 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 119) = (q₁ : ℝ) ^ 595 * (q₂ : ℝ) ^ 119 := by ring
              _ ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ 1) ^ 119 := hpow
              _ < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := h119
              _ = (K (1 / 240) ^ 270 * (q₂ : ℝ) ^ 122) * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 119) := by ring
          exact lt_trans h1 (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hK (by decide)) (by positivity))
        · have h116 : (q₁ : ℝ) ^ 116 < K (1 / 240) ^ 270 * (q₂ : ℝ) ^ 3 := by
            refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 238) ?_ (by positivity)
            have hpow : (q₁ : ℝ) ^ 357 * (q₂ : ℝ) ^ 238 ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ 2) ^ 119 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hq1.one_le) (by omega)) (by positivity)
            calc (q₁ : ℝ) ^ 116 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 238) = (q₁ : ℝ) ^ 357 * (q₂ : ℝ) ^ 238 := by ring
              _ ≤ ((q₁ : ℝ) ^ b31 * (q₂ : ℝ) ^ 2) ^ 119 := hpow
              _ < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := h119
              _ = (K (1 / 240) ^ 270 * (q₂ : ℝ) ^ 3) * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 238) := by ring
          have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
          calc (q₁ : ℝ) ^ 354 = ((q₁ : ℝ) ^ 116) ^ 3 * (q₁ : ℝ) ^ 6 := by ring
            _ < (K (1 / 240) ^ 270 * (q₂ : ℝ) ^ 3) ^ 3 * (q₂ : ℝ) ^ 6 :=
                mul_lt_mul'' (pow_lt_pow_left₀ h116 (by positivity) (by decide))
                  (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity) (by positivity)
            _ = K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 15 := by ring
            _ ≤ K (1 / 240) ^ 810 * (q₂ : ℝ) ^ 122 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by decide)) (by positivity)
      exact alpha5_s3_B2b_q1_354_kill_lc53z hABC P hα5 hq2 hs_eq hC2_718 hC3_np hq1_354
    · -- `(b31, b32) = (1, 3)`
      left
      have hq2_116 : (q₂ : ℝ) ^ 116 < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122 := by
        refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) ?_ (by positivity)
        calc (q₂ : ℝ) ^ 116 * ((q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) = ((q₁ : ℝ) ^ 1 * (q₂ : ℝ) ^ 3) ^ 119 := by ring
          _ < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := h119
          _ = (K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122) * ((q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) := by ring
      have hq1_bd : (q₁ : ℝ) ^ 53886 < K (1 / 240) ^ 92910 * (P.p : ℝ) ^ 27956 := by
        have h := elim_pow_lc53 hq1_pos hq2_pos (by decide) (by decide) (by decide) hC1_718 hq2_116
        rw [show 718 * 116 - 122 * 241 = 53886 by decide] at h; exact lt_of_lt_of_eq h (by ring)
      have hs_232 : (P.s : ℝ) ^ 232 < K (1 / 240) ^ 1350 * (q₁ : ℝ) ^ 958 := by
        have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5 := by
          have hq3_2 : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) * (q₂ : ℝ) ^ 3 := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ * q₂ ^ 3)
          rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
          calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
              < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 3) := mul_lt_mul_of_pos_left hq3_2 (by positivity)
            _ = (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5 := by ring
        calc (P.s : ℝ) ^ 232 = ((P.s : ℝ) ^ 2) ^ 116 := by rw [← pow_mul]
          _ < ((q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5) ^ 116 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
          _ = (q₁ : ℝ) ^ 348 * ((q₂ : ℝ) ^ 116) ^ 5 := by ring
          _ < (q₁ : ℝ) ^ 348 * (K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122) ^ 5 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_116 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 1350 * (q₁ : ℝ) ^ 958 := by ring
      have hp_q1 : (P.p : ℝ) ^ 164952 < K (1 / 240) ^ 436710 * (q₁ : ℝ) ^ 230878 := by
        calc (P.p : ℝ) ^ 164952 = ((P.p : ℝ) ^ 711) ^ 232 := by rw [← pow_mul]
          _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 232 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
          _ = K (1 / 240) ^ 111360 * ((P.s : ℝ) ^ 232) ^ 241 := by ring
          _ < K (1 / 240) ^ 111360 * (K (1 / 240) ^ 1350 * (q₁ : ℝ) ^ 958) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_232 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 436710 * (q₁ : ℝ) ^ 230878 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hp_bd := elim_pow_lc53 hp_pos hq1_pos (by decide) (by decide) (by decide) hp_q1 hq1_bd
      rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · -- `(b31, b32) = (2, 1)`
      left
      have hq3_2 : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ ^ 2 * q₂)
      have hq2_1195 : (q₂ : ℝ) ^ 1195 < (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 964 := by
        refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 241) ?_ (by positivity)
        calc (q₂ : ℝ) ^ 1195 * (q₂ : ℝ) ^ 241 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := pow_lt_pow_left₀ hC2_718 (by positivity) (by decide)
          _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
          _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₁ : ℝ) ^ 482 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ)) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_2 (by positivity) (by decide)) (by positivity)
          _ = ((K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 964) * (q₂ : ℝ) ^ 241 := by rw [mul_pow, ← pow_mul]; ring
      have hq2_bd : (q₂ : ℝ) ^ 625686 < K (1 / 240) ^ 576000 * (P.p : ℝ) ^ 578400 := by
        have h := elim_pow_lc53 hq2_pos hq1_pos (by decide) (by decide) (by decide) hq2_1195 hC1_718
        rw [show 1195 * 718 - 241 * 964 = 625686 by decide] at h; exact lt_of_lt_of_eq h (by ring)
      have hs_718 : (P.s : ℝ) ^ 718 < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₂ : ℝ) ^ 1559 := by
        have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 4 * (q₂ : ℝ) ^ 3 := by
          rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
          calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
              < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) ^ 2 * (q₂ : ℝ)) := mul_lt_mul_of_pos_left hq3_2 (by positivity)
            _ = (q₁ : ℝ) ^ 4 * (q₂ : ℝ) ^ 3 := by ring
        calc (P.s : ℝ) ^ 718 = ((P.s : ℝ) ^ 2) ^ 359 := by rw [← pow_mul]
          _ < ((q₁ : ℝ) ^ 4 * (q₂ : ℝ) ^ 3) ^ 359 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
          _ = ((q₁ : ℝ) ^ 718) ^ 2 * (q₂ : ℝ) ^ 1077 := by ring
          _ < ((K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 2 * (q₂ : ℝ) ^ 1077 :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hC1_718 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₂ : ℝ) ^ 1559 := by ring
      have hp_q2 : (P.p : ℝ) ^ 394336 < K (1 / 240) ^ 460320 * (q₂ : ℝ) ^ 375719 := by
        refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 116162) ?_ (by positivity)
        calc (P.p : ℝ) ^ 394336 * (P.p : ℝ) ^ 116162 = ((P.p : ℝ) ^ 711) ^ 718 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 718 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
          _ = K (1 / 240) ^ 344640 * ((P.s : ℝ) ^ 718) ^ 241 := by ring
          _ < K (1 / 240) ^ 344640 * (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * (q₂ : ℝ) ^ 1559) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_718 (by positivity) (by decide)) (by positivity)
          _ = (K (1 / 240) ^ 460320 * (q₂ : ℝ) ^ 375719) * (P.p : ℝ) ^ 116162 := by ring
      have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
      rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · -- `(b31, b32) = (4, 1)` ⇒ `4 ≤ v_{q₁}(d) ≤ 2*e₁ - 1` ⇒ `3 ≤ e₁`!
      left
      have he1_3 : 3 ≤ P.m.factorization q₁ := by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, he3_1, mul_one] at hsum
        have hf : (σ 1 (q₃ ^ 2)).factorization q₁ = 4 := by
          rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, pow_one, Nat.factorization_mul (pow_ne_zero 4 hq1.ne_zero) hq2.pos.ne',
            add_apply, hq1.factorization_pow, Finsupp.single_eq_same, hq2.factorization, Finsupp.single_eq_of_ne h12.ne, add_zero]
        have := hF1.hd_s_le hq1_s; omega
      have hq3_sq : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ 4 * (q₂ : ℝ) := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ ^ 4 * q₂)
      exact alpha5_s3_B2b_b341_lc53z hABC P hα5 hq1 hq2 hs_eq he1_3 hq3_sq hC1_nq3 hC2_718
    · -- `(b31, b32) = (3, 1)`: split `3 ≤ e₁` vs `e₁ = 2` (`¬ q₁ ∣ S₂`)!
      left
      rcases (by omega : 3 ≤ P.m.factorization q₁ ∨ P.m.factorization q₁ = 2) with he1_3 | he1_eq2
      · have hq3_sq : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ 4 * (q₂ : ℝ) := by
          have hnat : q₃ ^ 2 < q₁ ^ 4 * q₂ := by
            have h1 : q₁ ^ 3 ≤ q₁ ^ 4 := Nat.pow_le_pow_right hq1.pos (by decide)
            have h2 := Nat.mul_le_mul_right q₂ h1
            nlinarith [hS3_eq]
          exact_mod_cast hnat
        exact alpha5_s3_B2b_b341_lc53z hABC P hα5 hq1 hq2 hs_eq he1_3 hq3_sq hC1_nq3 hC2_718
      · have hq1_nS2 : ¬ q₁ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
          have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
          rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, he3_1, mul_one] at hsum
          have hf3 : (σ 1 (q₃ ^ 2)).factorization q₁ = 3 := by
            rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, pow_one, Nat.factorization_mul (pow_ne_zero 3 hq1.ne_zero) hq2.pos.ne',
              add_apply, hq1.factorization_pow, Finsupp.single_eq_same, hq2.factorization, Finsupp.single_eq_of_ne h12.ne, add_zero]
          have h2 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd
          have := hF1.hd_s_le hq1_s; omega
        have hC2_nq1 : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 := by
          have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (show 718 ≤ 480 * P.m.factorization q₂ - 242 by omega))
            (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos P.hp_prime.pos hq3.pos) (hF2.hR_nb hq1_nS2))
          simpa only [Nat.cast_mul] using h0
        have hq3_2 : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₂ : ℝ) := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ ^ 3 * q₂)
        have hq2_1195 : (q₂ : ℝ) ^ 1195 < (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 723 := by
          refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 241) ?_ (by positivity)
          calc (q₂ : ℝ) ^ 1195 * (q₂ : ℝ) ^ 241 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_add, ← pow_mul]
            _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := pow_lt_pow_left₀ hC2_nq1 (by positivity) (by decide)
            _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
            _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * ((q₁ : ℝ) ^ 3 * (q₂ : ℝ)) ^ 241 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_2 (by positivity) (by decide)) (by positivity)
            _ = ((K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₁ : ℝ) ^ 723) * (q₂ : ℝ) ^ 241 := by rw [mul_pow, ← pow_mul]; ring
        have hq2_bd : (q₂ : ℝ) ^ 683767 < K (1 / 240) ^ 518160 * (P.p : ℝ) ^ 520319 := by
          have h := elim_pow_lc53 hq2_pos hq1_pos (by decide) (by decide) (by decide) hq2_1195 hC1_718
          rw [show 1195 * 718 - 241 * 723 = 683767 by decide] at h; exact lt_of_lt_of_eq h (by ring)
        have hs_1436 : (P.s : ℝ) ^ 1436 < K (1 / 240) ^ 1200 * (P.p : ℝ) ^ 1205 * (q₂ : ℝ) ^ 3359 := by
          have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 5 * (q₂ : ℝ) ^ 3 := by
            rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
            calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
                < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) ^ 3 * (q₂ : ℝ)) := mul_lt_mul_of_pos_left hq3_2 (by positivity)
              _ = (q₁ : ℝ) ^ 5 * (q₂ : ℝ) ^ 3 := by ring
          calc (P.s : ℝ) ^ 1436 = ((P.s : ℝ) ^ 2) ^ 718 := by rw [← pow_mul]
            _ < ((q₁ : ℝ) ^ 5 * (q₂ : ℝ) ^ 3) ^ 718 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
            _ = ((q₁ : ℝ) ^ 718) ^ 5 * (q₂ : ℝ) ^ 2154 := by ring
            _ < ((K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241) ^ 5 * (q₂ : ℝ) ^ 2154 :=
                mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hC1_718 (by positivity) (by decide)) (by positivity)
            _ = K (1 / 240) ^ 1200 * (P.p : ℝ) ^ 1205 * (q₂ : ℝ) ^ 3359 := by ring
        have hp_q2 : (P.p : ℝ) ^ 730591 < K (1 / 240) ^ 978480 * (q₂ : ℝ) ^ 809519 := by
          refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 290405) ?_ (by positivity)
          calc (P.p : ℝ) ^ 730591 * (P.p : ℝ) ^ 290405 = ((P.p : ℝ) ^ 711) ^ 1436 := by rw [← pow_add, ← pow_mul]
            _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 1436 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
            _ = K (1 / 240) ^ 689280 * ((P.s : ℝ) ^ 1436) ^ 241 := by ring
            _ < K (1 / 240) ^ 689280 * (K (1 / 240) ^ 1200 * (P.p : ℝ) ^ 1205 * (q₂ : ℝ) ^ 3359) ^ 241 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_1436 (by positivity) (by decide)) (by positivity)
            _ = (K (1 / 240) ^ 978480 * (q₂ : ℝ) ^ 809519) * (P.p : ℝ) ^ 290405 := by ring
        have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
        rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · -- `(b31, b32) = (1, 2)`
      rw [pow_one] at hS3_eq
      exact alpha5_s3_B2b_b12_lc53z hABC P hα5 hq1 hq2 hq3 hq1_ge3 h12 h23 hd_pf hs_eq hq2_s
        he1_2 he2_2 he3_1 hS3_eq hC1_nq3 hC2_gen hq3_nS1
  · -- `¬ q₃ ∣ S₂`: `q₂ ^ 477 < K ^ 240 * P.p ^ 241`!
    left
    have hF2' := sigma_supp_three_lc53z P hq2 hq3 hq1 h23.ne h12.ne' (lt_trans h12 h23).ne'
      (hd_pf.trans triple_perm_lc53z.2.2.1)
    have h0 := lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (show 718 ≤ 480 * P.m.factorization q₂ - 242 by omega))
      (sigma_even_abc_240_lc53 hABC hq2 (by omega) (Nat.mul_pos P.hp_prime.pos hq1.pos) (hF2'.hR_nb hq3_S2))
    have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
    have hq2_477 : (q₂ : ℝ) ^ 477 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
      refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 241) ?_ (by positivity)
      calc (q₂ : ℝ) ^ 477 * (q₂ : ℝ) ^ 241 = (q₂ : ℝ) ^ 718 := by rw [← pow_add]
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ)) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hq1_lt hp_pos) (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 241 := by rw [mul_pow]; ring
    have hq3_bd : (q₃ : ℝ) ^ 113526 < K (1 / 240) ^ 230160 * (P.p : ℝ) ^ 116162 := by
      calc (q₃ : ℝ) ^ 113526 = ((q₃ : ℝ) ^ 238) ^ 477 := by rw [← pow_mul]
        _ < (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 477 := pow_lt_pow_left₀ hC3_np (by positivity) (by decide)
        _ < (K (1 / 240) ^ 240 * ((q₂ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 477 :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hq1_lt hq2_pos)
              (by positivity) (by decide)) (by positivity)) (by positivity) (by decide)
        _ = K (1 / 240) ^ 114480 * ((q₂ : ℝ) ^ 477) ^ 482 := by ring
        _ < K (1 / 240) ^ 114480 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 482 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_477 (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 230160 * (P.p : ℝ) ^ 116162 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    have hs_bd : (P.s : ℝ) ^ 113526 < K (1 / 240) ^ 344400 * (P.p : ℝ) ^ 230878 := by
      rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
      calc (q₁ : ℝ) ^ 113526 * (q₂ : ℝ) ^ 113526 * (q₃ : ℝ) ^ 113526
          < (q₂ : ℝ) ^ 113526 * (q₂ : ℝ) ^ 113526 * (K (1 / 240) ^ 230160 * (P.p : ℝ) ^ 116162) :=
            mul_lt_mul'' (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity))
              hq3_bd (by positivity) (by positivity)
        _ = ((q₂ : ℝ) ^ 477) ^ 476 * (K (1 / 240) ^ 230160 * (P.p : ℝ) ^ 116162) := by ring
        _ < (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 476 * (K (1 / 240) ^ 230160 * (P.p : ℝ) ^ 116162) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq2_477 (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 344400 * (P.p : ℝ) ^ 230878 := by ring
    have hp_bd := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_bd
    rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)

private theorem alpha5_s3_e3_one_c3_zero_B3_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he1_1 : P.m.factorization q₁ = 1) (he2_2 : 2 ≤ P.m.factorization q₂) (he3_1 : P.m.factorization q₃ = 1)
    (b31 b32 : ℕ) (hb31 : 1 ≤ b31) (hb32 : 1 ≤ b32) (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne (hd_pf.trans triple_perm_lc53z.2.1)
  have hb31_eq1 : b31 = 1 := by
    have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
    rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, hF1.hd_s_e1 hq1_s he1_1, he3_1, mul_one] at hsum
    have hf : (σ 1 (q₃ ^ 2)).factorization q₁ = b31 := by
      rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, Nat.factorization_mul (pow_ne_zero _ hq1.ne_zero) (pow_ne_zero _ hq2.ne_zero),
        add_apply, hq1.factorization_pow, Finsupp.single_eq_same, hq2.factorization_pow, Finsupp.single_eq_of_ne h12.ne, add_zero]
    omega
  subst hb31_eq1
  have hq1_nS2 : ¬ q₁ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
    have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
    rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, hF1.hd_s_e1 hq1_s he1_1, he3_1, mul_one] at hsum
    have hf3 : (σ 1 (q₃ ^ 2)).factorization q₁ = 1 := by
      rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, pow_one, Nat.factorization_mul hq1.pos.ne' (pow_ne_zero _ hq2.ne_zero),
        add_apply, hq1.factorization_self, hq2.factorization_pow, Finsupp.single_eq_of_ne h12.ne, add_zero]
    have h2 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd; omega
  have hC2_nq1 : (q₂ : ℝ) ^ (480 * P.m.factorization q₂ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 := by
    simpa only [Nat.cast_mul] using sigma_even_abc_240_lc53 hABC hq2 (by omega)
      (Nat.mul_pos P.hp_prime.pos hq3.pos) (hF2.hR_nb hq1_nS2)
  have h119 := alpha5_s3_c3_zero_pow119_lc53z hABC hq3 hS3_eq hC3_np
  rcases (by omega : b32 = 1 ∨ b32 = 2 ∨ b32 = 3 ∨ 4 ≤ b32) with rfl | rfl | rfl | hb32_4
  · exfalso; rw [pow_one, pow_one] at hS3_eq
    have : q₁ * q₂ < q₃ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' (lt_trans h12 h23) h23
    omega
  · -- `b32 = 2`: `q₃ ^ 2 < q₁ * q₂ ^ 2 < q₂ ^ 3`, `(C2-no-q1)^2` ⇒ `q₂ ^ 713 < K ^ 480 * P.p ^ 482`!
    have hq3_2 : (q₃ : ℝ) ^ 2 < (q₂ : ℝ) ^ 3 := by
      have hnat : q₃ ^ 2 < q₂ ^ 3 := by
        calc q₃ ^ 2 < q₁ ^ 1 * q₂ ^ 2 := by nlinarith [hS3_eq]
          _ < q₂ * q₂ ^ 2 := by rw [pow_one]; exact Nat.mul_lt_mul_of_pos_right h12 (pow_pos hq2.pos 2)
          _ = q₂ ^ 3 := by ring
      exact_mod_cast hnat
    have hC2' : (q₂ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 :=
      lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) hC2_nq1
    have hq2_713 : (q₂ : ℝ) ^ 713 < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 := by
      refine lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 723) ?_ (by positivity)
      calc (q₂ : ℝ) ^ 713 * (q₂ : ℝ) ^ 723 = ((q₂ : ℝ) ^ 718) ^ 2 := by rw [← pow_add, ← pow_mul]
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) ^ 2 := pow_lt_pow_left₀ hC2' (by positivity) (by decide)
        _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * ((q₃ : ℝ) ^ 2) ^ 241 := by ring
        _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 * ((q₂ : ℝ) ^ 3) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_2 (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) * (q₂ : ℝ) ^ 723 := by rw [← pow_mul]
    have hs2 : (P.s : ℝ) ^ 2 < (q₂ : ℝ) ^ 7 := by
      rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
      have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
      calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
          < (q₂ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₂ : ℝ) ^ 3 :=
            mul_lt_mul'' (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity))
              hq3_2 (by positivity) (by positivity)
        _ = (q₂ : ℝ) ^ 7 := by ring
    have hp_q2 : (P.p : ℝ) ^ 1422 < K (1 / 240) ^ 960 * (q₂ : ℝ) ^ 1687 := by
      calc (P.p : ℝ) ^ 1422 = ((P.p : ℝ) ^ 711) ^ 2 := by rw [← pow_mul]
        _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 2 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
        _ = K (1 / 240) ^ 960 * ((P.s : ℝ) ^ 2) ^ 241 := by ring
        _ < K (1 / 240) ^ 960 * ((q₂ : ℝ) ^ 7) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs2 (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 960 * (q₂ : ℝ) ^ 1687 := by rw [← pow_mul]
    have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_713
    rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
  · -- `b32 = 3`: `q₃ < q₂ ^ 2`, `P.s < q₂ ^ 4`.
    have hq3_lt : q₃ < q₂ ^ 2 := by
      have h1 : q₃ ^ 2 < (q₂ ^ 2) ^ 2 := by
        calc q₃ ^ 2 < q₁ ^ 1 * q₂ ^ 3 := by nlinarith [hS3_eq]
          _ < q₂ * q₂ ^ 3 := by rw [pow_one]; exact Nat.mul_lt_mul_of_pos_right h12 (pow_pos hq2.pos 3)
          _ = (q₂ ^ 2) ^ 2 := by ring
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
    have hs_lt : (P.s : ℝ) < (q₂ : ℝ) ^ 4 := by
      have hnat : P.s < q₂ ^ 4 := by
        calc P.s = q₁ * q₂ * q₃ := hs_eq
          _ < q₂ * q₂ * q₂ ^ 2 := Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_right h12 hq2.pos) hq3_lt
          _ = q₂ ^ 4 := by ring
      exact_mod_cast hnat
    have hkill_q2_716 : (q₂ : ℝ) ^ 716 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 → (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := fun hq2_bd ↦ by
      have hp_q2 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (q₂ : ℝ) ^ 964 := by
        calc (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := hEu
          _ < K (1 / 240) ^ 480 * ((q₂ : ℝ) ^ 4) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 480 * (q₂ : ℝ) ^ 964 := by rw [← pow_mul]
      have hp_bd := elim_pow_lc53 hp_pos hq2_pos (by decide) (by decide) (by decide) hp_q2 hq2_bd
      rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    rcases (by omega : 3 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 2) with he2_3 | he2_eq2
    · have hC2' : (q₂ : ℝ) ^ 1198 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 :=
        lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) hC2_nq1
      refine hkill_q2_716 (lt_of_mul_lt_mul_right (a := (q₂ : ℝ) ^ 482) ?_ (by positivity))
      calc (q₂ : ℝ) ^ 716 * (q₂ : ℝ) ^ 482 = (q₂ : ℝ) ^ 1198 := by rw [← pow_add]
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 := hC2'
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₂ : ℝ) ^ 2) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by exact_mod_cast hq3_lt) hp_pos)
              (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₂ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
    · by_cases hq3_S2 : q₃ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))
      · -- Both `q₂` (in `S₃` since `v_{q₂}(d) ≤ 3 = b32`) and `q₃` (in `S₂`) are exhausted ⇒ `S₁ = P.p ^ c₁`!
        have hq2_nS1 : ¬ q₂ ∣ σ 1 (q₁ ^ 2) := fun hd ↦ by
          have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
          rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, he1_1, he3_1, mul_one] at hsum
          have hf3 : (σ 1 (q₃ ^ 2)).factorization q₂ = 3 := by
            rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, pow_one, Nat.factorization_mul hq1.pos.ne' (pow_ne_zero 3 hq2.ne_zero),
              add_apply, hq1.factorization, Finsupp.single_eq_of_ne h12.ne', hq2.factorization_pow,
              Finsupp.single_eq_same, zero_add]
          have h1 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
          have := hF2.hd_s_le hq2_s; omega
        have hq3_nS1 : ¬ q₃ ∣ σ 1 (q₁ ^ 2) := fun hd ↦ by
          have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
          rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1, he1_1, mul_one] at hsum
          have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
          have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hq3_S2; omega
        set c₁ := (σ 1 (q₁ ^ 2)).factorization P.p
        have hS1_eq : q₁ ^ 2 + q₁ + 1 = P.p ^ c₁ := by
          have h := hF1.hS_eq; rw [he1_1, mul_one] at h
          conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq1, h]
          rw [Nat.factorization_eq_zero_of_not_dvd hq2_nS1, Nat.factorization_eq_zero_of_not_dvd hq3_nS1,
            pow_zero, pow_zero, mul_one, mul_one]
        have hq2_116 : (q₂ : ℝ) ^ 116 < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122 := by
          refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) ?_ (by positivity)
          calc (q₂ : ℝ) ^ 116 * ((q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) = ((q₁ : ℝ) ^ 1 * (q₂ : ℝ) ^ 3) ^ 119 := by ring
            _ < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241 := h119
            _ = (K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122) * ((q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 241) := by ring
        rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 ∨ 3 ≤ c₁) with h0 | h1 | h2 | hc1_3
        · exfalso; rw [h0, pow_zero] at hS1_eq; nlinarith [hq1.two_le]
        · rw [h1, pow_one] at hS1_eq
          have hq1_sq : (q₁ : ℝ) ^ 2 < (P.p : ℝ) := by exact_mod_cast (by nlinarith [hS1_eq] : q₁ ^ 2 < P.p)
          have hq2_116p : (q₂ : ℝ) ^ 116 < K (1 / 240) ^ 270 * (P.p : ℝ) ^ 61 := by
            calc (q₂ : ℝ) ^ 116 < K (1 / 240) ^ 270 * ((q₁ : ℝ) ^ 2) ^ 61 := by rw [← pow_mul]; exact hq2_116
              _ < K (1 / 240) ^ 270 * (P.p : ℝ) ^ 61 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_sq (by positivity) (by decide)) (by positivity)
          have hs_232 : (P.s : ℝ) ^ 232 < K (1 / 240) ^ 1350 * (P.p : ℝ) ^ 479 := by
            have hs2 : (P.s : ℝ) ^ 2 < (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5 := by
              have hq3_2 : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) * (q₂ : ℝ) ^ 3 := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ * q₂ ^ 3)
              rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
              calc (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * (q₃ : ℝ) ^ 2
                  < (q₁ : ℝ) ^ 2 * (q₂ : ℝ) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ) ^ 3) := mul_lt_mul_of_pos_left hq3_2 (by positivity)
                _ = (q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5 := by ring
            calc (P.s : ℝ) ^ 232 = ((P.s : ℝ) ^ 2) ^ 116 := by rw [← pow_mul]
              _ < ((q₁ : ℝ) ^ 3 * (q₂ : ℝ) ^ 5) ^ 116 := pow_lt_pow_left₀ hs2 (by positivity) (by decide)
              _ = ((q₁ : ℝ) ^ 2) ^ 174 * ((q₂ : ℝ) ^ 116) ^ 5 := by ring
              _ < (P.p : ℝ) ^ 174 * (K (1 / 240) ^ 270 * (P.p : ℝ) ^ 61) ^ 5 :=
                  mul_lt_mul'' (pow_lt_pow_left₀ hq1_sq (by positivity) (by decide))
                    (pow_lt_pow_left₀ hq2_116p (by positivity) (by decide)) (by positivity) (by positivity)
              _ = K (1 / 240) ^ 1350 * (P.p : ℝ) ^ 479 := by ring
          have hp_bd : (P.p : ℝ) ^ 49513 < K (1 / 240) ^ 436710 := by
            have h := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_232
            rwa [show 711 * 232 - 479 * 241 = 49513 by decide, ← pow_mul, ← pow_mul, ← pow_add,
              show 480 * 232 + 1350 * 241 = 436710 by decide] at h
          exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
        · exact absurd ⟨P.p, by rw [hS1_eq, h2, sq]⟩ (not_isSquare_phi3 hq1.one_le)
        · have hq1_4 := phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq1 P.hp_prime hc1_3 hS1_eq
          have hq2_7 : (q₂ : ℝ) < K (1 / 240) ^ 7 := lt_of_pow_lt_pow_left₀ 116 (by positivity) <| by
            calc (q₂ : ℝ) ^ 116 < K (1 / 240) ^ 270 * (q₁ : ℝ) ^ 122 := hq2_116
              _ < K (1 / 240) ^ 270 * (K (1 / 240) ^ 4) ^ 122 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_4 (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 758 := by rw [← pow_mul, ← pow_add]
              _ < (K (1 / 240) ^ 7) ^ 116 := by rw [← pow_mul]; exact pow_lt_pow_right₀ hK (by decide)
          have hs_28 : (P.s : ℝ) < K (1 / 240) ^ 28 :=
            lt_trans hs_lt (by calc (q₂ : ℝ) ^ 4 < (K (1 / 240) ^ 7) ^ 4 := pow_lt_pow_left₀ hq2_7 (by positivity) (by decide)
              _ = K (1 / 240) ^ 28 := by rw [← pow_mul])
          have hp711 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 7228 := lt_of_lt_of_eq (lt_trans hEu
            (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_28 (by positivity) (by decide)) (by positivity))) (by ring)
          exact p_pow5_lt_of_scaled_lc53z hp1 hK hp711 (by decide)
      · -- `¬ q₃ ∣ S₂` and `¬ q₁ ∣ S₂` ⇒ `q₂ ^ 718 < K ^ 240 * P.p ^ 241`!
        have hR : ∀ r ∈ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).primeFactors, r ∣ P.p := fun r hr ↦ by
          have hr1 := hF2.hR_nb hq1_nS2 r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          exact (hrp.dvd_mul.mp hr1).resolve_right fun hq3r ↦
            hq3_S2 (((Nat.prime_dvd_prime_iff_eq hrp hq3).mp hq3r) ▸ Nat.dvd_of_mem_primeFactors hr)
        have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega) P.hp_prime.pos hR
        rw [he2_eq2, show 480 * 2 - 242 = 718 by decide] at h0
        exact hkill_q2_716 (lt_of_le_of_lt (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by decide)) h0)
  · -- `4 ≤ b32` ⇒ `q₂ ^ 113 < K ^ 270` ⇒ `q₂ < K ^ 4`!
    have hq2_113 : (q₂ : ℝ) ^ 113 < K (1 / 240) ^ 270 := by
      have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
      refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) ?_ (by positivity)
      have hpow : (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 476 ≤ ((q₁ : ℝ) ^ 1 * (q₂ : ℝ) ^ b32) ^ 119 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hq2.one_le) (by omega)) (by positivity)
      calc (q₂ : ℝ) ^ 113 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241)
          = (q₁ : ℝ) ^ 119 * (q₁ : ℝ) ^ 122 * (q₂ : ℝ) ^ 354 := by ring
        _ < (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 122 * (q₂ : ℝ) ^ 354 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity)) (by positivity)
        _ = (q₁ : ℝ) ^ 119 * (q₂ : ℝ) ^ 476 := by ring
        _ ≤ ((q₁ : ℝ) ^ 1 * (q₂ : ℝ) ^ b32) ^ 119 := hpow
        _ < K (1 / 240) ^ 270 * ((q₁ : ℝ) ^ 241 * (q₂ : ℝ) ^ 241) := by linarith
    have hq2_4 : (q₂ : ℝ) < K (1 / 240) ^ 4 := lt_of_pow_lt_pow_left₀ 113 (by positivity) <|
      lt_trans hq2_113 (by rw [← pow_mul]; exact pow_lt_pow_right₀ hK (by decide))
    exact alpha5_s3_c3_zero_q2_small_kill_lc53z hABC P hα5 h12 hs_eq hC3_np hq2_4

private theorem alpha5_s3_e3_one_c3_zero_B4_uniform_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ e₁ b21 b31 : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hs_eq : P.s = q₁ * q₂ * q₃)
    (he1 : 2 ≤ e₁) (hb21 : 1 ≤ b21) (hb31 : 2 ≤ b31) (hsum_b : b21 + b31 ≤ 2 * e₁ - 1)
    (hS2_eq : q₂ ^ 2 + q₂ + 1 = P.p * q₁ ^ b21)
    (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂)
    (hC1_nq2 : (q₁ : ℝ) ^ (480 * e₁ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq1_1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1.one_le
  have hq2_2 : (q₂ : ℝ) ^ 2 < (P.p : ℝ) * (q₁ : ℝ) ^ b21 := by exact_mod_cast (by nlinarith [hS2_eq] : q₂ ^ 2 < P.p * q₁ ^ b21)
  have hq3_2 : (q₃ : ℝ) ^ 2 < (q₁ : ℝ) ^ b31 * (q₂ : ℝ) := by exact_mod_cast (by nlinarith [hS3_eq] : q₃ ^ 2 < q₁ ^ b31 * q₂)
  have hq3_4_exact : (q₃ : ℝ) ^ 4 < (P.p : ℝ) * (q₁ : ℝ) ^ (2 * b31 + b21) := by
    calc (q₃ : ℝ) ^ 4 = ((q₃ : ℝ) ^ 2) ^ 2 := by rw [← pow_mul]
      _ < ((q₁ : ℝ) ^ b31 * (q₂ : ℝ)) ^ 2 := pow_lt_pow_left₀ hq3_2 (by positivity) (by decide)
      _ = (q₁ : ℝ) ^ (2 * b31) * (q₂ : ℝ) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm b31 2]
      _ < (q₁ : ℝ) ^ (2 * b31) * ((P.p : ℝ) * (q₁ : ℝ) ^ b21) := mul_lt_mul_of_pos_left hq2_2 (by positivity)
      _ = (P.p : ℝ) * (q₁ : ℝ) ^ (2 * b31 + b21) := by rw [← mul_assoc, mul_comm _ (P.p : ℝ), mul_assoc, ← pow_add]
  have hq3_4 : (q₃ : ℝ) ^ 4 < (P.p : ℝ) * (q₁ : ℝ) ^ (4 * e₁ - 3) :=
    lt_of_lt_of_le hq3_4_exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1_1 (by omega)) (by positivity))
  have hq1_bd : (q₁ : ℝ) ^ (956 * e₁ - 245) < K (1 / 240) ^ 960 * (P.p : ℝ) ^ 1205 := by
    refine lt_of_mul_lt_mul_right (a := (q₁ : ℝ) ^ (964 * e₁ - 723)) ?_ (by positivity)
    calc (q₁ : ℝ) ^ (956 * e₁ - 245) * (q₁ : ℝ) ^ (964 * e₁ - 723)
        = ((q₁ : ℝ) ^ (480 * e₁ - 242)) ^ 4 := by
            rw [← pow_add, ← pow_mul, show (956 * e₁ - 245) + (964 * e₁ - 723) = (480 * e₁ - 242) * 4 by omega]
      _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) ^ 4 := pow_lt_pow_left₀ hC1_nq2 (by positivity) (by decide)
      _ = K (1 / 240) ^ 960 * (P.p : ℝ) ^ 964 * ((q₃ : ℝ) ^ 4) ^ 241 := by ring
      _ < K (1 / 240) ^ 960 * (P.p : ℝ) ^ 964 * ((P.p : ℝ) * (q₁ : ℝ) ^ (4 * e₁ - 3)) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_4 (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 960 * (P.p : ℝ) ^ 1205) * (q₁ : ℝ) ^ (964 * e₁ - 723) := by
          rw [mul_pow, ← pow_mul, show (4 * e₁ - 3) * 241 = 964 * e₁ - 723 by omega]; ring
  have hs4 : (P.s : ℝ) ^ 4 < (P.p : ℝ) ^ 3 * (q₁ : ℝ) ^ (6 * e₁ - 1) := by
    rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
    calc (q₁ : ℝ) ^ 4 * (q₂ : ℝ) ^ 4 * (q₃ : ℝ) ^ 4
        = (q₁ : ℝ) ^ 4 * ((q₂ : ℝ) ^ 2) ^ 2 * (q₃ : ℝ) ^ 4 := by ring
      _ < (q₁ : ℝ) ^ 4 * ((P.p : ℝ) * (q₁ : ℝ) ^ b21) ^ 2 * ((P.p : ℝ) * (q₁ : ℝ) ^ (2 * b31 + b21)) :=
          mul_lt_mul'' (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_2 (by positivity) (by decide)) (by positivity))
            hq3_4_exact (by positivity) (by positivity)
      _ = (P.p : ℝ) ^ 3 * ((q₁ : ℝ) ^ 4 * (q₁ : ℝ) ^ (2 * b21) * (q₁ : ℝ) ^ (2 * b31 + b21)) := by
          rw [mul_pow, ← pow_mul, mul_comm b21 2]; ring
      _ = (P.p : ℝ) ^ 3 * (q₁ : ℝ) ^ (4 + 2 * b21 + (2 * b31 + b21)) := by rw [← pow_add, ← pow_add]
      _ ≤ (P.p : ℝ) ^ 3 * (q₁ : ℝ) ^ (6 * e₁ - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1_1 (by omega)) (by positivity)
  have hp_q1 : (P.p : ℝ) ^ 2121 < K (1 / 240) ^ 1920 * (q₁ : ℝ) ^ (1446 * e₁ - 241) := by
    refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 723) ?_ (by positivity)
    calc (P.p : ℝ) ^ 2121 * (P.p : ℝ) ^ 723 = ((P.p : ℝ) ^ 711) ^ 4 := by rw [← pow_add, ← pow_mul]
      _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 4 := pow_lt_pow_left₀ (abc240_s_bound_alpha5_lc53z hABC P hα5) (by positivity) (by decide)
      _ = K (1 / 240) ^ 1920 * ((P.s : ℝ) ^ 4) ^ 241 := by ring
      _ < K (1 / 240) ^ 1920 * ((P.p : ℝ) ^ 3 * (q₁ : ℝ) ^ (6 * e₁ - 1)) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs4 (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 1920 * (q₁ : ℝ) ^ (1446 * e₁ - 241)) * (P.p : ℝ) ^ 723 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show (6 * e₁ - 1) * 241 = 1446 * e₁ - 241 by omega]; ring
  have hp_bd := elim_pow_lc53 hp_pos hq1_pos (by omega) (by omega) (by omega) hp_q1 hq1_bd
  rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
  exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by omega)

private theorem alpha5_s3_e3_one_c3_zero_B4_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq1_ge3 : 3 ≤ q₁) (hq2_odd : Odd q₂)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s) (hq3_s : q₃ ∣ P.s)
    (he1_2 : 2 ≤ P.m.factorization q₁) (he2_1 : P.m.factorization q₂ = 1) (he3_1 : P.m.factorization q₃ = 1)
    (b31 b32 : ℕ) (hb31 : 1 ≤ b31) (hb32 : 1 ≤ b32) (hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32)
    (hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hEu := abc240_s_bound_alpha5_lc53z hABC P hα5
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne (hd_pf.trans triple_perm_lc53z.2.1)
  have hb32_eq1 : b32 = 1 := by
    have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
    rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1, he3_1, mul_one] at hsum
    have hf : (σ 1 (q₃ ^ 2)).factorization q₂ = b32 := by
      rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, Nat.factorization_mul (pow_ne_zero _ hq1.ne_zero) (pow_ne_zero _ hq2.ne_zero),
        add_apply, hq1.factorization_pow, Finsupp.single_eq_of_ne h12.ne', hq2.factorization_pow, Finsupp.single_eq_same, zero_add]
    omega
  subst hb32_eq1; rw [pow_one] at hS3_eq
  have hb31_ge2 : 2 ≤ b31 := by
    by_contra hlt; have h1 : b31 = 1 := by omega
    rw [h1, pow_one] at hS3_eq
    have : q₁ * q₂ < q₃ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' (lt_trans h12 h23) h23
    omega
  have hq2_nS1 : ¬ q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
    have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
    rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1, he3_1, mul_one] at hsum
    have hf3 : (σ 1 (q₃ ^ 2)).factorization q₂ = 1 := by
      rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, Nat.factorization_mul (pow_ne_zero _ hq1.ne_zero) hq2.pos.ne',
        add_apply, hq1.factorization_pow, Finsupp.single_eq_of_ne h12.ne', hq2.factorization_self, zero_add]
    have h1 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd; omega
  have hb31_fac : (σ 1 (q₃ ^ 2)).factorization q₁ = b31 := by
    rw [sigma_sq_eq_phi3_lc53z hq3, hS3_eq, Nat.factorization_mul (pow_ne_zero _ hq1.ne_zero) hq2.pos.ne',
      add_apply, hq1.factorization_pow, Finsupp.single_eq_same, hq2.factorization, Finsupp.single_eq_of_ne h12.ne, add_zero]
  by_cases hq3_S1 : q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
  · -- Subcase B4b: `q₃ ∣ S₁` ⇒ `¬ q₃ ∣ S₂`, so `q₂ ^ 2 + q₂ + 1 = P.p ^ c₂ * q₁ ^ b₂₁`.
    left
    have hq3_nS2 : ¬ q₃ ∣ σ 1 (q₂ ^ 2) := fun hd ↦ by
      have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₃)
      rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_c, hF3.hd_s_e1 hq3_s he3_1, he2_1, mul_one] at hsum
      have h1 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hq3_S1
      have h2 := (hq3.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd; omega
    set c₂ := (σ 1 (q₂ ^ 2)).factorization P.p
    set b21 := (σ 1 (q₂ ^ 2)).factorization q₁
    have hS2_eq : q₂ ^ 2 + q₂ + 1 = P.p ^ c₂ * q₁ ^ b21 := by
      have h := hF2.hS_eq; rw [he2_1, mul_one] at h
      conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq2, h]
      rw [Nat.factorization_eq_zero_of_not_dvd hq3_nS2, pow_zero, mul_one]
    rcases (by omega : c₂ = 0 ∨ (1 ≤ c₂ ∧ b21 = 0) ∨ (2 ≤ c₂ ∧ 1 ≤ b21) ∨ (c₂ = 1 ∧ 1 ≤ b21))
      with hc2_0 | ⟨hc2_1, hb21_0⟩ | ⟨hc2_2, hb21_1⟩ | ⟨hc2_1, hb21_1⟩
    · rw [hc2_0, pow_zero, one_mul] at hS2_eq
      have hb21_3 : 3 ≤ b21 := by
        rcases (by omega : b21 = 0 ∨ b21 = 1 ∨ b21 = 2 ∨ 3 ≤ b21) with h0 | h1 | h2 | h3
        · rw [h0, pow_zero] at hS2_eq; nlinarith [hq2.two_le]
        · rw [h1, pow_one] at hS2_eq; nlinarith [hq2.two_le]
        · exact absurd ⟨q₁, by rw [hS2_eq, h2, sq]⟩ (not_isSquare_phi3 hq2.one_le)
        · exact h3
      exact alpha5_s3_c3_zero_q2_small_kill_lc53z hABC P hα5 h12 hs_eq hC3_np
        (phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq2 hq1 hb21_3 hS2_eq)
    · rw [hb21_0, pow_zero, mul_one] at hS2_eq
      rcases (by omega : c₂ = 1 ∨ c₂ = 2 ∨ 3 ≤ c₂) with hc1 | hc2 | hc3
      · rw [hc1, pow_one] at hS2_eq
        have hq2_sq : (q₂ : ℝ) ^ 2 < (P.p : ℝ) := by exact_mod_cast (by nlinarith [hS2_eq] : q₂ ^ 2 < P.p)
        have hq1_lt : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast h12
        have hq3_476 : (q₃ : ℝ) ^ 476 < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 := by
          calc (q₃ : ℝ) ^ 476 = ((q₃ : ℝ) ^ 238) ^ 2 := by rw [← pow_mul]
            _ < (K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 2 := pow_lt_pow_left₀ hC3_np (by positivity) (by decide)
            _ < (K (1 / 240) ^ 240 * ((q₂ : ℝ) * (q₂ : ℝ)) ^ 241) ^ 2 :=
                pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hq1_lt (by exact_mod_cast hq2.pos))
                  (by positivity) (by decide)) (by positivity)) (by positivity) (by decide)
            _ = K (1 / 240) ^ 480 * ((q₂ : ℝ) ^ 2) ^ 482 := by ring
            _ < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482 :=
                mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq2_sq (by positivity) (by decide)) (by positivity)
        have hs_476 : (P.s : ℝ) ^ 476 < K (1 / 240) ^ 480 * (P.p : ℝ) ^ 958 := by
          rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
          calc (q₁ : ℝ) ^ 476 * (q₂ : ℝ) ^ 476 * (q₃ : ℝ) ^ 476
              < (q₂ : ℝ) ^ 476 * (q₂ : ℝ) ^ 476 * (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) :=
                mul_lt_mul'' (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq1_lt (by positivity) (by decide)) (by positivity))
                  hq3_476 (by positivity) (by positivity)
            _ = ((q₂ : ℝ) ^ 2) ^ 476 * (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) := by ring
            _ < (P.p : ℝ) ^ 476 * (K (1 / 240) ^ 480 * (P.p : ℝ) ^ 482) :=
                mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hq2_sq (by positivity) (by decide)) (by positivity)
            _ = K (1 / 240) ^ 480 * (P.p : ℝ) ^ 958 := by ring
        have hp_bd := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_476
        rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
        exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
      · exact absurd ⟨P.p, by rw [hS2_eq, hc2, sq]⟩ (not_isSquare_phi3 hq2.one_le)
      · exact alpha5_s3_c3_zero_q2_small_kill_lc53z hABC P hα5 h12 hs_eq hC3_np
          (phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq2 P.hp_prime hc3 hS2_eq)
    · -- `2 ≤ c₂ ∧ 1 ≤ b21` ⇒ Vieta `q₂ < 5 * P.p` ⇒ `P.p ^ 2 * q₁ < 50 * P.p ^ 2 ⇒ q₁ < 50 < K ^ 2`!
      have hp_dvd : P.p ∣ q₂ ^ 2 + q₂ + 1 := hS2_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
      have hq2_5p := alpha5_vieta_q_lt_5p_lc53z P hα5 hq2 hq2_odd (by omega) hq2_s hF1.hp_ne_b hp_dvd
      have hq1_lt50 : q₁ < 50 := Nat.lt_of_mul_lt_mul_left (a := P.p ^ 2) <| by
        calc P.p ^ 2 * q₁ ≤ P.p ^ c₂ * q₁ ^ b21 :=
              Nat.mul_le_mul (Nat.pow_le_pow_right P.hp_prime.pos hc2_2)
                (by simpa only [pow_one] using Nat.pow_le_pow_right hq1.pos hb21_1)
          _ = q₂ ^ 2 + q₂ + 1 := hS2_eq.symm
          _ < 2 * q₂ ^ 2 := by nlinarith [hq2.two_le]
          _ < 2 * (5 * P.p) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq2_5p (by decide)) (by decide)
          _ = P.p ^ 2 * 50 := by ring
      have hq1_K2 : (q₁ : ℝ) < K (1 / 240) ^ 2 := lt_trans (by exact_mod_cast hq1_lt50)
        (lt_trans (by norm_num : (50 : ℝ) < (19 : ℝ) ^ 2) (pow_lt_pow_left₀ h19 (by norm_num) (by decide)))
      have hq2_Kp : (q₂ : ℝ) < K (1 / 240) * (P.p : ℝ) := real_lt_K_mul_of_nat_lt_lc53z h19 (by decide) P.hp_prime.pos hq2_5p
      have hq3_238 : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 963 * (P.p : ℝ) ^ 241 := by
        calc (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := hC3_np
          _ < K (1 / 240) ^ 240 * (K (1 / 240) ^ 2 * (K (1 / 240) * (P.p : ℝ))) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (mul_lt_mul'' hq1_K2 hq2_Kp (by positivity) (by positivity))
                (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 963 * (P.p : ℝ) ^ 241 := by ring
      have hs_238 : (P.s : ℝ) ^ 238 < K (1 / 240) ^ 1677 * (P.p : ℝ) ^ 479 := by
        rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq, mul_pow, mul_pow]
        calc (q₁ : ℝ) ^ 238 * (q₂ : ℝ) ^ 238 * (q₃ : ℝ) ^ 238
            < (K (1 / 240) ^ 2) ^ 238 * (K (1 / 240) * (P.p : ℝ)) ^ 238 * (K (1 / 240) ^ 963 * (P.p : ℝ) ^ 241) :=
              mul_lt_mul'' (mul_lt_mul'' (pow_lt_pow_left₀ hq1_K2 (by positivity) (by decide))
                (pow_lt_pow_left₀ hq2_Kp (by positivity) (by decide)) (by positivity) (by positivity))
                hq3_238 (by positivity) (by positivity)
          _ = K (1 / 240) ^ 1677 * (P.p : ℝ) ^ 479 := by ring
      have hp_bd := elim_pow_lc53 hp_pos (by exact_mod_cast P.hs_pos) (by decide) (by decide) (by decide) hEu hs_238
      rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
    · -- `c₂ = 1 ∧ 1 ≤ b21` ⇒ UNIFORM 1-SHOT KILL FOR ALL `2 ≤ e₁`!
      rw [hc2_1, pow_one] at hS2_eq
      have hsum_b : b21 + b31 ≤ 2 * P.m.factorization q₁ - 1 := by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, he2_1, he3_1, mul_one, hb31_fac] at hsum
        have := hF1.hd_s_le hq1_s; omega
      have hC1_nq2 : (q₁ : ℝ) ^ (480 * P.m.factorization q₁ - 242) < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 := by
        simpa only [Nat.cast_mul] using sigma_even_abc_240_lc53 hABC hq1 (by omega)
          (Nat.mul_pos P.hp_prime.pos hq3.pos) (hF1.hR_nb hq2_nS1)
      exact alpha5_s3_e3_one_c3_zero_B4_uniform_lc53z hABC P hα5 hq1 hs_eq he1_2 hb21_1 hb31_ge2 hsum_b hS2_eq hS3_eq hC1_nq2
  · -- Subcase B4a: `¬ q₃ ∣ S₁` ⇒ `S₁ = P.p ^ c₁`!
    set c₁ := (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p
    have hS1_eq : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = P.p ^ c₁ := by
      have h := hF1.hS_eq; conv_lhs => rw [h]
      rw [Nat.factorization_eq_zero_of_not_dvd hq2_nS1, Nat.factorization_eq_zero_of_not_dvd hq3_S1,
        pow_zero, pow_zero, mul_one, mul_one]
    rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ 2 ≤ c₁) with hc0 | hc1 | hc2
    · exfalso; rw [hc0, pow_zero] at hS1_eq
      have := pow_lt_sigma_lc53z hq1 (a := 2 * P.m.factorization q₁) (by omega)
      have := Nat.one_le_pow (2 * P.m.factorization q₁) q₁ hq1.pos; omega
    · left; rw [hc1, pow_one] at hS1_eq
      have hq1_pow_lt_p : q₁ ^ (2 * P.m.factorization q₁) < P.p :=
        hS1_eq ▸ pow_lt_sigma_lc53z hq1 (by omega)
      have hq1_4_lt_p : q₁ ^ 4 < P.p :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hq1.pos (by omega : 4 ≤ 2 * P.m.factorization q₁)) hq1_pow_lt_p
      have hb31_le : b31 ≤ 2 * P.m.factorization q₁ := by
        have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
        rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, he3_1, mul_one, hb31_fac] at hsum
        exact le_trans (by omega) hF1.hd_le
      have hq3_lt_p : q₃ < P.p := Nat.lt_of_mul_lt_mul_right (a := q₃) <| by
        calc q₃ * q₃ < q₃ ^ 2 + q₃ + 1 := by nlinarith
          _ = q₁ ^ b31 * q₂ := hS3_eq
          _ < q₁ ^ (2 * P.m.factorization q₁) * q₃ :=
              Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_right hq1.pos hb31_le) h23 (pow_pos hq1.pos _)
          _ < P.p * q₃ := Nat.mul_lt_mul_of_pos_right hq1_pow_lt_p hq3.pos
      have hs4 : (P.s : ℝ) ^ 4 < (P.p : ℝ) ^ 9 := by
        have hnat : P.s ^ 4 < P.p ^ 9 := by
          rw [hs_eq]
          have h2 : q₂ ^ 4 < P.p ^ 4 := Nat.pow_lt_pow_left (lt_trans h23 hq3_lt_p) (by decide)
          have h3 : q₃ ^ 4 < P.p ^ 4 := Nat.pow_lt_pow_left hq3_lt_p (by decide)
          calc (q₁ * q₂ * q₃) ^ 4 = q₁ ^ 4 * q₂ ^ 4 * q₃ ^ 4 := by ring
            _ < P.p * P.p ^ 4 * P.p ^ 4 := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hq1_4_lt_p h2) h3
            _ = P.p ^ 9 := by ring
        exact_mod_cast hnat
      have hp675 : (P.p : ℝ) ^ 675 < K (1 / 240) ^ 1920 := by
        refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 2169) ?_ (by positivity)
        calc (P.p : ℝ) ^ 675 * (P.p : ℝ) ^ 2169 = ((P.p : ℝ) ^ 711) ^ 4 := by rw [← pow_add, ← pow_mul]
          _ < (K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241) ^ 4 := pow_lt_pow_left₀ hEu (by positivity) (by decide)
          _ = K (1 / 240) ^ 1920 * ((P.s : ℝ) ^ 4) ^ 241 := by ring
          _ < K (1 / 240) ^ 1920 * ((P.p : ℝ) ^ 9) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs4 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 1920 * (P.p : ℝ) ^ 2169 := by rw [← pow_mul]
      exact p_pow5_lt_of_scaled_lc53z hp1 hK hp675 (by decide)
    · right
      exact (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hq1 hq1_ge3 P.hp_prime (by omega) hc2 hS1_eq).2

/-- **[Block 2 — Master Closure of `P.α = 5, ω(P.s) = 3, e₃ = 1` under `EffectiveABC` ALONE]**
(0 `Poly`, 0 `JRB`, 0 `hTV`, anti-`IMP-12`):
Every odd perfect number with `P.α = 5`, `P.p ^ P.α < P.m`, `P.index.primeFactors = {q₁, q₂, q₃}`
(`q₁ < q₂ < q₃`), `omega P.s = 3`, and `P.m.factorization q₃ = 1` is effectively bounded `n < B(K)`. -/
theorem lock_c_alpha_five_omega_s_three_e3_one_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ : ℕ),
      P.α = 5 → P.p ^ P.α < P.m →
      q₁ < q₂ → q₂ < q₃ → P.index.primeFactors = {q₁, q₂, q₃} →
      omega P.s = 3 → P.m.factorization q₃ = 1 → n < B := by
  set X₁ : ℕ := Nat.ceil (K (1 / 240) ^ 200)
  set X₂ : ℕ := Nat.ceil ((2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1) ^ 5)
  set X : ℕ := max X₁ X₂
  refine ⟨2 ^ (4 ^ (1 + 3 + Nat.log 9 X)), fun n hodd hperf P q₁ q₂ q₃ hα5 hp_lt h12 h23 hd_pf hωs3 he3_1 ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, _, hq2_odd, hq3_odd, hq1_3, hω3⟩ := sorted_primes_props_lc53z hodd P h12 h23 hd_pf
  obtain ⟨hs_eq, hq1_s, hq2_s, hq3_s⟩ := omega_s_three_eq_prod_lc53z P h12 h23 hd_pf hωs3
  have hfinish : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ (P.p : ℝ) < 2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 →
      n < 2 ^ (4 ^ (1 + 3 + Nat.log 9 X)) := fun hbd ↦ by
    have hX : P.p ^ P.α < X := by
      rw [hα5]
      have hr : ((P.p ^ 5 : ℕ) : ℝ) < (X : ℝ) := by
        rw [Nat.cast_pow]
        rcases hbd with h1 | h2
        · exact lt_of_lt_of_le h1 (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_left X₁ X₂)))
        · exact lt_of_lt_of_le (pow_lt_pow_left₀ h2 (by positivity) (by decide : 5 ≠ 0))
            (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right X₁ X₂)))
      exact_mod_cast hr
    exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 3 X (le_of_eq hω3) hX).2
  by_cases hc3 : P.p ∣ σ 1 (q₃ ^ 2)
  · exact hfinish (Or.inl (alpha5_s3_e3_one_c3_pos_lc53z hABC hodd hperf P hα5 hp_lt hq1 hq2 hq3 hq3_odd
      h12 h23 hd_pf hs_eq hq1_s hq2_s hq3_s he3_1 hc3))
  · have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
    have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
    have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne (hd_pf.trans triple_perm_lc53z.1)
    have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne (hd_pf.trans triple_perm_lc53z.2.1)
    have hC3_np : (q₃ : ℝ) ^ 238 < K (1 / 240) ^ 240 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := by
      have h0 := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos hq1.pos hq2.pos)
        (hF3.hR_np (by rwa [he3_1, mul_one]))
      rw [he3_1, show 480 * 1 - 242 = 238 by decide] at h0; simpa only [Nat.cast_mul] using h0
    set b31 := (σ 1 (q₃ ^ 2)).factorization q₁; set b32 := (σ 1 (q₃ ^ 2)).factorization q₂
    have hS3_eq : q₃ ^ 2 + q₃ + 1 = q₁ ^ b31 * q₂ ^ b32 := by
      have h := hF3.hS_eq; rw [he3_1, mul_one] at h
      conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq3, h]
      rw [Nat.factorization_eq_zero_of_not_dvd hc3, pow_zero, one_mul]
    have hkill_q3_4 : (q₃ : ℝ) < K (1 / 240) ^ 4 → n < 2 ^ (4 ^ (1 + 3 + Nat.log 9 X)) := fun hq3_4 ↦ by
      have hs_12 : (P.s : ℝ) < K (1 / 240) ^ 12 := by
        rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq]
        have h1 : (q₁ : ℝ) < K (1 / 240) ^ 4 := lt_trans (by exact_mod_cast lt_trans h12 h23) hq3_4
        have h2 : (q₂ : ℝ) < K (1 / 240) ^ 4 := lt_trans (by exact_mod_cast h23) hq3_4
        exact lt_of_lt_of_eq (mul_lt_mul'' (mul_lt_mul'' h1 h2 (by positivity) (by positivity))
          hq3_4 (by positivity) (by positivity)) (by ring)
      have hp711 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 3372 := lt_of_lt_of_eq (lt_trans (abc240_s_bound_alpha5_lc53z hABC P hα5)
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_12 (by positivity) (by decide)) (by positivity))) (by ring)
      exact hfinish (Or.inl (p_pow5_lt_of_scaled_lc53z (by exact_mod_cast P.hp_prime.one_le) hK hp711 (by decide)))
    rcases Nat.eq_zero_or_pos b31 with hb31_0 | hb31_pos
    · rw [hb31_0, pow_zero, one_mul] at hS3_eq
      have hb32_3 : 3 ≤ b32 := by
        rcases (by omega : b32 = 0 ∨ b32 = 1 ∨ b32 = 2 ∨ 3 ≤ b32) with h0 | h1 | h2 | h3
        · rw [h0, pow_zero] at hS3_eq; nlinarith [hq3.two_le]
        · rw [h1, pow_one] at hS3_eq; nlinarith [hq3.two_le]
        · exact absurd ⟨q₂, by rw [hS3_eq, h2, sq]⟩ (not_isSquare_phi3 hq3.one_le)
        · exact h3
      exact hkill_q3_4 (phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq3 hq2 hb32_3 hS3_eq)
    · rcases Nat.eq_zero_or_pos b32 with hb32_0 | hb32_pos
      · rw [hb32_0, pow_zero, mul_one] at hS3_eq
        have hb31_3 : 3 ≤ b31 := by
          rcases (by omega : b31 = 0 ∨ b31 = 1 ∨ b31 = 2 ∨ 3 ≤ b31) with h0 | h1 | h2 | h3
          · rw [h0, pow_zero] at hS3_eq; nlinarith [hq3.two_le]
          · rw [h1, pow_one] at hS3_eq; nlinarith [hq3.two_le]
          · exact absurd ⟨q₁, by rw [hS3_eq, h2, sq]⟩ (not_isSquare_phi3 hq3.one_le)
          · exact h3
        exact hkill_q3_4 (phi3_eq_prime_pow_ge3_abc240_lc53 hABC hq3 hq1 hb31_3 hS3_eq)
      · rcases (by have := hF1.he1; omega : P.m.factorization q₁ = 1 ∨ 2 ≤ P.m.factorization q₁) with he1_1 | he1_2 <;>
          rcases (by have := hF2.he1; omega : P.m.factorization q₂ = 1 ∨ 2 ≤ P.m.factorization q₂) with he2_1 | he2_2
        · exact absurd (alpha5_s3_all_e_one_false_lc53z hodd hperf P hp_lt hq1 hq2 hq3 hd_pf hq1_s hq2_s hq3_s he1_1 he2_1 he3_1) False.elim
        · exact hfinish (Or.inl (alpha5_s3_e3_one_c3_zero_B3_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf
            hs_eq hq1_s hq2_s hq3_s he1_1 he2_2 he3_1 b31 b32 hb31_pos hb32_pos hS3_eq hC3_np))
        · exact hfinish (alpha5_s3_e3_one_c3_zero_B4_lc53z hABC P hα5 hq1 hq2 hq3 hq1_3 hq2_odd h12 h23 hd_pf
            hs_eq hq1_s hq2_s hq3_s he1_2 he2_1 he3_1 b31 b32 hb31_pos hb32_pos hS3_eq hC3_np)
        · exact hfinish (alpha5_s3_e3_one_c3_zero_B2_lc53z hABC P hα5 hq1 hq2 hq3 hq1_3 h12 h23 hd_pf
            hs_eq hq1_s hq2_s hq3_s he1_2 he2_2 he3_1 b31 b32 hb31_pos hb32_pos hS3_eq hC3_np)

/-! ### Block 3 — `P.α = 5, ω(P.s) = 3, 2 ≤ e₃` (`EffectiveABC + TruncatedVojtaSigmaSurfaceStmt`) -/

private theorem rhs_fac_p_lc53z {n : ℕ} (P : OddPerfectParams n) :
    (P.p ^ P.α * P.index).factorization P.p = P.α := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hnp : ¬ P.p ∣ P.index := fun hd ↦ by
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    exact P.hp_prime.not_dvd_one
      (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (P.hp_prime.dvd_of_dvd_pow (dvd_trans hd hd_m2)))
  rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) hd_pos.ne', add_apply,
    P.hp_prime.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnp, add_zero]

private theorem p_pow5_lt_pow_of_scaled_lc53z {p M : ℝ} (hp : 1 ≤ p) (hM : 1 < M)
    {A B D : ℕ} (h : p ^ A < M ^ B) (h5 : 5 * B < D * A) : p ^ 5 < M ^ D := by
  have hA : 0 < A := by
    by_contra h0; rw [show A = 0 by omega, mul_zero] at h5; omega
  exact lt_of_pow_lt_pow_left₀ A (by positivity) <| by
    calc (p ^ 5) ^ A = (p ^ A) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (M ^ B) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by decide)
      _ = M ^ (5 * B) := by rw [← pow_mul, mul_comm]
      _ < M ^ (D * A) := pow_lt_pow_right₀ hM h5
      _ = (M ^ D) ^ A := by rw [← pow_mul]

private theorem alpha5_s3_e3_ge3_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (he3_3 : 3 ≤ P.m.factorization q₃) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq3.pos
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  have hC3 : (q₃ : ℝ) ^ 1198 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := by
    have h0 := lt_of_le_of_lt
      (pow_le_pow_right₀ (by exact_mod_cast hq3.one_le)
        (show 1198 ≤ 480 * P.m.factorization q₃ - 242 by omega))
      (sigma_even_abc_240_lc53 hABC hq3 (by omega)
        (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq2.pos) hF3.hR_all)
    simpa only [Nat.cast_mul] using h0
  have hq1_lt : (q₁ : ℝ) < (q₃ : ℝ) := by exact_mod_cast lt_trans h12 h23
  have hq2_lt : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
  have hq3_716 : (q₃ : ℝ) ^ 716 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
    refine lt_of_mul_lt_mul_right (a := (q₃ : ℝ) ^ 482) ?_ (by positivity)
    have hmul : (P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) < (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by
      calc (P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) = (P.p : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
        _ < (P.p : ℝ) * ((q₃ : ℝ) * (q₃ : ℝ)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul'' hq1_lt hq2_lt (by positivity) (by positivity)) hp_pos
        _ = (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by ring
    calc (q₃ : ℝ) ^ 716 * (q₃ : ℝ) ^ 482 = (q₃ : ℝ) ^ 1198 := by rw [← pow_add]
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := hC3
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmul (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  have hs_lt : (P.s : ℝ) < (q₃ : ℝ) ^ 3 := by
    rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq]
    calc (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)
        < (q₃ : ℝ) * (q₃ : ℝ) * (q₃ : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul'' hq1_lt hq2_lt (by positivity) (by positivity)) hq3_pos
      _ = (q₃ : ℝ) ^ 3 := by ring
  have hp_q3 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by
    calc (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := abc240_s_bound_alpha5_lc53z hABC P hα5
      _ < K (1 / 240) ^ 480 * ((q₃ : ℝ) ^ 3) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (by decide)) (by positivity)
      _ = K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by rw [← pow_mul]
  have hp_bd := elim_pow_lc53 hp_pos hq3_pos (by decide) (by decide) (by decide) hp_q3 hq3_716
  rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
  exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)

private theorem alpha5_s3_e3_two_master_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (he3_2 : P.m.factorization q₃ = 2) :
    (q₃ : ℝ) ^ 236 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 ∧
    ∀ q_i : ℕ, 0 < q_i → P.s ≤ q_i * q₃ ^ 2 →
      (P.p : ℝ) ^ 25817 < K (1 / 240) ^ 114480 * (q_i : ℝ) ^ 28438 := by
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq3.pos
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  have hC3 : (q₃ : ℝ) ^ 718 < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := by
    have h0 := sigma_even_abc_240_lc53 hABC hq3 (by omega)
      (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hq1.pos) hq2.pos) hF3.hR_all
    rw [he3_2, show 480 * 2 - 242 = 718 by decide] at h0
    simpa only [Nat.cast_mul] using h0
  have hq1_lt : (q₁ : ℝ) < (q₃ : ℝ) := by exact_mod_cast lt_trans h12 h23
  have hq2_lt : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
  have hq3_236 : (q₃ : ℝ) ^ 236 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
    refine lt_of_mul_lt_mul_right (a := (q₃ : ℝ) ^ 482) ?_ (by positivity)
    have hmul : (P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) < (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by
      calc (P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ) = (P.p : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
        _ < (P.p : ℝ) * ((q₃ : ℝ) * (q₃ : ℝ)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul'' hq1_lt hq2_lt (by positivity) (by positivity)) hp_pos
        _ = (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by ring
    calc (q₃ : ℝ) ^ 236 * (q₃ : ℝ) ^ 482 = (q₃ : ℝ) ^ 718 := by rw [← pow_add]
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₁ : ℝ) * (q₂ : ℝ)) ^ 241 := hC3
      _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmul (by positivity) (by decide)) (by positivity)
      _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  refine ⟨hq3_236, fun q_i _ hle ↦ ?_⟩
  have hEu_qi : (P.p : ℝ) ^ 711 < (K (1 / 240) ^ 480 * (q_i : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by
    calc (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := abc240_s_bound_alpha5_lc53z hABC P hα5
      _ ≤ K (1 / 240) ^ 480 * ((q_i : ℝ) * (q₃ : ℝ) ^ 2) ^ 241 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) 241) (by positivity)
      _ = (K (1 / 240) ^ 480 * (q_i : ℝ) ^ 241) * (q₃ : ℝ) ^ 482 := by rw [mul_pow, ← pow_mul]; ring
  have helim := elim_pow_lc53 hp_pos hq3_pos (by decide) (by decide) (by decide) hEu_qi hq3_236
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    calc ((P.p : ℝ) ^ 25817) ^ 2 = (P.p : ℝ) ^ (711 * 236 - 241 * 482) := by rw [← pow_mul]
      _ < (K (1 / 240) ^ 480 * (q_i : ℝ) ^ 241) ^ 236 * (K (1 / 240) ^ 240) ^ 482 := helim
      _ = (K (1 / 240) ^ 114480 * (q_i : ℝ) ^ 28438) ^ 2 := by ring

private theorem alpha5_s3_e3_two_elim_qi_lc53z {p q_i Kval M : ℝ}
    (hp1 : 1 ≤ p) (hqi_pos : 0 < q_i) (hK_pos : 0 < Kval) (hKM : Kval ≤ M) (hM : 1 < M)
    (hp_qi : p ^ 25817 < Kval ^ 114480 * q_i ^ 28438)
    {A B C D : ℕ} (hA : 0 < A) (hAC : 28438 * C ≤ 25817 * A)
    (h5 : 5 * (114480 * A + 28438 * B) < D * (25817 * A - 28438 * C))
    (hqi_bd : q_i ^ A < M ^ B * p ^ C) : p ^ 5 < M ^ D := by
  have hp_pos : 0 < p := by linarith
  have hp_qiM : p ^ 25817 < M ^ 114480 * q_i ^ 28438 :=
    lt_of_lt_of_le hp_qi (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 114480) (by positivity))
  have hp_bd := elim_pow_lc53 hp_pos hqi_pos (b := 28438) (c := A) (d := C)
    (by decide) hA (by rw [mul_comm]; exact hAC) hp_qiM hqi_bd
  rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
  exact p_pow5_lt_pow_of_scaled_lc53z hp1 hM hp_bd (by rwa [mul_comm B 28438, mul_comm C 28438])

private theorem alpha5_s3_e3_two_non222_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (hq1_ge3 : 3 ≤ q₁) (h12 : q₁ < q₂) (h23 : q₂ < q₃)
    (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃) (hq1_s : q₁ ∣ P.s) (hq2_s : q₂ ∣ P.s)
    (he3_2 : P.m.factorization q₃ = 2)
    (hne22 : ¬ (P.m.factorization q₁ = 2 ∧ P.m.factorization q₂ = 2)) :
    (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := by
  have h19 := nineteen_lt_K_240_lc53 hABC; have hK : 1 < K (1 / 240) := by linarith
  have hK_pos : 0 < K (1 / 240) := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1.pos
  have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq2.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq3.pos
  obtain ⟨hq3_236, hmaster⟩ := alpha5_s3_e3_two_master_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf he3_2
  have hs_le_q1 : P.s ≤ q₁ * q₃ ^ 2 := by
    rw [hs_eq]; calc q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
      _ ≤ q₁ * (q₃ * q₃) := Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_right q₃ h23.le)
      _ = q₁ * q₃ ^ 2 := by ring
  have hs_le_q2 : P.s ≤ q₂ * q₃ ^ 2 := by
    rw [hs_eq]; calc q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
      _ ≤ q₂ * (q₃ * q₃) := Nat.mul_le_mul_left q₂ (Nat.mul_le_mul_right q₃ (lt_trans h12 h23).le)
      _ = q₂ * q₃ ^ 2 := by ring
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  -- Kill if `¬ q₁ ∣ S₃` or `¬ q₂ ∣ S₃` (`q₃ ^ 477 < K ^ 240 * P.p ^ 241`).
  have hkill_not_div_S3 : ∀ r : ℕ, r.Prime → r < q₃ →
      (∀ t ∈ (σ 1 (q₃ ^ (2 * P.m.factorization q₃))).primeFactors, t ∣ P.p * r) →
      (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := fun r hr hr_lt hR ↦ by
    have h0 := sigma_even_abc_240_lc53 hABC hq3 (by omega) (Nat.mul_pos P.hp_prime.pos hr.pos) hR
    rw [he3_2, show 480 * 2 - 242 = 718 by decide] at h0
    have hq3_477 : (q₃ : ℝ) ^ 477 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
      refine lt_of_mul_lt_mul_right (a := (q₃ : ℝ) ^ 241) ?_ (by positivity)
      calc (q₃ : ℝ) ^ 477 * (q₃ : ℝ) ^ 241 = (q₃ : ℝ) ^ 718 := by rw [← pow_add]
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (r : ℝ)) ^ 241 := by simpa only [Nat.cast_mul] using h0
        _ < K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀
              (mul_lt_mul_of_pos_left (by exact_mod_cast hr_lt) hp_pos) (by positivity) (by decide)) (by positivity)
        _ = (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) * (q₃ : ℝ) ^ 241 := by rw [mul_pow]; ring
    have hs_lt : (P.s : ℝ) < (q₃ : ℝ) ^ 3 := by
      rw [show (P.s : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) by exact_mod_cast hs_eq]
      have h1 : (q₁ : ℝ) < (q₃ : ℝ) := by exact_mod_cast lt_trans h12 h23
      have h2 : (q₂ : ℝ) < (q₃ : ℝ) := by exact_mod_cast h23
      calc (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)
          < (q₃ : ℝ) * (q₃ : ℝ) * (q₃ : ℝ) :=
            mul_lt_mul_of_pos_right (mul_lt_mul'' h1 h2 (by positivity) (by positivity)) hq3_pos
        _ = (q₃ : ℝ) ^ 3 := by ring
    have hp_q3 : (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by
      calc (P.p : ℝ) ^ 711 < K (1 / 240) ^ 480 * (P.s : ℝ) ^ 241 := abc240_s_bound_alpha5_lc53z hABC P hα5
        _ < K (1 / 240) ^ 480 * ((q₃ : ℝ) ^ 3) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_lt (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 480 * (q₃ : ℝ) ^ 723 := by rw [← pow_mul]
    have hp_bd := elim_pow_lc53 hp_pos hq3_pos (by decide) (by decide) (by decide) hp_q3 hq3_477
    rw [← pow_mul, ← pow_mul, ← pow_add] at hp_bd
    exact p_pow5_lt_of_scaled_lc53z hp1 hK hp_bd (by decide)
  -- Kill if `3 ≤ e_a` for `a ∈ {1, 2}` (`q_a ^ 141364 < K ^ 86160 * P.p ^ 86519`).
  have hkill_ge3 : ∀ qa qb : ℕ, qa.Prime → qb.Prime → qb < q₃ → P.s ≤ qa * q₃ ^ 2 →
      3 ≤ P.m.factorization qa →
      (∀ t ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, t ∣ P.p * qb * q₃) →
      (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 := fun qa qb hqa hqb hqb_lt hs_le hea3 hR ↦ by
    have h0 := lt_of_le_of_lt
      (pow_le_pow_right₀ (by exact_mod_cast hqa.one_le)
        (show 1198 ≤ 480 * P.m.factorization qa - 242 by omega))
      (sigma_even_abc_240_lc53 hABC hqa (by omega)
        (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hqb.pos) hq3.pos) hR)
    have hmul : (P.p : ℝ) * (qb : ℝ) * (q₃ : ℝ) < (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by
      calc (P.p : ℝ) * (qb : ℝ) * (q₃ : ℝ) = (P.p : ℝ) * ((qb : ℝ) * (q₃ : ℝ)) := by ring
        _ < (P.p : ℝ) * ((q₃ : ℝ) * (q₃ : ℝ)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by exact_mod_cast hqb_lt) hq3_pos) hp_pos
        _ = (P.p : ℝ) * (q₃ : ℝ) ^ 2 := by ring
    have hqa_bd : (qa : ℝ) ^ 141364 < K (1 / 240) ^ 86160 * (P.p : ℝ) ^ 86519 := by
      calc (qa : ℝ) ^ 141364 = ((qa : ℝ) ^ 1198) ^ 118 := by rw [← pow_mul]
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (qb : ℝ) * (q₃ : ℝ)) ^ 241) ^ 118 :=
            pow_lt_pow_left₀ (by simpa only [Nat.cast_mul] using h0) (by positivity) (by decide)
        _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ) ^ 2) ^ 241) ^ 118 :=
            pow_lt_pow_left₀ (mul_lt_mul_of_pos_left
              (pow_lt_pow_left₀ hmul (by positivity) (by decide)) (by positivity)) (by positivity) (by decide)
        _ = K (1 / 240) ^ 28320 * (P.p : ℝ) ^ 28438 * ((q₃ : ℝ) ^ 236) ^ 241 := by ring
        _ < K (1 / 240) ^ 28320 * (P.p : ℝ) ^ 28438 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 241 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_236 (by positivity) (by decide)) (by positivity)
        _ = K (1 / 240) ^ 86160 * (P.p : ℝ) ^ 86519 := by ring
    exact alpha5_s3_e3_two_elim_qi_lc53z hp1 (by exact_mod_cast hqa.pos) hK_pos le_rfl hK
      (hmaster qa hqa.pos hs_le) (by decide) (by decide) (by decide) hqa_bd
  by_cases hq1_S3 : q₁ ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃))
  · by_cases hq2_S3 : q₂ ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃))
    · rcases (by have := hF1.he1; omega : 3 ≤ P.m.factorization q₁ ∨ P.m.factorization q₁ = 2 ∨ P.m.factorization q₁ = 1)
        with he1_3 | he1_2 | he1_1
      · exact hkill_ge3 q₁ q₂ hq1 hq2 h23 hs_le_q1 he1_3 hF1.hR_all
      · rcases (by have := hF2.he1; omega : 3 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 1)
          with he2_3 | he2_1
        · exact hkill_ge3 q₂ q₁ hq2 hq1 (lt_trans h12 h23) hs_le_q2 he2_3 hF2.hR_all
        · -- `(2, 1, 2)`: `q₂ ∣ S₃` exhausts `v_{q₂}(d) = 1`, so `¬ q₂ ∣ S₁`!
          have hq2_nS1 : ¬ q₂ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) := fun hd ↦ by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1] at hsum
            have h1 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
            have h3 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq3 _).ne').mp hq2_S3; omega
          have h0 := sigma_even_abc_240_lc53 hABC hq1 (by omega)
            (Nat.mul_pos P.hp_prime.pos hq3.pos) (hF1.hR_nb hq2_nS1)
          rw [he1_2, show 480 * 2 - 242 = 718 by decide] at h0
          have hq1_bd : (q₁ : ℝ) ^ 169448 < K (1 / 240) ^ 114480 * (P.p : ℝ) ^ 114957 := by
            calc (q₁ : ℝ) ^ 169448 = ((q₁ : ℝ) ^ 718) ^ 236 := by rw [← pow_mul]
              _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) ^ 236 :=
                  pow_lt_pow_left₀ (by simpa only [Nat.cast_mul] using h0) (by positivity) (by decide)
              _ = K (1 / 240) ^ 56640 * (P.p : ℝ) ^ 56876 * ((q₃ : ℝ) ^ 236) ^ 241 := by ring
              _ < K (1 / 240) ^ 56640 * (P.p : ℝ) ^ 56876 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 241 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_236 (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 114480 * (P.p : ℝ) ^ 114957 := by ring
          exact alpha5_s3_e3_two_elim_qi_lc53z hp1 hq1_pos hK_pos le_rfl hK
            (hmaster q₁ hq1.pos hs_le_q1) (by decide) (by decide) (by decide) hq1_bd
      · rcases (by have := hF2.he1; omega : 3 ≤ P.m.factorization q₂ ∨ P.m.factorization q₂ = 2 ∨ P.m.factorization q₂ = 1)
          with he2_3 | he2_2 | he2_1
        · exact hkill_ge3 q₂ q₁ hq2 hq1 (lt_trans h12 h23) hs_le_q2 he2_3 hF2.hR_all
        · -- `(1, 2, 2)`: `q₁ ∣ S₃` exhausts `v_{q₁}(d) = 1`, so `¬ q₁ ∣ S₂`!
          have hq1_nS2 : ¬ q₁ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := fun hd ↦ by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, hF1.hd_s_e1 hq1_s he1_1] at hsum
            have h2 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd
            have h3 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq3 _).ne').mp hq1_S3; omega
          have h0 := sigma_even_abc_240_lc53 hABC hq2 (by omega)
            (Nat.mul_pos P.hp_prime.pos hq3.pos) (hF2.hR_nb hq1_nS2)
          rw [he2_2, show 480 * 2 - 242 = 718 by decide] at h0
          have hq2_bd : (q₂ : ℝ) ^ 169448 < K (1 / 240) ^ 114480 * (P.p : ℝ) ^ 114957 := by
            calc (q₂ : ℝ) ^ 169448 = ((q₂ : ℝ) ^ 718) ^ 236 := by rw [← pow_mul]
              _ < (K (1 / 240) ^ 240 * ((P.p : ℝ) * (q₃ : ℝ)) ^ 241) ^ 236 :=
                  pow_lt_pow_left₀ (by simpa only [Nat.cast_mul] using h0) (by positivity) (by decide)
              _ = K (1 / 240) ^ 56640 * (P.p : ℝ) ^ 56876 * ((q₃ : ℝ) ^ 236) ^ 241 := by ring
              _ < K (1 / 240) ^ 56640 * (P.p : ℝ) ^ 56876 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 241 :=
                  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_236 (by positivity) (by decide)) (by positivity)
              _ = K (1 / 240) ^ 114480 * (P.p : ℝ) ^ 114957 := by ring
          exact alpha5_s3_e3_two_elim_qi_lc53z hp1 hq2_pos hK_pos le_rfl hK
            (hmaster q₂ hq2.pos hs_le_q2) (by decide) (by decide) (by decide) hq2_bd
        · -- `(1, 1, 2)`: both `q₁, q₂` are exhausted in `S₃` ⇒ `q₁^2+q₁+1 = P.p*q₃ = q₂^2+q₂+1`!
          have hq2_nS1 : ¬ q₂ ∣ σ 1 (q₁ ^ 2) := fun hd ↦ by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₂)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_b, hF2.hd_s_e1 hq2_s he2_1, he1_1, mul_one] at hsum
            have h1 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 _).ne').mp hd
            have h3 := (hq2.dvd_iff_one_le_factorization (sigma_pos_lc53z hq3 _).ne').mp hq2_S3; omega
          have hq1_nS2 : ¬ q₁ ∣ σ 1 (q₂ ^ 2) := fun hd ↦ by
            have hsum := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := q₁)
            rw [rhs_fac_of_ne_p_lc53z P hF1.hp_ne_a, hF1.hd_s_e1 hq1_s he1_1, he2_1, mul_one] at hsum
            have h2 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 _).ne').mp hd
            have h3 := (hq1.dvd_iff_one_le_factorization (sigma_pos_lc53z hq3 _).ne').mp hq1_S3; omega
          have hS1_eq : q₁ ^ 2 + q₁ + 1 = P.p ^ (σ 1 (q₁ ^ 2)).factorization P.p * q₃ ^ (σ 1 (q₁ ^ 2)).factorization q₃ := by
            have h := hF1.hS_eq; rw [he1_1, mul_one] at h
            conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq1, h]
            rw [Nat.factorization_eq_zero_of_not_dvd hq2_nS1, pow_zero, mul_one]
          have hS2_eq : q₂ ^ 2 + q₂ + 1 = P.p ^ (σ 1 (q₂ ^ 2)).factorization P.p * q₃ ^ (σ 1 (q₂ ^ 2)).factorization q₃ := by
            have h := hF2.hS_eq; rw [he2_1, mul_one] at h
            conv_lhs => rw [← sigma_sq_eq_phi3_lc53z hq2, h]
            rw [Nat.factorization_eq_zero_of_not_dvd hq1_nS2, pow_zero, mul_one]
          have h2K119 := (const_pow_lt_K240_lc53z hABC).1
          have hpin : ∀ x : ℕ, x.Prime → 3 ≤ x → x < q₃ → P.s ≤ x * q₃ ^ 2 →
              ∀ c b : ℕ, x ^ 2 + x + 1 = P.p ^ c * q₃ ^ b →
              (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 ∨ x ^ 2 + x + 1 = P.p * q₃ := fun x hx hx3 hx_q3 hs_le c b hEq ↦ by
            rcases (by omega : c + b = 0 ∨ c + b = 1 ∨ c + b = 2 ∨ 3 ≤ c + b) with h0 | h1 | h2 | h3
            · exfalso; rw [show c = 0 by omega, show b = 0 by omega, pow_zero, pow_zero, mul_one] at hEq
              nlinarith [hx.two_le]
            · left
              have hx472 : (x : ℝ) ^ 472 < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := by
                rcases (by omega : (c = 1 ∧ b = 0) ∨ (c = 0 ∧ b = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [pow_one, pow_zero, mul_one] at hEq
                  have hx2 : (x : ℝ) ^ 2 < (P.p : ℝ) := by exact_mod_cast (by nlinarith [hEq] : x ^ 2 < P.p)
                  calc (x : ℝ) ^ 472 = ((x : ℝ) ^ 2) ^ 236 := by rw [← pow_mul]
                    _ < (P.p : ℝ) ^ 236 := pow_lt_pow_left₀ hx2 (by positivity) (by decide)
                    _ ≤ (P.p : ℝ) ^ 241 := pow_le_pow_right₀ hp1 (by decide)
                    _ < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 :=
                        lt_mul_of_one_lt_left (pow_pos hp_pos 241) (one_lt_pow₀ hK (by decide))
                · rw [pow_zero, pow_one, one_mul] at hEq
                  have hx2 : (x : ℝ) ^ 2 < (q₃ : ℝ) := by exact_mod_cast (by nlinarith [hEq] : x ^ 2 < q₃)
                  calc (x : ℝ) ^ 472 = ((x : ℝ) ^ 2) ^ 236 := by rw [← pow_mul]
                    _ < (q₃ : ℝ) ^ 236 := pow_lt_pow_left₀ hx2 (by positivity) (by decide)
                    _ < K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241 := hq3_236
              exact alpha5_s3_e3_two_elim_qi_lc53z hp1 (by exact_mod_cast hx.pos) hK_pos le_rfl hK
                (hmaster x hx.pos hs_le) (by decide) (by decide) (by decide) hx472
            · rcases (by omega : (c = 2 ∧ b = 0) ∨ (c = 0 ∧ b = 2) ∨ (c = 1 ∧ b = 1))
                with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact absurd ⟨P.p, by rw [hEq, pow_zero, mul_one, sq]⟩ (not_isSquare_phi3 hx.one_le)
              · exact absurd ⟨q₃, by rw [hEq, pow_zero, one_mul, sq]⟩ (not_isSquare_phi3 hx.one_le)
              · rw [pow_one, pow_one] at hEq; exact Or.inr hEq
            · left
              rcases lt_or_ge x P.p with hxp | hpx
              · exfalso
                have h3x : x ^ 3 ≤ x ^ 2 + x + 1 := by
                  rw [hEq]
                  calc x ^ 3 ≤ x ^ (c + b) := Nat.pow_le_pow_right hx.pos h3
                    _ = x ^ c * x ^ b := pow_add x c b
                    _ ≤ P.p ^ c * q₃ ^ b := Nat.mul_le_mul (Nat.pow_le_pow_left hxp.le c)
                        (Nat.pow_le_pow_left hx_q3.le b)
                nlinarith [hx3]
              · have hp3_lt : (P.p : ℝ) ^ 3 < 2 * (q₃ : ℝ) ^ 2 := by
                  have hnat : P.p ^ 3 < 2 * q₃ ^ 2 := by
                    calc P.p ^ 3 ≤ P.p ^ (c + b) := Nat.pow_le_pow_right P.hp_prime.pos h3
                      _ = P.p ^ c * P.p ^ b := pow_add P.p c b
                      _ ≤ P.p ^ c * q₃ ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hpx hx_q3.le) b)
                      _ = x ^ 2 + x + 1 := hEq.symm
                      _ < 2 * x ^ 2 := by nlinarith [hx.two_le]
                      _ < 2 * q₃ ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hx_q3 (by decide)) (by decide)
                  exact_mod_cast hnat
                have hp113 : (P.p : ℝ) ^ 113 < K (1 / 240) ^ 270 := by
                  refine lt_of_mul_lt_mul_right (a := (P.p : ℝ) ^ 241) ?_ (by positivity)
                  have h2_118 : (2 : ℝ) ^ 118 < K (1 / 240) ^ 30 :=
                    lt_trans (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide : 118 < 119)) h2K119
                  calc (P.p : ℝ) ^ 113 * (P.p : ℝ) ^ 241 = ((P.p : ℝ) ^ 3) ^ 118 := by rw [← pow_add, ← pow_mul]
                    _ < (2 * (q₃ : ℝ) ^ 2) ^ 118 := pow_lt_pow_left₀ hp3_lt (by positivity) (by decide)
                    _ = (2 : ℝ) ^ 118 * (q₃ : ℝ) ^ 236 := by rw [mul_pow, ← pow_mul]
                    _ < K (1 / 240) ^ 30 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) :=
                        mul_lt_mul'' h2_118 hq3_236 (by positivity) (by positivity)
                    _ = K (1 / 240) ^ 270 * (P.p : ℝ) ^ 241 := by rw [← mul_assoc, ← pow_add]
                exact p_pow5_lt_of_scaled_lc53z hp1 hK hp113 (by decide)
          rcases hpin q₁ hq1 hq1_ge3 (lt_trans h12 h23) hs_le_q1 _ _ hS1_eq with hbd | hEq1
          · exact hbd
          · rcases hpin q₂ hq2 (by omega) h23 hs_le_q2 _ _ hS2_eq with hbd | hEq2
            · exact hbd
            · exfalso; nlinarith [h12]
    · have hF3' := sigma_supp_three_lc53z P hq3 hq2 hq1 h23.ne' (lt_trans h12 h23).ne' h12.ne'
        (hd_pf.trans triple_perm_lc53z.2.2.2)
      exact hkill_not_div_S3 q₁ hq1 (lt_trans h12 h23) (hF3'.hR_nb hq2_S3)
  · exact hkill_not_div_S3 q₂ hq2 h23 (hF3.hR_nb hq1_S3)

private theorem alpha5_s3_e3_two_222_lc53z {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {C : ℝ} (hC_pos : 0 < C)
    (hC_tv : ∀ x g : ℕ, 2 ≤ x → 1 ≤ g → g ∣ (∑ j ∈ Finset.range (2 * 2 + 1), x ^ j) →
      (x : ℝ) ^ ((2 * (2 : ℕ) : ℝ) - 1 - 1 / 12) ≤
        C * (radical g : ℝ) * (radical ((∑ j ∈ Finset.range (2 * 2 + 1), x ^ j) / g + 1) : ℝ))
    {n q₁ q₂ q₃ : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (hq1_odd : Odd q₁) (hq2_odd : Odd q₂) (hq3_odd : Odd q₃)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hd_pf : P.index.primeFactors = {q₁, q₂, q₃})
    (hs_eq : P.s = q₁ * q₂ * q₃)
    (he1_2 : P.m.factorization q₁ = 2) (he2_2 : P.m.factorization q₂ = 2) (he3_2 : P.m.factorization q₃ = 2) :
    (P.p : ℝ) ^ 5 < (max (K (1 / 240)) (6 * C)) ^ 701 := by
  set M : ℝ := max (K (1 / 240)) (6 * C)
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hK_pos : 0 < K (1 / 240) := by linarith
  have hKM : K (1 / 240) ≤ M := le_max_left _ _
  have h6CM : 6 * C ≤ M := le_max_right _ _
  have hM : 1 < M := by linarith
  have hM_pos : 0 < M := by linarith
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq3_pos : (0 : ℝ) < (q₃ : ℝ) := by exact_mod_cast hq3.pos
  obtain ⟨hq3_236, hmaster⟩ := alpha5_s3_e3_two_master_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf he3_2
  have hs_le_q1 : P.s ≤ q₁ * q₃ ^ 2 := by
    rw [hs_eq]; calc q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
      _ ≤ q₁ * (q₃ * q₃) := Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_right q₃ h23.le)
      _ = q₁ * q₃ ^ 2 := by ring
  have hs_le_q2 : P.s ≤ q₂ * q₃ ^ 2 := by
    rw [hs_eq]; calc q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
      _ ≤ q₂ * (q₃ * q₃) := Nat.mul_le_mul_left q₂ (Nat.mul_le_mul_right q₃ (lt_trans h12 h23).le)
      _ = q₂ * q₃ ^ 2 := by ring
  have hs_le_q3 : P.s ≤ q₃ * q₃ ^ 2 := by
    rw [hs_eq]; calc q₁ * q₂ * q₃ = q₃ * (q₁ * q₂) := by ring
      _ ≤ q₃ * (q₃ * q₃) := Nat.mul_le_mul_left q₃ (Nat.mul_le_mul (lt_trans h12 h23).le h23.le)
      _ = q₃ * q₃ ^ 2 := by ring
  have hF1 := sigma_supp_three_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne hd_pf
  have hF2 := sigma_supp_three_lc53z P hq2 hq1 hq3 h12.ne' h23.ne (lt_trans h12 h23).ne
    (hd_pf.trans triple_perm_lc53z.1)
  have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
    (hd_pf.trans triple_perm_lc53z.2.1)
  -- Subcase 1: `¬ P.p ∣ σ 1 (q_a ^ 4)` for any `q_a ∈ {q₁, q₂, q₃}` (`EffectiveABC` alone).
  have hkill_c0 : ∀ qa qb qc : ℕ, qa.Prime → qb.Prime → qc.Prime →
      qb ≤ q₃ → qc ≤ q₃ → P.s ≤ qa * q₃ ^ 2 → P.m.factorization qa = 2 →
      (∀ t ∈ (σ 1 (qa ^ (2 * P.m.factorization qa))).primeFactors, t ∣ qb * qc) →
      (P.p : ℝ) ^ 5 < M ^ 701 := fun qa qb qc hqa hqb hqc hqb_le hqc_le hs_le hea2 hR ↦ by
    have h0 := sigma_even_abc_240_lc53 hABC hqa (by omega) (Nat.mul_pos hqb.pos hqc.pos) hR
    rw [hea2, show 480 * 2 - 242 = 718 by decide] at h0
    have hmul : (qb : ℝ) * (qc : ℝ) ≤ (q₃ : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast hqb_le) (by exact_mod_cast hqc_le) (by positivity) (by positivity)
    have hqa_bd : (qa : ℝ) ^ 84724 < M ^ 86160 * (P.p : ℝ) ^ 58081 := by
      have hK_bd : (qa : ℝ) ^ 84724 < K (1 / 240) ^ 86160 * (P.p : ℝ) ^ 58081 := by
        calc (qa : ℝ) ^ 84724 = ((qa : ℝ) ^ 718) ^ 118 := by rw [← pow_mul]
          _ < (K (1 / 240) ^ 240 * ((qb : ℝ) * (qc : ℝ)) ^ 241) ^ 118 :=
              pow_lt_pow_left₀ (by simpa only [Nat.cast_mul] using h0) (by positivity) (by decide)
          _ ≤ (K (1 / 240) ^ 240 * ((q₃ : ℝ) ^ 2) ^ 241) ^ 118 :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmul 241) (by positivity)) 118
          _ = K (1 / 240) ^ 28320 * ((q₃ : ℝ) ^ 236) ^ 241 := by ring
          _ < K (1 / 240) ^ 28320 * (K (1 / 240) ^ 240 * (P.p : ℝ) ^ 241) ^ 241 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_236 (by positivity) (by decide)) (by positivity)
          _ = K (1 / 240) ^ 86160 * (P.p : ℝ) ^ 58081 := by ring
      exact lt_of_lt_of_le hK_bd (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 86160) (by positivity))
    exact alpha5_s3_e3_two_elim_qi_lc53z hp1 (by exact_mod_cast hqa.pos) hK_pos hKM hM
      (hmaster qa hqa.pos hs_le) (by decide) (by decide) (by decide) hqa_bd
  by_cases hc1 : P.p ∣ σ 1 (q₁ ^ 4)
  · by_cases hc2 : P.p ∣ σ 1 (q₂ ^ 4)
    · by_cases hc3 : P.p ∣ σ 1 (q₃ ^ 4)
      · -- All `c_i ≥ 1` and `c₁ + c₂ + c₃ ≤ 5` ⇒ some `i ∈ {1, 2, 3}` has `c_i = 1`.
        have hsum_c : (σ 1 (q₁ ^ 4)).factorization P.p + (σ 1 (q₂ ^ 4)).factorization P.p +
            (σ 1 (q₃ ^ 4)).factorization P.p ≤ 5 := by
          have h := sigma_triple_factorization_sum_le_lc53z P hq1 hq2 hq3 h12.ne (lt_trans h12 h23).ne h23.ne (r := P.p)
          rwa [rhs_fac_p_lc53z P, hα5, he1_2, he2_2, he3_2] at h
        have hc1_1 : 1 ≤ (σ 1 (q₁ ^ 4)).factorization P.p :=
          (P.hp_prime.dvd_iff_one_le_factorization (sigma_pos_lc53z hq1 4).ne').mp hc1
        have hc2_1 : 1 ≤ (σ 1 (q₂ ^ 4)).factorization P.p :=
          (P.hp_prime.dvd_iff_one_le_factorization (sigma_pos_lc53z hq2 4).ne').mp hc2
        have hc3_1 : 1 ≤ (σ 1 (q₃ ^ 4)).factorization P.p :=
          (P.hp_prime.dvd_iff_one_le_factorization (sigma_pos_lc53z hq3 4).ne').mp hc3
        obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y, hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, _, hy_pos,
            hs₀_sf, _, _, _, _, hF0, hF1_p, _, _, hsBy2, hs_s2sB, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          alpha_five_exact_three_factorization n P hα5
        -- **PROBER GUARD #4**: exact `s₀ ∈ {1, 3}` (`hTV` at `e = 2, ε = 1/12`) vs `s₀ ∉ {1, 3}` (`U2d`).
        by_cases hs0_13 : s₀ = 1 ∨ s₀ = 3
        · -- Case A (`s₀ ∈ {1, 3}`): `rad(P.p + 1) ≤ 6 * y₀ < 6 * √(P.p)`; apply `hTV` to the `c_a = 1` prime.
          have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
          have hp1_eq : P.p + 1 = 2 * s₀ * y₀ ^ 2 := by
            have h2 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
            rw [← h2, hF0]; ring
          have hrad_p1 : radical (P.p + 1) ≤ 6 * y₀ := by
            have h1 : radical (P.p + 1) ≤ 2 * s₀ * y₀ :=
              rad_le_of_dvd_pow_lc53 (k := 2) (Nat.mul_pos (Nat.mul_pos (by decide) hs₀_pos) hy₀_pos)
                ⟨2 * s₀, by rw [hp1_eq]; ring⟩
            exact le_trans h1 (Nat.mul_le_mul_right y₀ (by omega))
          have hy0_sq : (y₀ : ℝ) ^ 2 < (P.p : ℝ) := by
            have hnat : y₀ ^ 2 < P.p := by
              have h1 : 2 * y₀ ^ 2 ≤ 2 * s₀ * y₀ ^ 2 :=
                Nat.mul_le_mul_right (y₀ ^ 2) (by omega)
              omega
            exact_mod_cast hnat
          have hkill_tv : ∀ qa qb qc : ℕ, qa.Prime → qb.Prime → qc.Prime →
              qb ≤ q₃ → qc ≤ q₃ → P.s ≤ qa * q₃ ^ 2 →
              P.p ∣ σ 1 (qa ^ 4) → (σ 1 (qa ^ 4)).factorization P.p = 1 →
              (∀ t ∈ (σ 1 (qa ^ 4)).primeFactors, t ∣ P.p * qb * qc) →
              (P.p : ℝ) ^ 5 < M ^ 701 := fun qa qb qc hqa hqb hqc hqb_le hqc_le hs_le hp_Sa hc_eq1 hR ↦ by
            set F := ∑ j ∈ Finset.range (2 * 2 + 1), qa ^ j
            have hF_eq : F = σ 1 (qa ^ 4) := (sigma_one_prime_pow hqa 4).symm
            set g := F / P.p
            have hpg : P.p * g = F := Nat.mul_div_cancel' (hF_eq ▸ hp_Sa)
            have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 ↦ by
              rw [h0, mul_zero] at hpg; exact (sigma_pos_lc53z hqa 4).ne' (hF_eq ▸ hpg.symm)
            have hg_dvd : g ∣ F := ⟨P.p, by rw [mul_comm, hpg]⟩
            have hFg : F / g = P.p := by rw [← hpg, Nat.mul_div_cancel _ hg_pos]
            have hnp_g : ¬ P.p ∣ g := fun hpg' ↦ by
              have hp2 : P.p ^ 2 ∣ σ 1 (qa ^ 4) := by
                rcases hpg' with ⟨t, ht⟩
                exact ⟨t, by rw [← hF_eq, ← hpg, ht]; ring⟩
              have hle2 := (P.hp_prime.pow_dvd_iff_le_factorization (sigma_pos_lc53z hqa 4).ne').mp hp2
              omega
            have hrad_g : radical g ≤ q₃ ^ 2 := by
              have h1 : radical g ≤ qb * qc :=
                radical_le_of_primeFactors_dvd (Nat.mul_pos hqb.pos hqc.pos) fun r hr ↦ by
                  have hrp := Nat.prime_of_mem_primeFactors hr
                  have hrg := Nat.dvd_of_mem_primeFactors hr
                  have hrF : r ∈ (σ 1 (qa ^ 4)).primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrg (hF_eq ▸ hg_dvd), (sigma_pos_lc53z hqa 4).ne'⟩
                  have hrd := hR r hrF
                  rw [mul_assoc] at hrd
                  exact (hrp.dvd_mul.mp hrd).resolve_left fun hrp' ↦
                    hnp_g (((Nat.prime_dvd_prime_iff_eq hrp P.hp_prime).mp hrp') ▸ hrg)
              exact le_trans h1 (by rw [sq]; exact Nat.mul_le_mul hqb_le hqc_le)
            have htv := hC_tv qa g hqa.two_le hg_pos hg_dvd
            rw [hFg, show (2 * (2 : ℕ) : ℝ) - 1 - 1 / 12 = (35 : ℝ) / 12 by norm_num] at htv
            have hstep : (qa : ℝ) ^ ((35 : ℝ) / 12) ≤ M * (q₃ : ℝ) ^ 2 * (y₀ : ℝ) := by
              calc (qa : ℝ) ^ ((35 : ℝ) / 12)
                  ≤ C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) := htv
                _ ≤ C * ((q₃ : ℝ) ^ 2) * (6 * (y₀ : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hrad_g) hC_pos.le)
                      (by exact_mod_cast hrad_p1) (by positivity) (by positivity)
                _ = (6 * C) * (q₃ : ℝ) ^ 2 * (y₀ : ℝ) := by ring
                _ ≤ M * (q₃ : ℝ) ^ 2 * (y₀ : ℝ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6CM (by positivity)) (by positivity)
            have hpow12 := pow_le_pow_left₀ (by positivity) hstep 12
            rw [← Real.rpow_natCast ((qa : ℝ) ^ ((35 : ℝ) / 12)) 12,
              ← Real.rpow_mul (Nat.cast_nonneg qa),
              show ((35 : ℝ) / 12) * ((12 : ℕ) : ℝ) = ((35 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast] at hpow12
            have hqa_35 : (qa : ℝ) ^ 35 < M ^ 12 * (q₃ : ℝ) ^ 24 * (P.p : ℝ) ^ 6 := by
              calc (qa : ℝ) ^ 35 ≤ (M * (q₃ : ℝ) ^ 2 * (y₀ : ℝ)) ^ 12 := hpow12
                _ = M ^ 12 * (q₃ : ℝ) ^ 24 * ((y₀ : ℝ) ^ 2) ^ 6 := by ring
                _ < M ^ 12 * (q₃ : ℝ) ^ 24 * (P.p : ℝ) ^ 6 :=
                    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hy0_sq (by positivity) (by decide)) (by positivity)
            have hq3_236M : (q₃ : ℝ) ^ 236 < M ^ 240 * (P.p : ℝ) ^ 241 :=
              lt_of_lt_of_le hq3_236 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hKM 240) (by positivity))
            have hqa_2065 : (qa : ℝ) ^ 2065 < M ^ 2148 * (P.p : ℝ) ^ 1800 := by
              calc (qa : ℝ) ^ 2065 = ((qa : ℝ) ^ 35) ^ 59 := by rw [← pow_mul]
                _ < (M ^ 12 * (q₃ : ℝ) ^ 24 * (P.p : ℝ) ^ 6) ^ 59 :=
                    pow_lt_pow_left₀ hqa_35 (by positivity) (by decide)
                _ = M ^ 708 * (P.p : ℝ) ^ 354 * ((q₃ : ℝ) ^ 236) ^ 6 := by ring
                _ < M ^ 708 * (P.p : ℝ) ^ 354 * (M ^ 240 * (P.p : ℝ) ^ 241) ^ 6 :=
                    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_236M (by positivity) (by decide)) (by positivity)
                _ = M ^ 2148 * (P.p : ℝ) ^ 1800 := by ring
            exact alpha5_s3_e3_two_elim_qi_lc53z hp1 (by exact_mod_cast hqa.pos) hK_pos hKM hM
              (hmaster qa hqa.pos hs_le) (by decide) (by decide) (by decide) hqa_2065
          rcases (by omega : (σ 1 (q₁ ^ 4)).factorization P.p = 1 ∨
              (σ 1 (q₂ ^ 4)).factorization P.p = 1 ∨ (σ 1 (q₃ ^ 4)).factorization P.p = 1)
            with h1 | h2 | h3
          · exact hkill_tv q₁ q₂ q₃ hq1 hq2 hq3 h23.le le_rfl hs_le_q1 hc1 h1
              (by simpa only [he1_2] using hF1.hR_all)
          · exact hkill_tv q₂ q₁ q₃ hq2 hq1 hq3 (lt_trans h12 h23).le le_rfl hs_le_q2 hc2 h2
              (by simpa only [he2_2] using hF2.hR_all)
          · exact hkill_tv q₃ q₁ q₂ hq3 hq1 hq2 (lt_trans h12 h23).le h23.le hs_le_q3 hc3 h3
              (by simpa only [he3_2] using hF3.hR_all)
        · -- Case B (`s₀ ∉ {1, 3}`): some prime `qa ≥ 5` divides `s₀ ∩ P.s`, killed via `half_add_one_e2_cap_u2d`!
          have hs0_odd : Odd s₀ := by
            have hhalf_odd : Odd ((P.p + 1) / 2) := by
              rw [Nat.odd_iff]; have := P.hp4; omega
            exact odd_of_dvd_odd_lc53z hhalf_odd ⟨y₀ ^ 2, hF0⟩
          have h2_ns0 : ¬ 2 ∣ s₀ := fun h2 ↦ (Nat.not_even_iff_odd.mpr hs0_odd) (even_iff_two_dvd.mpr h2)
          have hex_qa : ∃ qa : ℕ, qa.Prime ∧ 5 ≤ qa ∧ qa ∣ s₀ := by
            by_contra hall; push Not at hall
            have hsub : s₀.primeFactors ⊆ {3} := fun r hr ↦ by
              have hrp := Nat.prime_of_mem_primeFactors hr
              have hrd := Nat.dvd_of_mem_primeFactors hr
              have hr5 : r < 5 := by by_contra hge; exact hall r hrp (by omega) hrd
              have hr2 : r ≠ 2 := fun h2 ↦ h2_ns0 (h2 ▸ hrd)
              have hr4 : r ≠ 4 := fun h4 ↦ by rw [h4] at hrp; exact absurd hrp (by decide)
              have hr_ge2 := hrp.two_le
              have hr3 : r = 3 := by omega
              exact Finset.mem_singleton.mpr hr3
            have hdvd3 : s₀ ∣ 3 := by
              rw [← Nat.prod_primeFactors_of_squarefree hs₀_sf]
              by_cases h3m : 3 ∈ s₀.primeFactors
              · have heq : s₀.primeFactors = {3} :=
                  Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h3m)
                rw [heq, Finset.prod_singleton]
              · have heq : s₀.primeFactors = ∅ :=
                  Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦
                    h3m ((Finset.mem_singleton.mp (hsub hr)) ▸ hr)
                rw [heq, Finset.prod_empty]; exact one_dvd 3
            have hle3 := Nat.le_of_dvd (by decide : 0 < 3) hdvd3
            have hne2 : s₀ ≠ 2 := fun h2 ↦ h2_ns0 (h2 ▸ dvd_rfl)
            exact hs0_13 (by omega)
          obtain ⟨qa, hqa, hqa5, hqa_s0⟩ := hex_qa
          have hqa_ns1 : ¬ qa ∣ s₁ := fun hqa_s1 ↦ by
            have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
            have hqa_p1 : qa ∣ P.p + 1 := by
              have h2 : 2 * (s₀ * y₀ ^ 2) = P.p + 1 := by rw [← hF0]; have := P.hp4; omega
              exact h2 ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqa_s0 (y₀ ^ 2)) 2
            have hqa_q1 : qa ∣ P.p ^ 2 - P.p + 1 := dvd_trans hqa_s1 ⟨z₁ ^ 2, hF1_p⟩
            have hid : (P.p + 1) * (P.p - 2) + 3 = P.p ^ 2 - P.p + 1 := by
              zify [show 2 ≤ P.p by omega, show P.p ≤ P.p ^ 2 by nlinarith]; ring
            have h3 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hqa_p1 (P.p - 2))).mp (hid.symm ▸ hqa_q1)
            have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
          have hqa_s : qa ∣ P.s := by
            have hfac_eq := congrArg (fun t ↦ t.factorization qa) hsBy2
            rw [Nat.factorization_mul hsB_pos.ne' (pow_ne_zero 2 hy_pos.ne'), add_apply,
              Nat.factorization_mul (Nat.mul_pos hs₀_pos hs₁_pos).ne' (pow_ne_zero 2 (Nat.mul_pos hy₀_pos hz₁_pos).ne'),
              add_apply, Nat.factorization_mul hs₀_pos.ne' hs₁_pos.ne', add_apply,
              Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hqa_ns1, add_zero] at hfac_eq
            have hs0_f1 : s₀.factorization qa = 1 := by
              have hge1 := (hqa.dvd_iff_one_le_factorization hs₀_pos.ne').mp hqa_s0
              have hle1 : s₀.factorization qa ≤ 1 := by
                by_contra h
                exact hqa.not_isUnit (hs₀_sf qa (by
                  rw [← sq]; exact (hqa.pow_dvd_iff_le_factorization hs₀_pos.ne').mpr (by omega)))
              omega
            have hsB_f1 : 1 ≤ sB.factorization qa := by omega
            have hqa_sB : qa ∣ sB := (hqa.dvd_iff_one_le_factorization hsB_pos.ne').mpr hsB_f1
            exact hs_s2sB ▸ dvd_mul_of_dvd_right hqa_sB s₂
          have hqa_half : qa ∣ (P.p + 1) / 2 := hF0 ▸ dvd_mul_of_dvd_left hqa_s0 (y₀ ^ 2)
          have hkill_u2d : ∀ r : ℕ, r.Prime → Odd r → P.s ≤ r * q₃ ^ 2 →
              r ∣ (P.p + 1) / 2 → P.p ∣ σ 1 (r ^ 4) → (P.p : ℝ) ^ 5 < M ^ 701 :=
            fun r hr hr_odd hs_le hr_half hp_Sr ↦ by
              have hnat := half_add_one_e2_cap_u2d P.hp_prime P.hp4 hr hr_odd hr_half hp_Sr
              have hr3 : (r : ℝ) ^ 3 < M ^ 1 * (P.p : ℝ) ^ 2 := by
                have h4M : (4 : ℝ) < M := by linarith
                rw [pow_one]
                calc (r : ℝ) ^ 3 < 4 * (P.p : ℝ) ^ 2 := by exact_mod_cast hnat
                  _ < M * (P.p : ℝ) ^ 2 := mul_lt_mul_of_pos_right h4M (pow_pos hp_pos 2)
              exact alpha5_s3_e3_two_elim_qi_lc53z hp1 (by exact_mod_cast hr.pos) hK_pos hKM hM
                (hmaster r hr.pos hs_le) (by decide) (by decide) (by decide) hr3
          rw [hs_eq] at hqa_s
          rcases hqa.dvd_mul.mp hqa_s with h12d | h3d
          · rcases hqa.dvd_mul.mp h12d with h1d | h2d
            · rw [(Nat.prime_dvd_prime_iff_eq hqa hq1).mp h1d] at hqa_half
              exact hkill_u2d q₁ hq1 hq1_odd hs_le_q1 hqa_half hc1
            · rw [(Nat.prime_dvd_prime_iff_eq hqa hq2).mp h2d] at hqa_half
              exact hkill_u2d q₂ hq2 hq2_odd hs_le_q2 hqa_half hc2
          · rw [(Nat.prime_dvd_prime_iff_eq hqa hq3).mp h3d] at hqa_half
            exact hkill_u2d q₃ hq3 hq3_odd hs_le_q3 hqa_half hc3
      · exact hkill_c0 q₃ q₁ q₂ hq3 hq1 hq2 (lt_trans h12 h23).le h23.le hs_le_q3 he3_2
          (hF3.hR_np (by rwa [he3_2]))
    · exact hkill_c0 q₂ q₁ q₃ hq2 hq1 hq3 (lt_trans h12 h23).le le_rfl hs_le_q2 he2_2
        (hF2.hR_np (by rwa [he2_2]))
  · exact hkill_c0 q₁ q₂ q₃ hq1 hq2 hq3 h23.le le_rfl hs_le_q1 he1_2
      (hF1.hR_np (by rwa [he1_2]))

/-- **[Block 3 — Master Closure of `P.α = 5, ω(P.s) = 3, 2 ≤ e₃` under `EffectiveABC + hTV`]**
(0 `Poly`, 0 `JRB`, anti-`IMP-12`):
Every odd perfect number with `P.α = 5`, `P.p ^ P.α < P.m`, `P.index.primeFactors = {q₁, q₂, q₃}`
(`q₁ < q₂ < q₃`), `omega P.s = 3`, and `2 ≤ P.m.factorization q₃` is effectively bounded
`n < B(K, C)` via `N = 240` *abc* + Prober Guard #4 (`s₀ ∈ {1, 3}` via `hTV` at `e = 2, ε = 1/12`
vs `s₀ ∉ {1, 3}` via `half_add_one_e2_cap_u2d`). -/
theorem lock_c_alpha_five_omega_s_three_e3_ge_two_closed_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ : ℕ),
      P.α = 5 → P.p ^ P.α < P.m →
      q₁ < q₂ → q₂ < q₃ → P.index.primeFactors = {q₁, q₂, q₃} →
      omega P.s = 3 → 2 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨C, hC_pos, hC_tv⟩ := hTV 2 (by decide) (1 / 12 : ℝ) (by norm_num)
  set M : ℝ := max (K (1 / 240)) (6 * C)
  set X : ℕ := Nat.ceil (M ^ 701)
  have h19 := nineteen_lt_K_240_lc53 hABC
  have hKM : K (1 / 240) ≤ M := le_max_left _ _
  have hM : 1 < M := by linarith
  refine ⟨2 ^ (4 ^ (1 + 3 + Nat.log 9 X)), fun n hodd hperf P q₁ q₂ q₃ hα5 _hp_lt h12 h23 hd_pf hωs3 he3_2 ↦ ?_⟩
  obtain ⟨hq1, hq2, hq3, hq1_odd, hq2_odd, hq3_odd, hq1_3, hω3⟩ := sorted_primes_props_lc53z hodd P h12 h23 hd_pf
  obtain ⟨hs_eq, hq1_s, hq2_s, _⟩ := omega_s_three_eq_prod_lc53z P h12 h23 hd_pf hωs3
  have hM_bound : (P.p : ℝ) ^ 5 < M ^ 701 := by
    have hlift : (P.p : ℝ) ^ 5 < K (1 / 240) ^ 200 → (P.p : ℝ) ^ 5 < M ^ 701 := fun h ↦
      lt_of_lt_of_le (lt_of_lt_of_le h (pow_le_pow_left₀ (by linarith) hKM 200))
        (pow_le_pow_right₀ hM.le (by decide : 200 ≤ 701))
    rcases (by omega : 3 ≤ P.m.factorization q₃ ∨ P.m.factorization q₃ = 2) with he3_3 | he3_eq2
    · exact hlift (alpha5_s3_e3_ge3_lc53z hABC P hα5 hq1 hq2 hq3 h12 h23 hd_pf hs_eq he3_3)
    · by_cases h22 : P.m.factorization q₁ = 2 ∧ P.m.factorization q₂ = 2
      · exact alpha5_s3_e3_two_222_lc53z hABC hC_pos hC_tv P hα5 hq1 hq2 hq3 hq1_odd hq2_odd hq3_odd
          h12 h23 hd_pf hs_eq h22.1 h22.2 he3_eq2
      · exact hlift (alpha5_s3_e3_two_non222_lc53z hABC P hα5 hq1 hq2 hq3 hq1_3 h12 h23 hd_pf
          hs_eq hq1_s hq2_s he3_eq2 h22)
  have hX : P.p ^ P.α < X := by
    rw [hα5]
    have hr : ((P.p ^ 5 : ℕ) : ℝ) < (X : ℝ) := by
      rw [Nat.cast_pow]; exact lt_of_lt_of_le hM_bound (Nat.le_ceil _)
    exact_mod_cast hr
  exact ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2 3 X (le_of_eq hω3) hX).2

/-! ### Block 4 — Capstone Master Theorems (`∀ α ≥ 1`, `ω(d) ≤ 3`), All-3 Flat-Lock Upgrades & Anti-Spoof -/

/-- **[Block 4 — Master Total Closure of `5 ≤ P.α ∧ P.p ^ P.α < P.m ∧ ω(P.index) ≤ 3`]**
(ZERO `Poly`, ZERO `JRB`, anti-`IMP-12`):
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` ALONE, there exists `B : ℕ`
such that EVERY odd perfect number with `5 ≤ P.α`, `P.p ^ P.α < P.m`, and `omega P.index ≤ 3`
satisfies `n < B`. -/
theorem lock_c_alpha_ge_five_omega_three_total_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → omega P.index ≤ 3 → n < B := by
  obtain ⟨B_le2, hB_le2⟩ := lock_c_alpha_ge_five_omega_le_two_closed_of_effective_abc K hABC
  obtain ⟨B_ge9, hB_ge9⟩ := lock_c_alpha_ge_nine_omega_three_closed_of_effective_abc K hABC
  obtain ⟨B_s2, hB_s2⟩ := lock_c_alpha_five_omega_s_two_omega3_closed_of_effective_abc K hABC
  obtain ⟨B_s3_1, hB_s3_1⟩ := lock_c_alpha_five_omega_s_three_e3_one_closed_of_effective_abc K hABC
  obtain ⟨B_s3_2, hB_s3_2⟩ := lock_c_alpha_five_omega_s_three_e3_ge_two_closed_of_hirzebruch_vojta K hABC hTV
  let B : ℕ := max (max B_le2 B_ge9) (max B_s2 (max B_s3_1 B_s3_2))
  refine ⟨B, fun n hodd hperf P hα5 hp_lt hωle3 ↦ ?_⟩
  rcases (by omega : omega P.index ≤ 2 ∨ omega P.index = 3) with hω2 | hω3
  · exact lt_of_lt_of_le (hB_le2 n hodd hperf P hα5 hp_lt hω2) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rcases (by have := P.hα4; omega : P.α = 5 ∨ 9 ≤ P.α) with hα5_eq | hα9
    · have hωs_le : omega P.s ≤ 3 := by
        have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
        have hsub : P.s.primeFactors ⊆ P.index.primeFactors := Nat.primeFactors_mono ⟨P.u ^ 2, rfl⟩ hd_pos.ne'
        unfold omega at hω3 ⊢; exact le_trans (Finset.card_le_card hsub) (le_of_eq hω3)
      have hωs_ge2 : 2 ≤ omega P.s := by
        obtain ⟨_, _, s₂, sB, _, _, _, _, _, _, hs₂_pos, hsB_pos, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, hs_eq, _, _, hs₂_3, _, _, _, _, hsB_7, _, _, _, _, _⟩ :=
          alpha_five_exact_three_factorization n P hα5_eq
        have hcop_2B : Nat.Coprime s₂ sB := Nat.coprime_iff_gcd_eq_one.mpr <|
          Nat.isUnit_iff.mp <| P.hs_squarefree (Nat.gcd s₂ sB) <| by
            rw [hs_eq]; exact mul_dvd_mul (Nat.gcd_dvd_left s₂ sB) (Nat.gcd_dvd_right s₂ sB)
        have h1 : 1 ≤ omega s₂ := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        have h2 : 1 ≤ omega sB := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        have hsum : omega P.s = omega s₂ + omega sB := by
          unfold omega
          rw [hs_eq, Nat.primeFactors_mul hs₂_pos.ne' hsB_pos.ne',
            Finset.card_union_of_disjoint hcop_2B.disjoint_primeFactors]
        omega
      rcases (by omega : omega P.s = 2 ∨ omega P.s = 3) with hωs2 | hωs3
      · exact lt_of_lt_of_le (hB_s2 n hodd hperf P hα5_eq hp_lt hω3 hωs2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · obtain ⟨q₁, q₂, q₃, hq1, hq2, hq3, _, _, _, _, h12, h23, hd_pf⟩ := omega_three_sorted_primes_lc53z hodd P hω3
        have hF3 := sigma_supp_three_lc53z P hq3 hq1 hq2 (lt_trans h12 h23).ne' h23.ne' h12.ne
          (hd_pf.trans triple_perm_lc53z.2.1)
        rcases (by have := hF3.he1; omega : P.m.factorization q₃ = 1 ∨ 2 ≤ P.m.factorization q₃) with he3_1 | he3_2
        · exact lt_of_lt_of_le (hB_s3_1 n hodd hperf P q₁ q₂ q₃ hα5_eq hp_lt h12 h23 hd_pf hωs3 he3_1)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · exact lt_of_lt_of_le (hB_s3_2 n hodd hperf P q₁ q₂ q₃ hα5_eq hp_lt h12 h23 hd_pf hωs3 he3_2)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact lt_of_lt_of_le (hB_ge9 n hodd hperf P hα9 hp_lt hω3) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- **[Block 4 — CROWN JEWEL OF LOCK C: 100.00% Closure of `ω(P.index) ≤ 3` for ALL `P.α ≥ 1` &
Simultaneous Upgrade of ALL THREE Lock C Flat Locks to `4 ≤ omega P.index`]**
(ZERO `Poly`, ZERO `JRB`, anti-`IMP-12`):
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` ALONE, there exists a
single uniform threshold `B : ℕ` (depending only on `K` and `hTV`) such that:
1. EVERY odd perfect number with `P.p ^ P.α < P.m` and `omega P.index ≤ 3` (for ANY `P.α ≥ 1`)
   satisfies `n < B`;
2. Above `B`, EVERY survivor of `ResLockCAlphaGe5` satisfies `4 ≤ omega P.index`;
3. Above `B`, EVERY survivor of `ResLockCOmegaGe3G1` satisfies `4 ≤ omega P.index`;
4. Above `B`, EVERY survivor of `ResLockCOmegaGe3GGt1` satisfies `4 ≤ omega P.index`. -/
theorem lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ,
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.p ^ P.α < P.m → omega P.index ≤ 3 → n < B) ∧
      (∀ (a b R K_d S n : ℕ), B ≤ n → Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n), ResLockCAlphaGe5 a b R K_d S n P → 4 ≤ omega P.index) ∧
      (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (q₀ : ℕ), ResLockCOmegaGe3G1 R K_d M n P q₀ → 4 ≤ omega P.index) ∧
      (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (q₀ : ℕ), ResLockCOmegaGe3GGt1 R K_d M n P q₀ → 4 ≤ omega P.index) := by
  obtain ⟨B₁, hB₁, _, _⟩ := lock_c_omega_le_three_total_zero_poly_of_hirzebruch_vojta K hABC hTV 0 0 0
  obtain ⟨B₅, hB₅⟩ := lock_c_alpha_ge_five_omega_three_total_zero_poly_of_hirzebruch_vojta K hABC hTV
  let B : ℕ := max B₁ B₅
  have hall : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → omega P.index ≤ 3 → n < B := fun n hodd hperf P hp_lt hω3 ↦ by
    rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
    · exact lt_of_lt_of_le (hB₁ n hodd hperf P hα1 hω3) (le_max_left B₁ B₅)
    · exact lt_of_lt_of_le (hB₅ n hodd hperf P hα5 hp_lt hω3) (le_max_right B₁ B₅)
  refine ⟨B, hall, ?_, ?_, ?_⟩
  · intro a b R K_d S n hBn hodd hperf P hC
    by_contra hlt4
    have := hall n hodd hperf P hC.hp_lt (by omega); omega
  · intro R K_d M n hBn hodd hperf P q₀ hC
    by_contra hlt4
    have hp_lt : P.p ^ P.α < P.m := by rw [hC.hα1, pow_one]; exact hC.hp_lt
    have := hall n hodd hperf P hp_lt (by omega); omega
  · intro R K_d M n hBn hodd hperf P q₀ hC
    by_contra hlt4
    have hp_lt : P.p ^ P.α < P.m := by rw [hC.hα1, pow_one]; exact hC.hp_lt
    have := hall n hodd hperf P hp_lt (by omega); omega

/-- **[Block 4 — Certified Anti-Spoof & Margin Filter (`100% ℕ/ℤ`)]**:
Certifies Descartes' spoof (`198585576189 = 22021 * 3003 ^ 2`, `omega 819 = 3`, `¬ Nat.Prime 22021`,
`¬ Nat.Perfect 198585576189`), Voight's negative spoof (`-127 + 1 < 0`), `¬ IsSquare (q ^ 2 + q + 1)`
for all `1 ≤ q`, and the exact positive `N = 240` / `hTV` (`e = 2, ε = 1/12`) / `U2d` margins. -/
theorem descartes_and_voight_alpha_ge5_omega3_total_filter :
    let N := (spoofValue descartesSpoof).natAbs
    IsSpoofPerfect descartesSpoof ∧
    N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ omega 819 = 3 ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    (∀ q : ℕ, 1 ≤ q → ¬ IsSquare (q ^ 2 + q + 1)) ∧
    711 * 236 - 482 * 241 = 51634 ∧
    711 * 477 - 241 * 723 = 164904 ∧
    711 * 716 - 241 * 723 = 334833 ∧
    25817 * 2065 - 1800 * 28438 = 2123705 ∧
    5 * (114480 * 2065 + 28438 * 2148) < 701 * 2123705 ∧
    25817 * 3 - 2 * 28438 = 20575 ∧
    2121 * 956 - 1205 * 1446 = 285246 := by
  have hE := descartes_and_voight_alpha_ge5_omega3_engine_filter
  have hD := descartesSpoof_lockC_alpha_ge5_omega2_filter
  dsimp only at hE hD ⊢
  refine ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hD.2.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1,
    fun q hq ↦ not_isSquare_phi3 hq, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end Strategy.Proofs
