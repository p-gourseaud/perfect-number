module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.ResidualLocksTight
import Assumptions.Proofs.Nielsen
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockCAlphaOneStrata
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaFourG1AndE0FourZeroPoly
import Strategy.Proofs.LockCOmegaFourZeroPolyHirzebruch
import Strategy.Proofs.LockCOmegaThreeTotalZeroPolyClosure
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C — General-`k` Nuclear Single-Unbounded-Exponent Theorem & Complete `ω(d) = 4` Zero-`Poly` Sweep

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global instances [`IMP-06`], strictly anti-`IMP-12`, zero warnings):

1. **Block 1 (`EffectiveABC` ALONE — General-`k` Nuclear Single-Unbounded-Exponent Engine)**:
   - `lock_c_general_k_bounded_non_star_index_sum_closed_of_abc`: for ALL `k S_idx : ℕ`, if
     `omega P.index ≤ k`, `q_star ∈ P.index.primeFactors`, and
     `∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r ≤ S_idx`, then `n < B`.
   - `lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc`: corollary for
     `∀ r ∈ P.index.primeFactors.erase q_star, P.m.factorization r ≤ E_top`.
   - `lock_c_general_k_two_unbounded_exps_forced_of_abc`: dual forcing TWO distinct primes in
     `P.index.primeFactors` with `E < P.m.factorization` for every `2 ≤ k, E : ℕ`.
2. **Block 2 (TWO All-`k` [`4 ≤ k`] Parametric Upgrades at `q₀ = q_max`)**:
   - `lock_c_parametric_k_qmax_g1_k_closed_of_effective_abc` (`EffectiveABC` ALONE): upgrades
     `k + 2 ≤ 2 * e₀` → `k ≤ 2 * e₀` at `g = 1, q₀ = q_max`.
   - `lock_c_parametric_k_qmax_3k_sub_6_zero_poly_of_hirzebruch_vojta` (`EffectiveABC + hTV`, ALL `g ≥ 1`):
     upgrades `3 * k ≤ 2 * e₀` → `3 * k - 6 ≤ 2 * e₀` at `q₀ = q_max`.
3. **Block 3 (Complete `ω(d) = 4` Nuclear Sweep across ALL 4 Generator Positions)**:
   - `lock_c_omega_four_all_g_q1_q2_e3_ge2_closed_of_effective_abc` (`EffectiveABC` ALONE, ALL `g ≥ 1`).
   - `lock_c_omega_four_all_g_q3_e3_ge3_closed_zero_poly` (`EffectiveABC + hTV`, ALL `g ≥ 1`).
   - `lock_c_omega_four_all_g_q4_e4_two_e3_ge2_closed_zero_poly` (`EffectiveABC + hTV`, ALL `g ≥ 1`).
   - `lock_c_omega_four_g1_q3_e3_ge2_closed_of_effective_abc` (`EffectiveABC` ALONE).
4. **Block 4 (Two Capstone Syntheses + Anti-Spoof & Exact `ℕ` Margin Filter)**:
   - `lock_c_omega_four_g1_nuclear_master_of_effective_abc` (`EffectiveABC` ALONE).
   - `lock_c_omega_four_all_g_nuclear_master_zero_poly` (`EffectiveABC + hTV`, ALL `g ≥ 1`).
   - `descartes_and_voight_omega4_nuclear_closure_filter`: anti-spoof (`descartesSpoof`, Voight `-127`,
     `819 = 3^2 * 7 * 13`, `σ 1 (3^4) = 11^2`) + pure-`ℕ` margin certificates for BOTH all-`k`
     upgrades and ALL 7 LP weight vectors.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Factorization, `abc`, `HV` & Ordered LP Helpers (`_lc4n`) -/

private theorem m_pos_lc4n {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc4n {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_lc4n (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc4n {a M : ℕ} (hM : 0 < M)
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

private theorem odd_of_dvd_odd_lc4n {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_ge3_of_mem_m_lc4n {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hqo : Odd q := odd_of_dvd_odd_lc4n hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_n)
  have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega

private theorem prime_mem_m_of_mem_index_lc4n {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc4n P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc4n P).ne').mp hqm⟩

private theorem q0_mem_index_pf_lc4n {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_lc4n P).ne'⟩

private theorem sigma_prime_pow_dvd_index_of_ne_lc4n
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q (prime_mem_m_of_mem_index_lc4n P hq_d).1 hne

private theorem sigma_prime_pow_pos_lc4n {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc4n {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_even_strictMono_base_lc4n {x y e : ℕ} (he : 1 ≤ e)
    (hx : x.Prime) (hy : y.Prime) (hlt : x < y) :
    σ 1 (x ^ (2 * e)) < σ 1 (y ^ (2 * e)) := by
  rw [sigma_one_prime_pow hx, sigma_one_prime_pow hy]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  exact ⟨2 * e, Finset.mem_range.mpr (by omega), Nat.pow_lt_pow_left hlt (by omega)⟩

private theorem real_le_pow_lc4n {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private def nielBound_lc4n (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_lc4n {a b : ℕ} (h : a ≤ b) :
    nielBound_lc4n a ≤ nielBound_lc4n b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem factorization_finset_prod_lc4n {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ S, 0 < f i) :
    (∏ i ∈ S, f i).factorization p = ∑ i ∈ S, (f i).factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.factorization_mul hfa.ne' hfs.ne', add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem eq_prime_pow_of_only_prime_dvd_lc4n {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hsupp : ∀ r, r.Prime → r ∣ m → r = q) :
    m = q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (pow_pos hq.pos _).ne' fun r ↦ ?_
  rw [hq.factorization_pow, Finsupp.single_apply]
  split_ifs with hrq
  · subst hrq; rfl
  · by_contra hne0
    have hr_mem : r ∈ m.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
    have hr_eq := hsupp r (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
    subst hr_eq; exact hrq rfl

private theorem card_W_star_le_lc4n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {W₀ : Finset ℕ} {e_fn : ℕ → ℕ} {q₁ Q₀ : ℕ} (hq₁_p : q₁.Prime)
    (hQ₀ : max (2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1)
      ((4 * max 1 (K (1 / 12))) ^ 144) < (Q₀ : ℝ))
    (hspec : ∀ w ∈ W₀, w.Prime ∧ 3 ≤ w ∧ 1 ≤ e_fn w ∧
      ∃ β : ℕ, 1 ≤ β ∧ σ 1 (w ^ (2 * e_fn w)) = q₁ ^ β) :
    W₀.card ≤ max 2 Q₀ := by
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  have hK12_le : K (1 / 12) ≤ max 1 (K (1 / 12)) := le_max_right _ _
  by_cases hq1_ge : Q₀ ≤ q₁
  · have hσ_eq_q1 : ∀ w ∈ W₀, σ 1 (w ^ (2 * e_fn w)) = q₁ := fun w hw ↦ by
      obtain ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσw_eq⟩ := hspec w hw
      by_cases hβ2 : 2 ≤ β
      · exfalso
        have hq1_bd := (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hw_p hw_ge3 hq₁_p
          hew_pos hβ2 hσw_eq).2
        have hq1_lt : q₁ < Q₀ :=
          Nat.cast_lt.mp (lt_trans hq1_bd (lt_of_le_of_lt (le_max_left _ _) hQ₀))
        omega
      · have hβ_eq1 : β = 1 := by omega
        rwa [hβ_eq1, pow_one] at hσw_eq
    have hW₀_sub : W₀ ⊆ W₀.filter (fun w ↦ e_fn w = 1) ∪ W₀.filter (fun w ↦ 2 ≤ e_fn w) := by
      intro w hw
      have hew := (hspec w hw).2.2.1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : e_fn w = 1
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, by omega⟩
    have hcard1 : (W₀.filter (fun w ↦ e_fn w = 1)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hx0, hex1⟩
      rcases Finset.mem_filter.mp hy with ⟨hy0, hey1⟩
      have hxp := (hspec x hx0).1
      have hyp := (hspec y hy0).1
      have hσx : x ^ 2 + x + 1 = q₁ := by
        have h := hσ_eq_q1 x hx0
        rw [hex1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hxp] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        linarith
      have hσy : y ^ 2 + y + 1 = q₁ := by
        have h := hσ_eq_q1 y hy0
        rw [hey1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hyp] at h
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
        linarith
      nlinarith
    have hcard2 : (W₀.filter (fun w ↦ 2 ≤ e_fn w)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hx0, hex2⟩
      rcases Finset.mem_filter.mp hy with ⟨hy0, hey2⟩
      obtain ⟨hxp, hx3, _, _⟩ := hspec x hx0
      obtain ⟨hyp, hy3, _, _⟩ := hspec y hy0
      have hσx := hσ_eq_q1 x hx0
      have hσy := hσ_eq_q1 y hy0
      by_contra hxy_ne
      rcases lt_trichotomy (e_fn x) (e_fn y) with hlt | heq | hgt
      · have hbd := (goormaghtigh_even_ge2_abc12 K hABC hxp hyp hx3 hy3 hex2 hlt hσx hσy).2
        have hq1_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 35 :=
          real_le_pow_lc4n (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
        have hM12_bd : (4 * K (1 / 12)) ^ 144 ≤ (4 * max 1 (K (1 / 12))) ^ 144 := by gcongr
        have : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hq1_le (lt_of_lt_of_le hbd hM12_bd))
          (lt_of_le_of_lt (le_max_right _ _) hQ₀))
        omega
      · rw [heq] at hσx
        rcases lt_or_gt_of_ne hxy_ne with h1 | h1
        · have := sigma_even_strictMono_base_lc4n (by omega) hxp hyp h1; omega
        · have := sigma_even_strictMono_base_lc4n (by omega) hyp hxp h1; omega
      · have hbd := (goormaghtigh_even_ge2_abc12 K hABC hyp hxp hy3 hx3 hey2 hgt hσy hσx).2
        have hq1_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 35 :=
          real_le_pow_lc4n (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
        have hM12_bd : (4 * K (1 / 12)) ^ 144 ≤ (4 * max 1 (K (1 / 12))) ^ 144 := by gcongr
        have : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hq1_le (lt_of_lt_of_le hbd hM12_bd))
          (lt_of_le_of_lt (le_max_right _ _) hQ₀))
        omega
    have hle2 : W₀.card ≤ 2 := by
      calc W₀.card ≤ (W₀.filter (fun w ↦ e_fn w = 1) ∪ W₀.filter (fun w ↦ 2 ≤ e_fn w)).card :=
            Finset.card_le_card hW₀_sub
        _ ≤ (W₀.filter (fun w ↦ e_fn w = 1)).card + (W₀.filter (fun w ↦ 2 ≤ e_fn w)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hcard1 hcard2
    exact le_trans hle2 (le_max_left 2 Q₀)
  · have hq1_lt : q₁ < Q₀ := by omega
    have hsub_range : W₀ ⊆ Finset.range Q₀ := fun w hw ↦ by
      rw [Finset.mem_range]
      obtain ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσw_eq⟩ := hspec w hw
      by_cases hβ2 : 2 ≤ β
      · have hw_bd := (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hw_p hw_ge3 hq₁_p
          hew_pos hβ2 hσw_eq).1
        have hle_rhs : (max 1 (K (1 / 48))) ^ 144 * 2 ^ 49 + 1 ≤
            2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
          have h2le : (2 : ℝ) ^ 49 ≤ 2 ^ 71 := by norm_num
          have hM0 : (0 : ℝ) ≤ (max 1 (K (1 / 48))) ^ 144 := by positivity
          nlinarith
        exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hw_bd hle_rhs)
          (lt_of_le_of_lt (le_max_left _ _) hQ₀))
      · have hβ_eq1 : β = 1 := by omega
        rw [hβ_eq1, pow_one] at hσw_eq
        have hw_lt_σ : w < σ 1 (w ^ (2 * e_fn w)) :=
          lt_of_le_of_lt (by
            calc w = w ^ 1 := (pow_one w).symm
              _ ≤ w ^ (2 * e_fn w) := Nat.pow_le_pow_right hw_p.pos (by omega))
            (prime_pow_lt_sigma_lc4n hw_p (by omega))
        omega
    exact le_trans (le_trans (Finset.card_le_card hsub_range) (by rw [Finset.card_range]))
      (le_max_right 2 Q₀)

private theorem abc_nat_pow_lc4n (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc4n (a * b * c)) hrad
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

private theorem abc_sigma_prime_pow_rad_lc4n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos := sigma_prime_pow_pos_lc4n hq (2 * e)
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lc4n (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc4n K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
    (one_add_pred_mul_sigma_one_prime_pow hq (2 * e)) (Nat.coprime_one_left _) hrad_le (by omega)
  have hcomb : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) <
      (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by
    have hL : (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2) =
        ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := by
      rw [← pow_add, Nat.cast_pow, ← pow_mul]
      congr 1
      have hge2 : 2 ≤ (2 * e - 1) * N :=
        le_trans (by omega : 2 ≤ 1 * N) (Nat.mul_le_mul_right N (by omega))
      have hmul : (2 * e - 1) * N + 2 * N = (2 * e + 1) * N := by
        zify [show 1 ≤ 2 * e by omega]; ring
      omega
    have hR : ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) =
        (M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2) := by
      push_cast; rw [mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring, mul_comm]
    calc (q : ℝ) ^ ((2 * e - 1) * N - 2) * (q : ℝ) ^ (2 * N + 2)
        = ((q ^ (2 * e + 1) : ℕ) : ℝ) ^ N := hL
      _ < K (1 / (N : ℝ)) ^ N * ((q ^ 2 * M_rad : ℕ) : ℝ) ^ (N + 1) := habc
      _ = K (1 / (N : ℝ)) ^ N * ((M_rad : ℝ) ^ (N + 1) * (q : ℝ) ^ (2 * N + 2)) := by rw [hR]
      _ = (K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1)) * (q : ℝ) ^ (2 * N + 2) := by ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem abc_nongen_erase_rad_lc4n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    (q : ℝ) ^ ((2 * P.m.factorization q - 1) * N - 2) <
      K (1 / (N : ℝ)) ^ N * ((radical P.index / q : ℕ) : ℝ) ^ (N + 1) := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_d
  have hq_dvd_rad : q ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq_d
  have hrad_eq : q * (radical P.index / q) = radical P.index := Nat.mul_div_cancel' hq_dvd_rad
  have hR_pos : 0 < radical P.index / q :=
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4n P.index) hq_dvd_rad) hq_p.pos
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4n hodd hperf P hα1 hq₀_m hp_dvd hq_d hne
  exact abc_sigma_prime_pow_rad_lc4n K hABC N hN q (P.m.factorization q) (radical P.index / q)
    hq_p (prime_mem_m_of_mem_index_lc4n P hq_d).2 hR_pos fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * P.m.factorization q)
      have hr_ne : r ≠ q := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lc4n P).ne'⟩
      have hr_rad : r ∣ q * (radical P.index / q) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrd
      exact ((Nat.coprime_primes hr hq_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad

private theorem elim_g_abc96_lc4n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : 3 ≤ P.m.factorization q₀) :
    (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) <
      K (1 / 96) ^ 288 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 291 := by
  set e₀ := P.m.factorization q₀
  set R' := radical P.index / q₀
  have hu := alpha_one_universal_two_eq_abc_elim_g K hABC n hodd hperf P hα1 q₀ hq₀_m hp_dvd
    (1 / 96) (by norm_num)
  dsimp only at hu
  have h96 := pow_lt_pow_left₀ hu (by positivity) (by decide : 96 ≠ 0)
  have hL : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ 96 =
      (q₀ : ℝ) ^ (188 * e₀ - 488) * (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [← pow_mul, ← pow_add]
    exact congrArg (fun k : ℕ ↦ (q₀ : ℝ) ^ k) (by omega)
  have hR_R' : ((R' : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96))) ^ 96 = (R' : ℝ) ^ 291 := by
    rw [← Real.rpow_natCast _ 96, ← Real.rpow_mul (Nat.cast_nonneg R')]
    have h1 : ((3 : ℝ) + 3 * (1 / 96)) * (96 : ℕ) = ((291 : ℕ) : ℝ) := by norm_num
    rw [h1, Real.rpow_natCast]
  have hR_q0 : ((q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) ^ 96 =
      (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [← Real.rpow_natCast _ 96, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
    have hexp : (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96)) * (96 : ℕ) =
        ((196 * e₀ + 680 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have hR : (K (1 / 96) ^ 3 * (R' : ℝ) ^ ((3 : ℝ) + 3 * (1 / 96)) *
      (q₀ : ℝ) ^ (((2 * e₀ + 7 : ℕ) : ℝ) + ((4 * e₀ + 8 : ℕ) : ℝ) * (1 / 96))) ^ 96 =
      (K (1 / 96) ^ 288 * (R' : ℝ) ^ 291) * (q₀ : ℝ) ^ (196 * e₀ + 680) := by
    rw [mul_pow, mul_pow, ← pow_mul, show 3 * 96 = 288 by decide, hR_R', hR_q0]
  rw [hL, hR] at h96
  exact lt_of_mul_lt_mul_right h96 (by positivity)

private theorem hv_elim_g_range_pow_lc4n
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (E N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (e₀ : ℕ), 2 ≤ e₀ → e₀ ≤ E →
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → 2 ≤ omega P.index →
          q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          (q₀ : ℝ) ^ ((2 * e₀ - 2) * N - 1) ≤
            C * ((radical P.index / q₀ : ℕ) : ℝ) ^ (3 * N) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  induction E with
  | zero => exact ⟨1, one_pos, fun e₀ he2 hle ↦ by omega⟩
  | succ E ih =>
    obtain ⟨C₁, hC₁, hih⟩ := ih
    by_cases hE1 : E + 1 < 2
    · exact ⟨C₁, hC₁, fun e₀ he2 hle ↦ by omega⟩
    · obtain ⟨C₀, hC₀, hcur⟩ := hv_elim_g_general_k hTV (E + 1) (by omega) hε_pos
      let C₂ : ℝ := (12 * C₀ ^ 2) ^ N
      have hC₂ : 0 < C₂ := by positivity
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
        fun e₀ he2 hle n hodd hperf P q₀ hα1 hω2 hq₀_m he0 hp_dvd ↦ ?_⟩
      by_cases hlt : e₀ ≤ E
      · exact le_trans (hih e₀ he2 hlt n hodd hperf P q₀ hα1 hω2 hq₀_m he0 hp_dvd)
          (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
      · have heq : e₀ = E + 1 := by omega
        subst heq
        have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) :=
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq₀_m).pos
        have h1 := hcur n hodd hperf P q₀ hα1 hω2 hq₀_m he0 hp_dvd
        have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hq₀_rpos.le _) h1 N
        rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le,
          mul_pow, ← pow_mul] at hpow
        have hexp : ((2 * ((E + 1 : ℕ) : ℝ) - 2 - 2 * (1 / (2 * (N : ℝ)))) * (N : ℝ)) =
            (((2 * (E + 1) - 2) * N - 1 : ℕ) : ℝ) := by
          have hge1 : 1 ≤ (2 * (E + 1) - 2) * N := Nat.mul_pos (by omega) hN
          rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * (E + 1)),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          field_simp [hN_rpos.ne']
        rw [hexp, Real.rpow_natCast] at hpow
        exact le_trans hpow (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

private theorem elim_two_pow_le_lt_lc4n {x y C₁ C₂ : ℝ} {a b c d m : ℕ}
    (hx : 1 ≤ x) (hy : 0 < y) (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hb : 1 ≤ b) (_hc : 1 ≤ c) (hm : 1 ≤ m)
    (heq : m + b * d = a * c)
    (h1 : x ^ a ≤ C₁ * y ^ b)
    (h2 : y ^ c < C₂ * x ^ d) :
    x < C₁ ^ c * C₂ ^ b := by
  have hx0 : 0 < x := by linarith
  have hp1 := pow_le_pow_left₀ (pow_nonneg hx0.le a) h1 c
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hy.le c) (by omega : b ≠ 0)
  have hcomb : x ^ m * x ^ (b * d) < (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by
    calc x ^ m * x ^ (b * d) = (x ^ a) ^ c := by rw [← pow_add, heq, pow_mul]
      _ ≤ (C₁ * y ^ b) ^ c := hp1
      _ = C₁ ^ c * (y ^ c) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b c]
      _ < C₁ ^ c * (C₂ * x ^ d) ^ b := mul_lt_mul_of_pos_left hp2 (pow_pos hC₁ c)
      _ = (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by rw [mul_pow, ← pow_mul, mul_comm d b, mul_assoc]
  have hxm : x ^ m < C₁ ^ c * C₂ ^ b := lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _)
  exact lt_of_le_of_lt (real_le_pow_lc4n hx hm) hxm

private theorem rad_div_erase_ab_le_lc4n {n k q₀ a b : ℕ} (P : OddPerfectParams n)
    (hωk : omega P.index = k) (hq₀_d : q₀ ∈ P.index.primeFactors)
    (hq₀_max : ∀ q ∈ P.index.primeFactors, q ≤ q₀)
    (ha_S : a ∈ P.index.primeFactors.erase q₀)
    (hb_Sa : b ∈ (P.index.primeFactors.erase q₀).erase a) :
    radical P.index ≤ q₀ ^ k ∧
    radical P.index / q₀ ≤ a * b * q₀ ^ (k - 3) ∧
    radical P.index / a ≤ b * q₀ ^ (k - 2) ∧
    radical P.index / b ≤ a * q₀ ^ (k - 2) := by
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_d
  have ha_d : a ∈ P.index.primeFactors := Finset.mem_of_mem_erase ha_S
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_d
  have hb_S : b ∈ P.index.primeFactors.erase q₀ := Finset.mem_of_mem_erase hb_Sa
  have hb_d : b ∈ P.index.primeFactors := Finset.mem_of_mem_erase hb_S
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_d
  have hba_ne : b ≠ a := Finset.ne_of_mem_erase hb_Sa
  have hS_card : (P.index.primeFactors.erase q₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
  have hSa_card : ((P.index.primeFactors.erase q₀).erase a).card = k - 2 := by
    rw [Finset.card_erase_of_mem ha_S, hS_card]; omega
  have hSab_card : (((P.index.primeFactors.erase q₀).erase a).erase b).card = k - 3 := by
    rw [Finset.card_erase_of_mem hb_Sa, hSa_card]; omega
  have hrad_le : radical P.index ≤ q₀ ^ k := by
    unfold radical
    calc ∏ q ∈ P.index.primeFactors, q ≤ ∏ _q ∈ P.index.primeFactors, q₀ :=
          Finset.prod_le_prod hq₀_max
      _ = q₀ ^ k := by rw [Finset.prod_const]; exact congrArg (q₀ ^ ·) hωk
  have hdiv_eq : ∀ x ∈ P.index.primeFactors,
      radical P.index / x = ∏ q ∈ P.index.primeFactors.erase x, q := fun x hx ↦ by
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hmul : x * (radical P.index / x) = radical P.index :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun t ↦ t) hx)
    have hsplit : radical P.index = x * ∏ q ∈ P.index.primeFactors.erase x, q := by
      unfold radical; exact (Finset.mul_prod_erase _ _ hx).symm
    exact Nat.eq_of_mul_eq_mul_left hxp.pos (by rw [hmul, hsplit])
  have hdiv_q0 : radical P.index / q₀ ≤ a * b * q₀ ^ (k - 3) := by
    rw [hdiv_eq q₀ hq₀_d, ← Finset.mul_prod_erase _ _ ha_S, ← Finset.mul_prod_erase _ _ hb_Sa,
      ← mul_assoc]
    refine Nat.mul_le_mul_left (a * b) ?_
    calc ∏ q ∈ ((P.index.primeFactors.erase q₀).erase a).erase b, q
        ≤ ∏ _q ∈ ((P.index.primeFactors.erase q₀).erase a).erase b, q₀ :=
          Finset.prod_le_prod fun q hq ↦
            hq₀_max q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))
      _ = q₀ ^ (k - 3) := by rw [Finset.prod_const, hSab_card]
  have hdiv_pair : ∀ x y : ℕ, x ∈ P.index.primeFactors → y ∈ P.index.primeFactors → y ≠ x →
      radical P.index / x ≤ y * q₀ ^ (k - 2) := fun x y hx hy hyx ↦ by
    have hy_ex : y ∈ P.index.primeFactors.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hcard_exy : ((P.index.primeFactors.erase x).erase y).card = k - 2 := by
      rw [Finset.card_erase_of_mem hy_ex, Finset.card_erase_of_mem hx]
      have : P.index.primeFactors.card = k := hωk
      omega
    rw [hdiv_eq x hx, ← Finset.mul_prod_erase _ _ hy_ex]
    refine Nat.mul_le_mul_left y ?_
    calc ∏ q ∈ (P.index.primeFactors.erase x).erase y, q
        ≤ ∏ _q ∈ (P.index.primeFactors.erase x).erase y, q₀ :=
          Finset.prod_le_prod fun q hq ↦
            hq₀_max q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      _ = q₀ ^ (k - 2) := by rw [Finset.prod_const, hcard_exy]
  exact ⟨hrad_le, hdiv_q0, hdiv_pair a b ha_d hb_d hba_ne, hdiv_pair b a hb_d ha_d hba_ne.symm⟩

private theorem abc24_pair_prod_lc4n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n k q₀ a b E_min : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha_S : a ∈ P.index.primeFactors.erase q₀)
    (hb_S : b ∈ P.index.primeFactors.erase q₀)
    (hE2 : 2 ≤ E_min) (hea : E_min ≤ P.m.factorization a) (heb : E_min ≤ P.m.factorization b)
    (hRa : radical P.index / a ≤ b * q₀ ^ (k - 2))
    (hRb : radical P.index / b ≤ a * q₀ ^ (k - 2)) :
    ((a : ℝ) * (b : ℝ)) ^ (48 * E_min - 51) <
      (K (1 / 24) ^ 24) ^ 2 * (q₀ : ℝ) ^ (50 * (k - 2)) := by
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have ha_d := Finset.mem_of_mem_erase ha_S
  have hb_d := Finset.mem_of_mem_erase hb_S
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_d
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_d
  have habc_a : (a : ℝ) ^ (48 * E_min - 26) <
      K (1 / 24) ^ 24 * (b : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2)) := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 24 (by decide) hodd hperf P hα1 hq₀_m hp_dvd
      ha_d (Finset.ne_of_mem_erase ha_S)
    rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at hraw
    have hRa_r : ((radical P.index / a : ℕ) : ℝ) ≤ (b : ℝ) * (q₀ : ℝ) ^ (k - 2) := by
      exact_mod_cast hRa
    calc (a : ℝ) ^ (48 * E_min - 26)
        ≤ (a : ℝ) ^ ((2 * P.m.factorization a - 1) * 24 - 2) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le) (by omega)
      _ < K (1 / 24) ^ 24 * ((radical P.index / a : ℕ) : ℝ) ^ 25 := hraw
      _ ≤ K (1 / 24) ^ 24 * ((b : ℝ) * (q₀ : ℝ) ^ (k - 2)) ^ 25 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hRa_r 25) (by positivity)
      _ = K (1 / 24) ^ 24 * (b : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2)) := by
          rw [mul_pow, ← pow_mul, mul_comm (k - 2) 25, mul_assoc]
  have habc_b : (b : ℝ) ^ (48 * E_min - 26) <
      K (1 / 24) ^ 24 * (a : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2)) := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 24 (by decide) hodd hperf P hα1 hq₀_m hp_dvd
      hb_d (Finset.ne_of_mem_erase hb_S)
    rw [show ((24 : ℕ) : ℝ) = 24 by norm_num] at hraw
    have hRb_r : ((radical P.index / b : ℕ) : ℝ) ≤ (a : ℝ) * (q₀ : ℝ) ^ (k - 2) := by
      exact_mod_cast hRb
    calc (b : ℝ) ^ (48 * E_min - 26)
        ≤ (b : ℝ) ^ ((2 * P.m.factorization b - 1) * 24 - 2) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le) (by omega)
      _ < K (1 / 24) ^ 24 * ((radical P.index / b : ℕ) : ℝ) ^ 25 := hraw
      _ ≤ K (1 / 24) ^ 24 * ((a : ℝ) * (q₀ : ℝ) ^ (k - 2)) ^ 25 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hRb_r 25) (by positivity)
      _ = K (1 / 24) ^ 24 * (a : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2)) := by
          rw [mul_pow, ← pow_mul, mul_comm (k - 2) 25, mul_assoc]
  have hcomb : ((a : ℝ) * (b : ℝ)) ^ (48 * E_min - 51) * ((a : ℝ) * (b : ℝ)) ^ 25 <
      ((K (1 / 24) ^ 24) ^ 2 * (q₀ : ℝ) ^ (50 * (k - 2))) * ((a : ℝ) * (b : ℝ)) ^ 25 := by
    have hL : ((a : ℝ) * (b : ℝ)) ^ (48 * E_min - 51) * ((a : ℝ) * (b : ℝ)) ^ 25 =
        (a : ℝ) ^ (48 * E_min - 26) * (b : ℝ) ^ (48 * E_min - 26) := by
      rw [← pow_add, show 48 * E_min - 51 + 25 = 48 * E_min - 26 by omega, mul_pow]
    have hR : (K (1 / 24) ^ 24 * (b : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2))) *
        (K (1 / 24) ^ 24 * (a : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2))) =
        ((K (1 / 24) ^ 24) ^ 2 * (q₀ : ℝ) ^ (50 * (k - 2))) * ((a : ℝ) * (b : ℝ)) ^ 25 := by
      have hq : (q₀ : ℝ) ^ (25 * (k - 2)) * (q₀ : ℝ) ^ (25 * (k - 2)) =
          (q₀ : ℝ) ^ (50 * (k - 2)) := by rw [← pow_add]; congr 1; ring
      rw [mul_pow]
      calc (K (1 / 24) ^ 24 * (b : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2))) *
            (K (1 / 24) ^ 24 * (a : ℝ) ^ 25 * (q₀ : ℝ) ^ (25 * (k - 2)))
          = ((K (1 / 24) ^ 24) ^ 2 * ((q₀ : ℝ) ^ (25 * (k - 2)) * (q₀ : ℝ) ^ (25 * (k - 2)))) *
            ((a : ℝ) ^ 25 * (b : ℝ) ^ 25) := by ring
        _ = ((K (1 / 24) ^ 24) ^ 2 * (q₀ : ℝ) ^ (50 * (k - 2))) * ((a : ℝ) ^ 25 * (b : ℝ) ^ 25) := by
            rw [hq]
    rw [hL, ← hR]
    exact mul_lt_mul'' habc_a habc_b (by positivity) (by positivity)
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem rad_div_pf4_all_lc4n {n q₁ q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄}) :
    omega P.index = 4 ∧
    radical P.index = q₁ * q₂ * q₃ * q₄ ∧
    radical P.index / q₁ = q₂ * q₃ * q₄ ∧
    radical P.index / q₂ = q₁ * q₃ * q₄ ∧
    radical P.index / q₃ = q₁ * q₂ * q₄ ∧
    radical P.index / q₄ = q₁ * q₂ * q₃ := by
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, true_or])
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hω4 : omega P.index = 4 := by
    unfold omega
    rw [hpf,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
      Finset.card_singleton]
  have hrad : radical P.index = q₁ * q₂ * q₃ * q₄ := by
    unfold radical
    rw [hpf,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton]
    ring
  refine ⟨hω4, hrad, ?_, ?_, ?_, ?_⟩
  · rw [hrad, show q₁ * q₂ * q₃ * q₄ = q₁ * (q₂ * q₃ * q₄) by ring, Nat.mul_div_cancel_left _ hq₁_p.pos]
  · rw [hrad, show q₁ * q₂ * q₃ * q₄ = q₂ * (q₁ * q₃ * q₄) by ring, Nat.mul_div_cancel_left _ hq₂_p.pos]
  · rw [hrad, show q₁ * q₂ * q₃ * q₄ = q₃ * (q₁ * q₂ * q₄) by ring, Nat.mul_div_cancel_left _ hq₃_p.pos]
  · rw [hrad, show q₁ * q₂ * q₃ * q₄ = q₄ * (q₁ * q₂ * q₃) by ring, Nat.mul_div_cancel_left _ hq₄_p.pos]

private theorem lp_dual4_ordered_bound_lc4n
    {x₁ x₂ x₃ x₄ C₁ C₂ C₃ C₄ : ℝ}
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ w₁ w₂ w₃ w₄ u₁ u₂ u₃ m₁ m₂ m₃ m₄ : ℕ}
    (hx₁ : 1 ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hm₃ : 1 ≤ m₃) (hm₄ : 1 ≤ m₄)
    (heq₁ : m₁ + (w₂ * B₂ + w₃ * B₃ + w₄ * B₄) = w₁ * A₁ + u₁)
    (heq₂ : m₂ + (w₁ * B₁ + w₃ * B₃ + w₄ * B₄) + u₁ = w₂ * A₂ + u₂)
    (heq₃ : m₃ + (w₁ * B₁ + w₂ * B₂ + w₄ * B₄) + u₂ = w₃ * A₃ + u₃)
    (heq₄ : m₄ + (w₁ * B₁ + w₂ * B₂ + w₃ * B₃) + u₃ = w₄ * A₄)
    (h1 : 0 < w₁ → x₁ ^ A₁ ≤ C₁ * (x₂ * x₃ * x₄) ^ B₁)
    (h2 : 0 < w₂ → x₂ ^ A₂ ≤ C₂ * (x₁ * x₃ * x₄) ^ B₂)
    (h3 : 0 < w₃ → x₃ ^ A₃ ≤ C₃ * (x₁ * x₂ * x₄) ^ B₃)
    (h4 : 0 < w₄ → x₄ ^ A₄ ≤ C₄ * (x₁ * x₂ * x₃) ^ B₄) :
    x₁ * x₂ * x₃ * x₄ ≤ C₁ ^ w₁ * C₂ ^ w₂ * C₃ ^ w₃ * C₄ ^ w₄ := by
  have hx₂ : 1 ≤ x₂ := le_trans hx₁ h12
  have hx₃ : 1 ≤ x₃ := le_trans hx₂ h23
  have hx₄ : 1 ≤ x₄ := le_trans hx₃ h34
  have hx₁p : 0 < x₁ := by linarith
  have hx₂p : 0 < x₂ := by linarith
  have hx₃p : 0 < x₃ := by linarith
  have hx₄p : 0 < x₄ := by linarith
  have hp1 : (x₁ ^ A₁) ^ w₁ ≤ (C₁ * (x₂ * x₃ * x₄) ^ B₁) ^ w₁ := by
    rcases Nat.eq_zero_or_pos w₁ with rfl | hw
    · simp only [pow_zero, le_rfl]
    · exact pow_le_pow_left₀ (by positivity) (h1 hw) w₁
  have hp2 : (x₂ ^ A₂) ^ w₂ ≤ (C₂ * (x₁ * x₃ * x₄) ^ B₂) ^ w₂ := by
    rcases Nat.eq_zero_or_pos w₂ with rfl | hw
    · simp only [pow_zero, le_rfl]
    · exact pow_le_pow_left₀ (by positivity) (h2 hw) w₂
  have hp3 : (x₃ ^ A₃) ^ w₃ ≤ (C₃ * (x₁ * x₂ * x₄) ^ B₃) ^ w₃ := by
    rcases Nat.eq_zero_or_pos w₃ with rfl | hw
    · simp only [pow_zero, le_rfl]
    · exact pow_le_pow_left₀ (by positivity) (h3 hw) w₃
  have hp4 : (x₄ ^ A₄) ^ w₄ ≤ (C₄ * (x₁ * x₂ * x₃) ^ B₄) ^ w₄ := by
    rcases Nat.eq_zero_or_pos w₄ with rfl | hw
    · simp only [pow_zero, le_rfl]
    · exact pow_le_pow_left₀ (by positivity) (h4 hw) w₄
  have hu1 : x₁ ^ u₁ ≤ x₂ ^ u₁ := pow_le_pow_left₀ hx₁p.le h12 u₁
  have hu2 : x₂ ^ u₂ ≤ x₃ ^ u₂ := pow_le_pow_left₀ hx₂p.le h23 u₂
  have hu3 : x₃ ^ u₃ ≤ x₄ ^ u₃ := pow_le_pow_left₀ hx₃p.le h34 u₃
  have hprod :
      (x₁ ^ A₁) ^ w₁ * (x₂ ^ A₂) ^ w₂ * (x₃ ^ A₃) ^ w₃ * (x₄ ^ A₄) ^ w₄ *
        (x₁ ^ u₁ * x₂ ^ u₂ * x₃ ^ u₃) ≤
      (C₁ * (x₂ * x₃ * x₄) ^ B₁) ^ w₁ * (C₂ * (x₁ * x₃ * x₄) ^ B₂) ^ w₂ *
        (C₃ * (x₁ * x₂ * x₄) ^ B₃) ^ w₃ * (C₄ * (x₁ * x₂ * x₃) ^ B₄) ^ w₄ *
        (x₂ ^ u₁ * x₃ ^ u₂ * x₄ ^ u₃) := by
    have hnn1 : 0 ≤ (x₁ ^ A₁) ^ w₁ := by positivity
    have hnn2 : 0 ≤ (x₂ ^ A₂) ^ w₂ := by positivity
    have hnn3 : 0 ≤ (x₃ ^ A₃) ^ w₃ := by positivity
    have hnn4 : 0 ≤ (x₄ ^ A₄) ^ w₄ := by positivity
    have h12' := mul_le_mul hp1 hp2 hnn2 (le_trans hnn1 hp1)
    have h123' := mul_le_mul h12' hp3 hnn3 (le_trans (mul_nonneg hnn1 hnn2) h12')
    have h1234' := mul_le_mul h123' hp4 hnn4
      (le_trans (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3) h123')
    have hu12 := mul_le_mul hu1 hu2 (by positivity) (by positivity)
    have hu123 := mul_le_mul hu12 hu3 (by positivity) (by positivity)
    exact mul_le_mul h1234' hu123 (by positivity)
      (le_trans (mul_nonneg (mul_nonneg (mul_nonneg hnn1 hnn2) hnn3) hnn4) h1234')
  set E₁ := w₂ * B₂ + w₃ * B₃ + w₄ * B₄
  set E₂ := w₁ * B₁ + w₃ * B₃ + w₄ * B₄ + u₁
  set E₃ := w₁ * B₁ + w₂ * B₂ + w₄ * B₄ + u₂
  set E₄ := w₁ * B₁ + w₂ * B₂ + w₃ * B₃ + u₃
  have hL :
      (x₁ ^ A₁) ^ w₁ * (x₂ ^ A₂) ^ w₂ * (x₃ ^ A₃) ^ w₃ * (x₄ ^ A₄) ^ w₄ *
        (x₁ ^ u₁ * x₂ ^ u₂ * x₃ ^ u₃) =
      (x₁ ^ m₁ * x₂ ^ m₂ * x₃ ^ m₃ * x₄ ^ m₄) * (x₁ ^ E₁ * x₂ ^ E₂ * x₃ ^ E₃ * x₄ ^ E₄) := by
    simp only [← pow_mul]
    have h1' : x₁ ^ (A₁ * w₁) * x₁ ^ u₁ = x₁ ^ m₁ * x₁ ^ E₁ := by
      rw [← pow_add, ← pow_add, mul_comm A₁ w₁, ← heq₁]
    have h2' : x₂ ^ (A₂ * w₂) * x₂ ^ u₂ = x₂ ^ m₂ * x₂ ^ E₂ := by
      rw [← pow_add, ← pow_add, mul_comm A₂ w₂, ← heq₂, add_assoc]
    have h3' : x₃ ^ (A₃ * w₃) * x₃ ^ u₃ = x₃ ^ m₃ * x₃ ^ E₃ := by
      rw [← pow_add, ← pow_add, mul_comm A₃ w₃, ← heq₃, add_assoc]
    have h4' : x₄ ^ (A₄ * w₄) = x₄ ^ m₄ * x₄ ^ E₄ := by
      rw [← pow_add, mul_comm A₄ w₄, ← heq₄, add_assoc]
    calc x₁ ^ (A₁ * w₁) * x₂ ^ (A₂ * w₂) * x₃ ^ (A₃ * w₃) * x₄ ^ (A₄ * w₄) *
          (x₁ ^ u₁ * x₂ ^ u₂ * x₃ ^ u₃)
        = (x₁ ^ (A₁ * w₁) * x₁ ^ u₁) * (x₂ ^ (A₂ * w₂) * x₂ ^ u₂) *
          (x₃ ^ (A₃ * w₃) * x₃ ^ u₃) * x₄ ^ (A₄ * w₄) := by ring
      _ = (x₁ ^ m₁ * x₁ ^ E₁) * (x₂ ^ m₂ * x₂ ^ E₂) * (x₃ ^ m₃ * x₃ ^ E₃) * (x₄ ^ m₄ * x₄ ^ E₄) := by
          rw [h1', h2', h3', h4']
      _ = (x₁ ^ m₁ * x₂ ^ m₂ * x₃ ^ m₃ * x₄ ^ m₄) * (x₁ ^ E₁ * x₂ ^ E₂ * x₃ ^ E₃ * x₄ ^ E₄) := by ring
  have hR :
      (C₁ * (x₂ * x₃ * x₄) ^ B₁) ^ w₁ * (C₂ * (x₁ * x₃ * x₄) ^ B₂) ^ w₂ *
        (C₃ * (x₁ * x₂ * x₄) ^ B₃) ^ w₃ * (C₄ * (x₁ * x₂ * x₃) ^ B₄) ^ w₄ *
        (x₂ ^ u₁ * x₃ ^ u₂ * x₄ ^ u₃) =
      (C₁ ^ w₁ * C₂ ^ w₂ * C₃ ^ w₃ * C₄ ^ w₄) * (x₁ ^ E₁ * x₂ ^ E₂ * x₃ ^ E₃ * x₄ ^ E₄) := by
    simp only [mul_pow, ← pow_mul]
    have hx1e : x₁ ^ (B₂ * w₂) * x₁ ^ (B₃ * w₃) * x₁ ^ (B₄ * w₄) = x₁ ^ E₁ := by
      rw [← pow_add, ← pow_add]; dsimp only [E₁]; congr 1; ring
    have hx2e : x₂ ^ (B₁ * w₁) * x₂ ^ (B₃ * w₃) * x₂ ^ (B₄ * w₄) * x₂ ^ u₁ = x₂ ^ E₂ := by
      rw [← pow_add, ← pow_add, ← pow_add]; dsimp only [E₂]; congr 1; ring
    have hx3e : x₃ ^ (B₁ * w₁) * x₃ ^ (B₂ * w₂) * x₃ ^ (B₄ * w₄) * x₃ ^ u₂ = x₃ ^ E₃ := by
      rw [← pow_add, ← pow_add, ← pow_add]; dsimp only [E₃]; congr 1; ring
    have hx4e : x₄ ^ (B₁ * w₁) * x₄ ^ (B₂ * w₂) * x₄ ^ (B₃ * w₃) * x₄ ^ u₃ = x₄ ^ E₄ := by
      rw [← pow_add, ← pow_add, ← pow_add]; dsimp only [E₄]; congr 1; ring
    calc C₁ ^ w₁ * (x₂ ^ (B₁ * w₁) * x₃ ^ (B₁ * w₁) * x₄ ^ (B₁ * w₁)) *
          (C₂ ^ w₂ * (x₁ ^ (B₂ * w₂) * x₃ ^ (B₂ * w₂) * x₄ ^ (B₂ * w₂))) *
          (C₃ ^ w₃ * (x₁ ^ (B₃ * w₃) * x₂ ^ (B₃ * w₃) * x₄ ^ (B₃ * w₃))) *
          (C₄ ^ w₄ * (x₁ ^ (B₄ * w₄) * x₂ ^ (B₄ * w₄) * x₃ ^ (B₄ * w₄))) *
          (x₂ ^ u₁ * x₃ ^ u₂ * x₄ ^ u₃)
        = (C₁ ^ w₁ * C₂ ^ w₂ * C₃ ^ w₃ * C₄ ^ w₄) *
          ((x₁ ^ (B₂ * w₂) * x₁ ^ (B₃ * w₃) * x₁ ^ (B₄ * w₄)) *
           (x₂ ^ (B₁ * w₁) * x₂ ^ (B₃ * w₃) * x₂ ^ (B₄ * w₄) * x₂ ^ u₁) *
           (x₃ ^ (B₁ * w₁) * x₃ ^ (B₂ * w₂) * x₃ ^ (B₄ * w₄) * x₃ ^ u₂) *
           (x₄ ^ (B₁ * w₁) * x₄ ^ (B₂ * w₂) * x₄ ^ (B₃ * w₃) * x₄ ^ u₃)) := by ring
      _ = (C₁ ^ w₁ * C₂ ^ w₂ * C₃ ^ w₃ * C₄ ^ w₄) * (x₁ ^ E₁ * x₂ ^ E₂ * x₃ ^ E₃ * x₄ ^ E₄) := by
          rw [hx1e, hx2e, hx3e, hx4e]
  rw [hL, hR] at hprod
  have hmain : x₁ ^ m₁ * x₂ ^ m₂ * x₃ ^ m₃ * x₄ ^ m₄ ≤ C₁ ^ w₁ * C₂ ^ w₂ * C₃ ^ w₃ * C₄ ^ w₄ :=
    le_of_mul_le_mul_right hprod (by positivity)
  have hle : x₁ * x₂ * x₃ * x₄ ≤ x₁ ^ m₁ * x₂ ^ m₂ * x₃ ^ m₃ * x₄ ^ m₄ := by
    have ha := real_le_pow_lc4n hx₁ hm₁
    have hb := real_le_pow_lc4n hx₂ hm₂
    have hc := real_le_pow_lc4n hx₃ hm₃
    have hd := real_le_pow_lc4n hx₄ hm₄
    gcongr
  exact le_trans hle hmain

/-! ### Block 1 — General-`k` Nuclear Single-Unbounded-Exponent Theorem (`EffectiveABC` ALONE) -/

/-- **Theorem 1 (General-`k` Nuclear Bounded Non-Star Index-Sum Theorem — `EffectiveABC` ALONE)**:
For EVERY `k S_idx : ℕ`, under `EffectiveABCConjectureStmt K` ALONE (ZERO `hTV`, ZERO `Poly`,
ZERO `JRB`), every `P.α = 1` odd perfect number with `omega P.index ≤ k`,
`q_star ∈ P.index.primeFactors`, and
`∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r ≤ S_idx`
satisfies `omega n ≤ k + 1 + S_idx + max 2 Q₀` and hence `n < B`. -/
theorem lock_c_general_k_bounded_non_star_index_sum_closed_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k S_idx : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q_star : ℕ),
      P.α = 1 → omega P.index ≤ k →
      q_star ∈ P.index.primeFactors →
      (∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r) ≤ S_idx →
      n < B := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt
    (max (2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1) ((4 * max 1 (K (1 / 12))) ^ 144))
  refine ⟨nielBound_lc4n (k + 1 + S_idx + max 2 Q₀),
    fun n hodd hperf P q_star hα1 hωk hqs_d hsum_le ↦ ?_⟩
  have hqs_p : q_star.Prime := Nat.prime_of_mem_primeFactors hqs_d
  obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_d := q0_mem_index_pf_lc4n hodd hperf P hα1 hq₀_m hp_dvd
  set g : ℕ := eulerGeneratorCofactor P q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  obtain ⟨hg_pos, _, _, _, hd_eq_gσ, _⟩ :=
    alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hσm0_prod : σ 1 (m₀ ^ 2) = ∏ w ∈ m₀.primeFactors, σ 1 (w ^ (2 * m₀.factorization w)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm₀_pos.ne'), Nat.primeFactors_pow m₀ (by decide)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  let W : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
  have hW_sub_m₀ : W ⊆ m₀.primeFactors := fun w hw ↦ by
    rcases Finset.mem_sdiff.mp hw with ⟨hw_m, hw_notd⟩
    rw [hm₀_pf]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hw_notd (h ▸ hq₀_d), hw_m⟩
  have hσw_dvd_d : ∀ w ∈ W, σ 1 (w ^ (2 * P.m.factorization w)) ∣ P.index := fun w hw ↦ by
    have hw_m₀ : w ∈ m₀.primeFactors := hW_sub_m₀ hw
    have h1 : σ 1 (w ^ (2 * P.m.factorization w)) ∣ σ 1 (m₀ ^ 2) := by
      rw [hσm0_prod, ← hm₀_fact w hw_m₀]
      exact Finset.dvd_prod_of_mem _ hw_m₀
    exact dvd_trans h1 ⟨g, by rw [hd_eq_gσ, mul_comm]⟩
  let S_er : Finset ℕ := P.index.primeFactors.erase q_star
  let W_other : Finset ℕ :=
    W.filter (fun w ↦ ∃ r ∈ S_er, r ∣ σ 1 (w ^ (2 * P.m.factorization w)))
  let W_star : Finset ℕ :=
    W.filter (fun w ↦ ∀ r ∈ S_er, ¬ (r ∣ σ 1 (w ^ (2 * P.m.factorization w))))
  have hW_sub_union : W ⊆ W_other ∪ W_star := fun w hw ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : ∃ r ∈ S_er, r ∣ σ 1 (w ^ (2 * P.m.factorization w))
    · exact Or.inl ⟨hw, h⟩
    · push Not at h; exact Or.inr ⟨hw, h⟩
  -- Step 1: `W_other.card ≤ S_idx` via `Finset.sum_comm` + `Finset.single_le_sum`.
  have hW_other_le : W_other.card ≤ S_idx := by
    have hWo_sub_m₀ : W_other ⊆ m₀.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) hW_sub_m₀
    have hprod_dvd_d : (∏ w ∈ W_other, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.index := by
      have hcongr : ∏ w ∈ W_other, σ 1 (w ^ (2 * P.m.factorization w)) =
          ∏ w ∈ W_other, σ 1 (w ^ (2 * m₀.factorization w)) :=
        Finset.prod_congr rfl fun w hw ↦ by rw [hm₀_fact w (hWo_sub_m₀ hw)]
      have hdvd_σ : (∏ w ∈ W_other, σ 1 (w ^ (2 * P.m.factorization w))) ∣ σ 1 (m₀ ^ 2) := by
        rw [hcongr, hσm0_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hWo_sub_m₀
      exact dvd_trans hdvd_σ ⟨g, by rw [hd_eq_gσ, mul_comm]⟩
    have hprod_pos : ∀ w ∈ W_other, 0 < σ 1 (w ^ (2 * P.m.factorization w)) := fun w hw ↦
      sigma_prime_pow_pos_lc4n
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1) _
    have hfac_le : ∀ r : ℕ,
        (∑ w ∈ W_other, (σ 1 (w ^ (2 * P.m.factorization w))).factorization r) ≤
        P.index.factorization r := fun r ↦ by
      rw [← factorization_finset_prod_lc4n W_other _ r hprod_pos]
      exact (Nat.factorization_le_iff_dvd (Finset.prod_pos hprod_pos).ne'
        (index_pos_lc4n P).ne').mpr hprod_dvd_d r
    calc W_other.card
        = ∑ _w ∈ W_other, 1 := Finset.card_eq_sum_ones W_other
      _ ≤ ∑ w ∈ W_other, ∑ r ∈ S_er, (σ 1 (w ^ (2 * P.m.factorization w))).factorization r := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          obtain ⟨r, hr_Ser, hr_dvd⟩ := (Finset.mem_filter.mp hw).2
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_Ser)
          have h1 : 1 ≤ (σ 1 (w ^ (2 * P.m.factorization w))).factorization r :=
            (hr_p.dvd_iff_one_le_factorization (hprod_pos w hw).ne').mp hr_dvd
          exact le_trans h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_Ser)
      _ = ∑ r ∈ S_er, ∑ w ∈ W_other, (σ 1 (w ^ (2 * P.m.factorization w))).factorization r :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ S_er, P.index.factorization r := Finset.sum_le_sum fun r _ ↦ hfac_le r
      _ ≤ S_idx := hsum_le
  -- Step 2: `W_star.card ≤ max 2 Q₀` via `sigma_prime_pow_eq_prime_pow_ge2_abc48` + `goormaghtigh_even_ge2_abc12`.
  have hW_star_le : W_star.card ≤ max 2 Q₀ :=
    card_W_star_le_lc4n K hABC (e_fn := fun w ↦ P.m.factorization w) hqs_p hQ₀ fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨hw_W, hno_other⟩
      rcases Finset.mem_sdiff.mp hw_W with ⟨hw_m, _⟩
      have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m
      have hw_ge3 : 3 ≤ w := prime_ge3_of_mem_m_lc4n hodd P hw_m
      have hew_pos : 1 ≤ P.m.factorization w :=
        (hw_p.dvd_iff_one_le_factorization (m_pos_lc4n P).ne').mp (Nat.dvd_of_mem_primeFactors hw_m)
      have hσ_pos := sigma_prime_pow_pos_lc4n hw_p (2 * P.m.factorization w)
      have hσ_eq : σ 1 (w ^ (2 * P.m.factorization w)) =
          q_star ^ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q_star :=
        eq_prime_pow_of_only_prime_dvd_lc4n hσ_pos hqs_p fun r hr hrσ ↦ by
          by_contra hne
          have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ (hσw_dvd_d w hw_W), (index_pos_lc4n P).ne'⟩
          exact hno_other r (Finset.mem_erase.mpr ⟨hne, hr_d⟩) hrσ
      set β : ℕ := (σ 1 (w ^ (2 * P.m.factorization w))).factorization q_star
      have hβ1 : 1 ≤ β := by
        by_contra h0
        have hβz : β = 0 := by omega
        change σ 1 (w ^ (2 * P.m.factorization w)) = q_star ^ β at hσ_eq
        rw [hβz, pow_zero] at hσ_eq
        have hlt := prime_pow_lt_sigma_lc4n hw_p (by omega : 1 ≤ 2 * P.m.factorization w)
        have h1 := Nat.one_le_pow (2 * P.m.factorization w) w hw_p.pos
        omega
      exact ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσ_eq⟩
  -- Step 3: `omega n ≤ k + 1 + S_idx + max 2 Q₀` ⇒ Nielsen upper bound.
  have hω_m_le : omega P.m ≤ k + S_idx + max 2 Q₀ := by
    have hm_sub : P.m.primeFactors ⊆ P.index.primeFactors ∪ W := fun w hw ↦ by
      by_cases hmem : w ∈ P.index.primeFactors
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
    have hW_le : W.card ≤ S_idx + max 2 Q₀ := by
      calc W.card ≤ (W_other ∪ W_star).card := Finset.card_le_card hW_sub_union
        _ ≤ W_other.card + W_star.card := Finset.card_union_le W_other W_star
        _ ≤ S_idx + max 2 Q₀ := Nat.add_le_add hW_other_le hW_star_le
    unfold omega at hωk ⊢
    calc P.m.primeFactors.card ≤ (P.index.primeFactors ∪ W).card := Finset.card_le_card hm_sub
      _ ≤ P.index.primeFactors.card + W.card := Finset.card_union_le _ _
      _ ≤ k + (S_idx + max 2 Q₀) := Nat.add_le_add hωk hW_le
      _ = k + S_idx + max 2 Q₀ := by ring
  have hω_n_le : omega n ≤ k + 1 + S_idx + max 2 Q₀ := by
    have ⟨hpf_n, hp_not_m, _, _⟩ := omega_and_radical_eq_of_params n P
    have hω_eq : omega n = omega P.m + 1 := by
      unfold omega; rw [hpf_n, Finset.card_insert_of_notMem hp_not_m]
    omega
  exact lt_of_lt_of_le (nielsen_upper_bound n hodd hperf) (nielBound_mono_lc4n hω_n_le)

/-- **Theorem 2 (General-`k` At-Most-One-Unbounded-Exponent Closure — `EffectiveABC` ALONE)**:
For EVERY `k E_top : ℕ`, if `omega P.index ≤ k`, `q_star ∈ P.index.primeFactors`, and every
other prime `r ∈ P.index.primeFactors.erase q_star` satisfies `P.m.factorization r ≤ E_top`,
then `n < B`. -/
theorem lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k E_top : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q_star : ℕ),
      P.α = 1 → omega P.index ≤ k →
      q_star ∈ P.index.primeFactors →
      (∀ r ∈ P.index.primeFactors.erase q_star, P.m.factorization r ≤ E_top) →
      n < B := by
  obtain ⟨B, hB⟩ := lock_c_general_k_bounded_non_star_index_sum_closed_of_abc K hABC k (2 * k * E_top)
  refine ⟨B, fun n hodd hperf P q_star hα1 hωk hqs_d hle_top ↦
    hB n hodd hperf P q_star hα1 hωk hqs_d ?_⟩
  have hfac_le_2m : ∀ r : ℕ, P.index.factorization r ≤ 2 * P.m.factorization r := fun r ↦ by
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    have h := (Nat.factorization_le_iff_dvd (index_pos_lc4n P).ne'
      (pow_ne_zero 2 (m_pos_lc4n P).ne')).mpr hd_m2 r
    rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at h
  have hcard_le : (P.index.primeFactors.erase q_star).card ≤ k :=
    le_trans (Finset.card_erase_le) hωk
  calc ∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r
      ≤ ∑ _r ∈ P.index.primeFactors.erase q_star, (2 * E_top) :=
        Finset.sum_le_sum fun r hr ↦ le_trans (hfac_le_2m r) (Nat.mul_le_mul_left 2 (hle_top r hr))
    _ = (P.index.primeFactors.erase q_star).card * (2 * E_top) := by rw [Finset.sum_const]; rfl
    _ ≤ k * (2 * E_top) := Nat.mul_le_mul_right _ hcard_le
    _ = 2 * k * E_top := by ring

/-- **Theorem 3 (General-`k` Two-Unbounded-Exponents Forcing Theorem — `EffectiveABC` ALONE)**:
For EVERY `2 ≤ k` and `E : ℕ`, above an explicit `B`, every `P.α = 1, omega P.index = k` odd
perfect number has TWO distinct primes `a, b ∈ P.index.primeFactors` with
`E < P.m.factorization a ∧ E < P.m.factorization b`. -/
theorem lock_c_general_k_two_unbounded_exps_forced_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k E : ℕ) (hk2 : 2 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → omega P.index = k → B ≤ n →
      ∃ a ∈ P.index.primeFactors, ∃ b ∈ P.index.primeFactors.erase a,
        E < P.m.factorization a ∧ E < P.m.factorization b := by
  obtain ⟨B, hB⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC k E
  refine ⟨B, fun n hodd hperf P hα1 hωk hBn ↦ ?_⟩
  have hne : P.index.primeFactors.Nonempty := Finset.card_pos.mp (by unfold omega at hωk; omega)
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image P.index.primeFactors P.m.factorization hne
  have hex_b : ∃ b ∈ P.index.primeFactors.erase a, E < P.m.factorization b := by
    by_contra hall
    push Not at hall
    have hlt := hB n hodd hperf P a hα1 (le_of_eq hωk) ha_mem hall
    omega
  obtain ⟨b, hb_mem, hfb⟩ := hex_b
  have hfa : E < P.m.factorization a :=
    lt_of_lt_of_le hfb (ha_max b (Finset.mem_of_mem_erase hb_mem))
  exact ⟨a, ha_mem, b, hb_mem, hfa, hfb⟩

/-! ### Block 2 — TWO All-`k` (`4 ≤ k`) Parametric Upgrades at `q₀ = q_max` -/

/-- **Theorem 4 (All-`k` `g = 1` Parametric Upgrade `k + 2 → k` — `EffectiveABC` ALONE)**:
For EVERY `4 ≤ k`, under `EffectiveABCConjectureStmt K` ALONE, every `P.α = 1` odd perfect
number with `omega P.index = k`, `eulerGeneratorCofactor P q₀ = 1`, `q₀ = q_max`, and
`k ≤ 2 * P.m.factorization q₀` satisfies `n < B`. -/
theorem lock_c_parametric_k_qmax_g1_k_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) (hk4 : 4 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = k →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      eulerGeneratorCofactor P q₀ = 1 →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      k ≤ 2 * P.m.factorization q₀ → n < B := by
  obtain ⟨B_high, hB_high⟩ := lock_c_parametric_k_qmax_g1_k_add_two_of_effective_abc K hABC k (by omega)
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC k (2 * k)
  let e_mid : ℕ := (k + 1) / 2
  obtain ⟨C, hC_pos, hGB⟩ := gb_g1_elim_q0 K hABC e_mid (by omega) (by norm_num : (0 : ℝ) < 1 / 48)
  let C_gb24 : ℝ := (4 * C ^ 2) ^ 24
  let C_abc : ℝ := (K (1 / 24) ^ 24) ^ 2
  let M_q0 : ℝ := C_gb24 ^ (96 * k - 51) * C_abc ^ 24
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q0
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ k)
  refine ⟨max B_high (max B_nuc B_rad),
    fun n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hg1 hq₀_max he_ge ↦ ?_⟩
  by_cases he_high : k + 2 ≤ 2 * P.m.factorization q₀
  · exact lt_of_lt_of_le (hB_high n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hg1 hq₀_max he_high)
      (le_max_left _ _)
  have he_eq : P.m.factorization q₀ = e_mid := by dsimp only [e_mid]; omega
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4n hodd hperf P hα1 hq₀_m hp_dvd
  set S := P.index.primeFactors.erase q₀
  have hS_card : S.card = k - 1 := by rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
  by_cases htwo : ∃ a ∈ S, ∃ b ∈ S.erase a,
      2 * k ≤ P.m.factorization a ∧ 2 * k ≤ P.m.factorization b
  · obtain ⟨a, ha_S, b, hb_Sa, hea, heb⟩ := htwo
    have ha_p : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ha_S)
    have hb_S : b ∈ S := Finset.mem_of_mem_erase hb_Sa
    have hb_p : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hb_S)
    obtain ⟨hrad_le_qk, hR0_le, hRa_le, hRb_le⟩ :=
      rad_div_erase_ab_le_lc4n P hωk hq₀_d hq₀_max ha_S hb_Sa
    -- Step 1: `gb_g1` at `δ = 1 / 48` raised to 24 ⇒ `q₀ ^ 23 ≤ C_gb24 * (a * b) ^ 24`.
    have hq0_23 : (q₀ : ℝ) ^ 23 ≤ C_gb24 * ((a : ℝ) * (b : ℝ)) ^ 24 := by
      have hgb := (hGB n hodd hperf P q₀ hα1 hq₀_m he_eq (he_eq ▸ hp_dvd) hg1).2.2
      have h24 := pow_lt_pow_left₀ hgb (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) (by decide : 24 ≠ 0)
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg q₀), mul_pow] at h24
      have hexp_le : ((24 * k - 49 : ℕ) : ℝ) ≤
          (2 * (e_mid : ℝ) - 2 - 2 * (1 / 48 : ℝ)) * (24 : ℕ) := by
        rw [Nat.cast_sub (by omega : 49 ≤ 24 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        have hk_le : (k : ℝ) ≤ 2 * (e_mid : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * e_mid)
        linarith
      have hq0_pow : (q₀ : ℝ) ^ (24 * k - 49) <
          C_gb24 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 24 := by
        calc (q₀ : ℝ) ^ (24 * k - 49)
            = (q₀ : ℝ) ^ ((24 * k - 49 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (q₀ : ℝ) ^ ((2 * (e_mid : ℝ) - 2 - 2 * (1 / 48 : ℝ)) * (24 : ℕ)) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₀_p.one_le) hexp_le
          _ < C_gb24 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 24 := h24
      have hR0_r : ((radical P.index / q₀ : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (q₀ : ℝ) ^ (k - 3) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hR0_le
      have hC_gb24_pos : 0 < C_gb24 := by dsimp only [C_gb24]; positivity
      have hcomb : (q₀ : ℝ) ^ 23 * (q₀ : ℝ) ^ (24 * (k - 3)) ≤
          (C_gb24 * ((a : ℝ) * (b : ℝ)) ^ 24) * (q₀ : ℝ) ^ (24 * (k - 3)) := by
        have hL : (q₀ : ℝ) ^ 23 * (q₀ : ℝ) ^ (24 * (k - 3)) = (q₀ : ℝ) ^ (24 * k - 49) := by
          rw [← pow_add]; congr 1; omega
        rw [hL]
        calc (q₀ : ℝ) ^ (24 * k - 49)
            ≤ C_gb24 * ((radical P.index / q₀ : ℕ) : ℝ) ^ 24 := hq0_pow.le
          _ ≤ C_gb24 * ((a : ℝ) * (b : ℝ) * (q₀ : ℝ) ^ (k - 3)) ^ 24 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_r 24) hC_gb24_pos.le
          _ = (C_gb24 * ((a : ℝ) * (b : ℝ)) ^ 24) * (q₀ : ℝ) ^ (24 * (k - 3)) := by
              rw [mul_pow, ← pow_mul, mul_comm (k - 3) 24, mul_assoc]
      exact le_of_mul_le_mul_right hcomb (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _)
    -- Step 2: `abc(1/24)` on `a, b` ⇒ `(a * b) ^ (96 * k - 51) < C_abc * q₀ ^ (50 * (k - 2))`.
    have hab_bound := abc24_pair_prod_lc4n K hABC hodd hperf P hα1 hq₀_m hp_dvd ha_S hb_S
      (by omega : 2 ≤ 2 * k) hea heb hRa_le hRb_le
    rw [show 48 * (2 * k) - 51 = 96 * k - 51 by omega] at hab_bound
    -- Step 3: Eliminate `a * b` via `(1008 * k + 1227) + 24 * (50 * (k - 2)) = 23 * (96 * k - 51)`.
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hC_gb24_pos : 0 < C_gb24 := by dsimp only [C_gb24]; positivity
    have hC_abc_pos : 0 < C_abc := by dsimp only [C_abc]; positivity
    have hq0_lt : (q₀ : ℝ) < M_q0 := elim_two_pow_le_lt_lc4n
      (Nat.one_le_cast.mpr hq₀_p.one_le)
      (mul_pos (Nat.cast_pos.mpr ha_p.pos) (Nat.cast_pos.mpr hb_p.pos))
      hC_gb24_pos hC_abc_pos (by decide) (by omega) (by omega : 1 ≤ 1008 * k + 1227)
      (by zify [show 2 ≤ k by omega, show 51 ≤ 96 * k by omega]; ring) hq0_23 hab_bound
    have hq0_nat : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hq0_lt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ k :=
      le_trans hrad_le_qk (Nat.pow_le_pow_left hq0_nat.le k)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_trans (le_max_right _ _) (le_max_right _ _))
  · -- At most one `r ∈ S` has `2 * k ≤ e_r`, and `e₀ = (k + 1) / 2 ≤ 2 * k` ⇒ Theorem 2!
    push Not at htwo
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a_max, ha_S, ha_max⟩ := Finset.exists_max_image S P.m.factorization hS_ne
    have hle_all : ∀ r ∈ P.index.primeFactors.erase a_max, P.m.factorization r ≤ 2 * k := fun r hr ↦ by
      have hr_d := Finset.mem_of_mem_erase hr
      have hr_ne_a := Finset.ne_of_mem_erase hr
      by_cases hr_q0 : r = q₀
      · rw [hr_q0, he_eq]; dsimp only [e_mid]; omega
      · have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hr_q0, hr_d⟩
        have hr_Sa : r ∈ S.erase a_max := Finset.mem_erase.mpr ⟨hr_ne_a, hr_S⟩
        by_contra hgt
        have h1 : 2 * k ≤ P.m.factorization r := by omega
        have h2 : 2 * k ≤ P.m.factorization a_max := le_trans h1 (ha_max r hr_S)
        exact absurd h1 (not_le.mpr (htwo a_max ha_S r hr_Sa h2))
    exact lt_of_lt_of_le
      (hB_nuc n hodd hperf P a_max hα1 (le_of_eq hωk) (Finset.mem_of_mem_erase ha_S) hle_all)
      (le_trans (le_max_left _ _) (le_max_right _ _))

/-- **Theorem 5 (All-`k` Parametric Upgrade `3k → 3k - 6`, ALL `g ≥ 1` — `EffectiveABC + hTV`)**:
For EVERY `4 ≤ k`, under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt`
(ZERO `Poly`, ZERO `JRB`, ALL `g ≥ 1`), every `P.α = 1` odd perfect number with
`omega P.index = k`, `q₀ = q_max`, and `3 * k - 6 ≤ 2 * P.m.factorization q₀` satisfies `n < B`.
At `k = 4`, closes ALL `q₀ = q₄, 3 ≤ e₄` for ALL `g ≥ 1`! -/
theorem lock_c_parametric_k_qmax_3k_sub_6_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (k : ℕ) (hk4 : 4 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = k →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      3 * k - 6 ≤ 2 * P.m.factorization q₀ → n < B := by
  obtain ⟨B_high, hB_high⟩ := lock_c_parametric_k_qmax_3k_zero_poly_of_hirzebruch_vojta K hABC hTV k (by omega)
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC k (4 * k)
  obtain ⟨C_hv, hC_hv_pos, hHV⟩ := hv_elim_g_range_pow_lc4n hTV (2 * k) 24 (by decide)
  let C_abc : ℝ := (K (1 / 24) ^ 24) ^ 2
  let M_q0 : ℝ := C_hv ^ (192 * k - 51) * C_abc ^ 72
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q0
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ k)
  refine ⟨max B_high (max B_nuc B_rad),
    fun n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hq₀_max he_ge ↦ ?_⟩
  by_cases he_high : 3 * k ≤ 2 * P.m.factorization q₀
  · exact lt_of_lt_of_le (hB_high n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hq₀_max he_high)
      (le_max_left _ _)
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_d := q0_mem_index_pf_lc4n hodd hperf P hα1 hq₀_m hp_dvd
  set S := P.index.primeFactors.erase q₀
  have hS_card : S.card = k - 1 := by rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
  by_cases htwo : ∃ a ∈ S, ∃ b ∈ S.erase a,
      4 * k ≤ P.m.factorization a ∧ 4 * k ≤ P.m.factorization b
  · obtain ⟨a, ha_S, b, hb_Sa, hea, heb⟩ := htwo
    have ha_p : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase ha_S)
    have hb_S : b ∈ S := Finset.mem_of_mem_erase hb_Sa
    have hb_p : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hb_S)
    obtain ⟨hrad_le_qk, hR0_le, hRa_le, hRb_le⟩ :=
      rad_div_erase_ab_le_lc4n P hωk hq₀_d hq₀_max ha_S hb_Sa
    -- Step 1: `hv_elim_g_range_pow` at `N = 24` ⇒ `q₀ ^ 23 ≤ C_hv * (a * b) ^ 72`.
    have hq0_23 : (q₀ : ℝ) ^ 23 ≤ C_hv * ((a : ℝ) * (b : ℝ)) ^ 72 := by
      have hhv := hHV (P.m.factorization q₀) (by omega) (by omega) n hodd hperf P q₀
        hα1 (by omega) hq₀_m rfl hp_dvd
      have hR0_r : ((radical P.index / q₀ : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) * (q₀ : ℝ) ^ (k - 3) := by
        simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hR0_le
      have hcomb : (q₀ : ℝ) ^ 23 * (q₀ : ℝ) ^ (72 * (k - 3)) ≤
          (C_hv * ((a : ℝ) * (b : ℝ)) ^ 72) * (q₀ : ℝ) ^ (72 * (k - 3)) := by
        have hL : (q₀ : ℝ) ^ 23 * (q₀ : ℝ) ^ (72 * (k - 3)) = (q₀ : ℝ) ^ (72 * k - 193) := by
          rw [← pow_add]; exact congrArg ((q₀ : ℝ) ^ ·) (by omega)
        rw [hL]
        calc (q₀ : ℝ) ^ (72 * k - 193)
            ≤ (q₀ : ℝ) ^ ((2 * P.m.factorization q₀ - 2) * 24 - 1) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₀_p.one_le) (by omega)
          _ ≤ C_hv * ((radical P.index / q₀ : ℕ) : ℝ) ^ (3 * 24) := hhv
          _ ≤ C_hv * ((a : ℝ) * (b : ℝ) * (q₀ : ℝ) ^ (k - 3)) ^ 72 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR0_r 72) hC_hv_pos.le
          _ = (C_hv * ((a : ℝ) * (b : ℝ)) ^ 72) * (q₀ : ℝ) ^ (72 * (k - 3)) := by
              rw [mul_pow, ← pow_mul, mul_comm (k - 3) 72, mul_assoc]
      exact le_of_mul_le_mul_right hcomb (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) _)
    -- Step 2: `abc(1/24)` on `a, b` ⇒ `(a * b) ^ (192 * k - 51) < C_abc * q₀ ^ (50 * (k - 2))`.
    have hab_bound := abc24_pair_prod_lc4n K hABC hodd hperf P hα1 hq₀_m hp_dvd ha_S hb_S
      (by omega : 2 ≤ 4 * k) hea heb hRa_le hRb_le
    rw [show 48 * (4 * k) - 51 = 192 * k - 51 by omega] at hab_bound
    -- Step 3: Eliminate `a * b` via `(816 * k + 6027) + 72 * (50 * (k - 2)) = 23 * (192 * k - 51)`.
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hC_abc_pos : 0 < C_abc := by dsimp only [C_abc]; positivity
    have hq0_lt : (q₀ : ℝ) < M_q0 := elim_two_pow_le_lt_lc4n
      (Nat.one_le_cast.mpr hq₀_p.one_le)
      (mul_pos (Nat.cast_pos.mpr ha_p.pos) (Nat.cast_pos.mpr hb_p.pos))
      hC_hv_pos hC_abc_pos (by decide) (by omega) (by omega : 1 ≤ 816 * k + 6027)
      (by zify [show 2 ≤ k by omega, show 51 ≤ 192 * k by omega]; ring) hq0_23 hab_bound
    have hq0_nat : q₀ < Q_bd := Nat.cast_lt.mp (lt_trans hq0_lt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ k :=
      le_trans hrad_le_qk (Nat.pow_le_pow_left hq0_nat.le k)
    exact lt_of_lt_of_le (hB_rad n hodd hperf P hrad_le) (le_trans (le_max_right _ _) (le_max_right _ _))
  · -- At most one `r ∈ S` has `4 * k ≤ e_r`, and `2 * e₀ < 3 * k ⇒ e₀ ≤ 4 * k` ⇒ Theorem 2!
    push Not at htwo
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a_max, ha_S, ha_max⟩ := Finset.exists_max_image S P.m.factorization hS_ne
    have hle_all : ∀ r ∈ P.index.primeFactors.erase a_max, P.m.factorization r ≤ 4 * k := fun r hr ↦ by
      have hr_d := Finset.mem_of_mem_erase hr
      have hr_ne_a := Finset.ne_of_mem_erase hr
      by_cases hr_q0 : r = q₀
      · rw [hr_q0]; omega
      · have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hr_q0, hr_d⟩
        have hr_Sa : r ∈ S.erase a_max := Finset.mem_erase.mpr ⟨hr_ne_a, hr_S⟩
        by_contra hgt
        have h1 : 4 * k ≤ P.m.factorization r := by omega
        have h2 : 4 * k ≤ P.m.factorization a_max := le_trans h1 (ha_max r hr_S)
        exact absurd h1 (not_le.mpr (htwo a_max ha_S r hr_Sa h2))
    exact lt_of_lt_of_le
      (hB_nuc n hodd hperf P a_max hα1 (le_of_eq hωk) (Finset.mem_of_mem_erase ha_S) hle_all)
      (le_trans (le_max_left _ _) (le_max_right _ _))

/-! ### Block 3 — Complete `ω(d) = 4` Nuclear Sweep across ALL 4 Generator Positions -/

/-- **Theorem 6 (`ω(d) = 4, ALL g ≥ 1, q₀ ∈ {q₁, q₂}, 2 ≤ e₃` — 100% Closed, `EffectiveABC` ALONE)**:
Closes 100% of `q₀ ∈ {q₁, q₂} ∧ 2 ≤ e₃` for ALL `g ≥ 1` under `EffectiveABCConjectureStmt K`
ALONE (ZERO `hTV`, ZERO `Poly`, ZERO `JRB`), forcing `e₃ = 1 ∧ e₄ = 1` above `B`. -/
theorem lock_c_omega_four_all_g_q1_q2_e3_ge2_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (q₀ = q₁ ∨ q₀ = q₂) →
      2 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_e3, hB_e3⟩ := lock_c_omega_four_q1_q2_e3_ge3_closed_of_effective_abc K hABC
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC 4 11
  let K96 : ℝ := K (1 / 96) ^ 96
  let K288 : ℝ := K (1 / 96) ^ 288
  let R₁ : ℝ := K288 ^ 1 * K96 ^ 1 * K96 ^ 6 * K96 ^ 11
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R₁
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max (max B_e4 B_e3) (max B_nuc B_rad),
    fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12 he3_2 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hq0_lt4 : q₀ < q₄ := by rcases hq0_12 with rfl | rfl <;> omega
  by_cases he4_2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₀ q₄ hα1 hrad.1 hq₀_m hp_dvd hq₄_d hq4_max hq0_lt4 he4_2)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4n P hq₄_d).2; omega
  by_cases he3_3 : 3 ≤ P.m.factorization q₃
  · exact lt_of_lt_of_le
      ((hB_e3 n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hq0_12).1 he3_3)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have he3_eq2 : P.m.factorization q₃ = 2 := by omega
  by_cases he1_le11 : P.m.factorization q₁ ≤ 11
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₂, P.m.factorization r ≤ 11 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₂ hα1 (le_of_eq hrad.1) hq₂_d hle)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  by_cases he2_le11 : P.m.factorization q₂ ≤ 11
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₁, P.m.factorization r ≤ 11 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₁ hα1 (le_of_eq hrad.1) hq₁_d hle)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  -- Remaining case: `e₄ = 1, e₃ = 2, 12 ≤ e₁, 12 ≤ e₂`, LP at `N = 96`, `w = (1, 1, 6, 11)`.
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hq3_286 : (q₃ : ℝ) ^ 286 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hq3_ne : q₃ ≠ q₀ := by rcases hq0_12 with rfl | rfl <;> omega
    have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₃_d hq3_ne
    rw [he3_eq2, show (2 * 2 - 1) * 96 - 2 = 286 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hq4_94 : (q₄ : ℝ) ^ 94 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₄_d hq0_lt4.ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.2] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hrad_le_R1 : (radical P.index : ℝ) ≤ R₁ := by
    rw [hrad_r]
    rcases hq0_12 with rfl | rfl
    · have hq1_1768 : (q₀ : ℝ) ^ 1768 ≤ K288 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
        have hraw := elim_g_abc96_lc4n K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
        rw [hrad.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 1768 ≤ _)) hraw
        simpa only [K288, Nat.cast_mul] using h1.le
      have hq2_2206 : (q₂ : ℝ) ^ 2206 ≤ K96 * ((q₀ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
        have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₂_d h12.ne'
        rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 2206 ≤ _)) hraw
        simpa only [K96, Nat.cast_mul] using h1.le
      exact lp_dual4_ordered_bound_lc4n
        (w₁ := 1) (w₂ := 1) (w₃ := 6) (w₄ := 11)
        (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 22) (m₂ := 266) (m₃ := 261) (m₄ := 64)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_1768) (fun _ ↦ hq2_2206) (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
    · have hq1_2206 : (q₁ : ℝ) ^ 2206 ≤ K96 * ((q₀ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
        have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd hq₁_d h12.ne
        rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 2206 ≤ _)) hraw
        simpa only [K96, Nat.cast_mul] using h1.le
      have hq2_1768 : (q₀ : ℝ) ^ 1768 ≤ K288 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
        have hraw := elim_g_abc96_lc4n K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
        rw [hrad.2.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 1768 ≤ _)) hraw
        simpa only [K288, Nat.cast_mul] using h1.le
      have hlp := lp_dual4_ordered_bound_lc4n
        (w₁ := 1) (w₂ := 1) (w₃ := 6) (w₄ := 11)
        (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 266) (m₂ := 22) (m₃ := 261) (m₄ := 64)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_2206) (fun _ ↦ hq2_1768) (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
      exact le_trans hlp (le_of_eq (by dsimp only [R₁]; ring))
  exact lt_of_lt_of_le
    (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hrad_le_R1 hR_nat))))
    (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **Theorem 7 (`ω(d) = 4, ALL g ≥ 1, q₀ = q₃, 3 ≤ e₃` — 100% Closed, `EffectiveABC + hTV`)**:
Closes 100% of `q₀ = q₃ ∧ 3 ≤ e₃` for ALL `g ≥ 1` under `EffectiveABCConjectureStmt K` and
`TruncatedVojtaSigmaSurfaceStmt` (ZERO `Poly`, ZERO `JRB`), forcing `e₃ ≤ 2 ∧ e₄ = 1` above `B`. -/
theorem lock_c_omega_four_all_g_q3_e3_ge3_closed_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      3 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC 4 20
  obtain ⟨C_hv48, _, hHV48⟩ := hv_elim_g_range_pow_lc4n hTV 10 48 (by decide)
  let K96 : ℝ := K (1 / 96) ^ 96
  let K288 : ℝ := K (1 / 96) ^ 288
  let K48 : ℝ := K (1 / 48) ^ 48
  let R₁ : ℝ := K288 ^ 3 * K96 ^ 10
  let R₂ : ℝ := K48 ^ 1 * K48 ^ 1 * C_hv48 ^ 6 * K48 ^ 21
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R₁ R₂)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max (max B_e4 B_nuc) B_rad,
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd he3_ge3 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₃ q₄ hα1 hrad.1 hq₃_m hp_dvd hq₄_d hq4_max h34 he4_2)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4n P hq₄_d).2; omega
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max R₁ R₂ → n < max (max B_e4 B_nuc) B_rad := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_max_right _ _)
  -- Branch 1: `11 ≤ e₃` via `elim_g_abc96`, `w = (0, 0, 3, 10)`.
  by_cases he3_11 : 11 ≤ P.m.factorization q₃
  · have hq3_1580 : (q₃ : ℝ) ^ 1580 ≤ K288 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 291 := by
      have hraw := elim_g_abc96_lc4n K hABC hodd hperf P hα1 hq₃_m hp_dvd (by omega)
      rw [hrad.2.2.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega : 1580 ≤ _)) hraw
      simpa only [K288, Nat.cast_mul] using h1.le
    have hq4_94 : (q₄ : ℝ) ^ 94 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
      have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
      rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
        hrad.2.2.2.2.2] at hraw
      simpa only [K96, Nat.cast_mul] using hraw.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4n (A₁ := 1) (A₂ := 1) (B₁ := 1) (B₂ := 1)
      (C₁ := 1) (C₂ := 1) (w₁ := 0) (w₂ := 0) (w₃ := 3) (w₄ := 10)
      (u₁ := 1844) (u₂ := 3688) (u₃ := 0) (m₁ := 1) (m₂ := 1) (m₃ := 82) (m₄ := 67)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ hq3_1580) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_max_left _ _)
  -- Branch 2: `3 ≤ e₃ ≤ 10`: `e₁ ≤ 20 ∨ e₂ ≤ 20` via Theorem 2; else `HV(1/96)` + `abc(1/48)`.
  by_cases he1_le20 : P.m.factorization q₁ ≤ 20
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₂, P.m.factorization r ≤ 20 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₂ hα1 (le_of_eq hrad.1) hq₂_d hle)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  by_cases he2_le20 : P.m.factorization q₂ ≤ 20
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₁, P.m.factorization r ≤ 20 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₁ hα1 (le_of_eq hrad.1) hq₁_d hle)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hq1_1966 : (q₁ : ℝ) ^ 1966 ≤ K48 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd
      hq₁_d (lt_trans h12 h23).ne
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad.2.2.1] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 1966 ≤ _)) hraw
    simpa only [K48, Nat.cast_mul] using h1.le
  have hq2_1966 : (q₂ : ℝ) ^ 1966 ≤ K48 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd
      hq₂_d h23.ne
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad.2.2.2.1] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 1966 ≤ _)) hraw
    simpa only [K48, Nat.cast_mul] using h1.le
  have hq3_191 : (q₃ : ℝ) ^ 191 ≤ C_hv48 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 144 := by
    have hraw := hHV48 (P.m.factorization q₃) (by omega) (by omega) n hodd hperf P q₃
      hα1 (by omega) hq₃_m rfl hp_dvd
    rw [hrad.2.2.2.2.1, show 3 * 48 = 144 by decide] at hraw
    have h1 := le_trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega : 191 ≤ _)) hraw
    simpa only [Nat.cast_mul] using h1
  have hq4_46 : (q₄ : ℝ) ^ 46 ≤ K48 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 49 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
    rw [he4_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
      hrad.2.2.2.2.2] at hraw
    simpa only [K48, Nat.cast_mul] using hraw.le
  refine hclose_rad ?_; rw [hrad_r]
  have hlp := lp_dual4_ordered_bound_lc4n
    (w₁ := 1) (w₂ := 1) (w₃ := 6) (w₄ := 21)
    (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 24) (m₂ := 24) (m₃ := 19) (m₄ := 4)
    hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ hq1_1966) (fun _ ↦ hq2_1966) (fun _ ↦ hq3_191) (fun _ ↦ hq4_46)
  exact le_trans hlp (le_max_right _ _)

/-- **Theorem 8 (`ω(d) = 4, ALL g ≥ 1, q₀ = q₄, e₄ = 2, 2 ≤ e₃` — 100% Closed, `EffectiveABC + hTV`)**:
Closes 100% of `q₀ = q₄ ∧ e₄ = 2 ∧ 2 ≤ e₃` for ALL `g ≥ 1` under `EffectiveABCConjectureStmt K`
and `TruncatedVojtaSigmaSurfaceStmt` (ZERO `Poly`, ZERO `JRB`), forcing `e₃ = 1` above `B`. -/
theorem lock_c_omega_four_all_g_q4_e4_two_e3_ge2_closed_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      P.m.factorization q₄ = 2 → 2 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC 4 51
  obtain ⟨C_hv48, _, hHV48⟩ := hv_elim_g_range_pow_lc4n hTV 2 48 (by decide)
  obtain ⟨C_hv96, _, hHV96⟩ := hv_elim_g_range_pow_lc4n hTV 2 96 (by decide)
  let K48 : ℝ := K (1 / 48) ^ 48
  let K96 : ℝ := K (1 / 96) ^ 96
  let R₁ : ℝ := K48 ^ 1 * K48 ^ 10 * C_hv48 ^ 6
  let R₂ : ℝ := K96 ^ 1 * K96 ^ 13 * K96 ^ 26 * C_hv96 ^ 21
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R₁ R₂)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_nuc B_rad,
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd he4_2 he3_ge2 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max R₁ R₂ → n < max B_nuc B_rad := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_max_right _ _)
  -- Branch 1: `3 ≤ e₃` at `N = 48`.
  by_cases he3_ge3 : 3 ≤ P.m.factorization q₃
  · have hq3_238 : (q₃ : ℝ) ^ 238 ≤ K48 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 49 := by
      have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₄_m hp_dvd hq₃_d h34.ne
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad.2.2.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega : 238 ≤ _)) hraw
      simpa only [K48, Nat.cast_mul] using h1.le
    have hq4_95 : (q₄ : ℝ) ^ 95 ≤ C_hv48 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 144 := by
      have hraw := hHV48 2 (by decide) (by decide) n hodd hperf P q₄ hα1 (by omega) hq₄_m he4_2 (he4_2 ▸ hp_dvd)
      rw [show (2 * 2 - 2) * 48 - 1 = 95 by decide, show 3 * 48 = 144 by decide, hrad.2.2.2.2.2] at hraw
      simpa only [Nat.cast_mul] using hraw
    by_cases he1_15 : 15 ≤ P.m.factorization q₁
    · have hq1_1390 : (q₁ : ℝ) ^ 1390 ≤ K48 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 49 := by
        have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
          hq₁_d (lt_trans h12 (lt_trans h23 h34)).ne
        rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 1390 ≤ _)) hraw
        simpa only [K48, Nat.cast_mul] using h1.le
      refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4n (A₂ := 1) (B₂ := 1) (C₂ := 1)
        (w₁ := 1) (w₂ := 0) (w₃ := 10) (w₄ := 6)
        (u₁ := 0) (u₂ := 1404) (u₃ := 0) (m₁ := 36) (m₂ := 1) (m₃ := 63) (m₄ := 31)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_1390) (fun h ↦ absurd h (by decide)) (fun _ ↦ hq3_238) (fun _ ↦ hq4_95)
      simp only [pow_zero, mul_one] at hlp
      exact le_trans hlp (le_max_left _ _)
    by_cases he2_15 : 15 ≤ P.m.factorization q₂
    · have hq2_1390 : (q₂ : ℝ) ^ 1390 ≤ K48 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 49 := by
        have hraw := abc_nongen_erase_rad_lc4n K hABC 48 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
          hq₂_d (lt_trans h23 h34).ne
        rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, hrad.2.2.2.1] at hraw
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 1390 ≤ _)) hraw
        simpa only [K48, Nat.cast_mul] using h1.le
      refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4n (A₁ := 1) (B₁ := 1) (C₁ := 1)
        (w₁ := 0) (w₂ := 1) (w₃ := 10) (w₄ := 6)
        (u₁ := 1404) (u₂ := 1404) (u₃ := 0) (m₁ := 1) (m₂ := 36) (m₃ := 63) (m₄ := 31)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_1390) (fun _ ↦ hq3_238) (fun _ ↦ hq4_95)
      simp only [pow_zero, one_mul] at hlp
      exact le_trans hlp (le_max_left _ _)
    have hle : ∀ r ∈ P.index.primeFactors.erase q₃, P.m.factorization r ≤ 51 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₃ hα1 (le_of_eq hrad.1) hq₃_d hle) (le_max_left _ _)
  -- Branch 2: `e₃ = 2` at `N = 96`: `e₂ ≤ 3` or `e₁ ≤ 51` via Theorem 2; else `w = (1, 13, 26, 21)`.
  have he3_eq2 : P.m.factorization q₃ = 2 := by omega
  by_cases he2_le3 : P.m.factorization q₂ ≤ 3
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₁, P.m.factorization r ≤ 51 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₁ hα1 (le_of_eq hrad.1) hq₁_d hle) (le_max_left _ _)
  by_cases he1_le51 : P.m.factorization q₁ ≤ 51
  · have hle : ∀ r ∈ P.index.primeFactors.erase q₂, P.m.factorization r ≤ 51 := fun r hr ↦ by
      have hne := Finset.ne_of_mem_erase hr
      have hd := Finset.mem_of_mem_erase hr
      rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₂ hα1 (le_of_eq hrad.1) hq₂_d hle) (le_max_left _ _)
  have hq1_9886 : (q₁ : ℝ) ^ 9886 ≤ K96 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
      hq₁_d (lt_trans h12 (lt_trans h23 h34)).ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.1] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 9886 ≤ _)) hraw
    simpa only [K96, Nat.cast_mul] using h1.le
  have hq2_670 : (q₂ : ℝ) ^ 670 ≤ K96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
      hq₂_d (lt_trans h23 h34).ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.1] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 670 ≤ _)) hraw
    simpa only [K96, Nat.cast_mul] using h1.le
  have hq3_286 : (q₃ : ℝ) ^ 286 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4n K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd hq₃_d h34.ne
    rw [he3_eq2, show (2 * 2 - 1) * 96 - 2 = 286 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hq4_191 : (q₄ : ℝ) ^ 191 ≤ C_hv96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 288 := by
    have hraw := hHV96 2 (by decide) (by decide) n hodd hperf P q₄ hα1 (by omega) hq₄_m he4_2 (he4_2 ▸ hp_dvd)
    rw [show (2 * 2 - 2) * 96 - 1 = 191 by decide, show 3 * 96 = 288 by decide, hrad.2.2.2.2.2] at hraw
    simpa only [Nat.cast_mul] using hraw
  refine hclose_rad ?_; rw [hrad_r]
  have hlp := lp_dual4_ordered_bound_lc4n
    (w₁ := 1) (w₂ := 13) (w₃ := 26) (w₄ := 21)
    (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 55) (m₂ := 43) (m₃ := 30) (m₄ := 131)
    hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ hq1_9886) (fun _ ↦ hq2_670) (fun _ ↦ hq3_286) (fun _ ↦ hq4_191)
  exact le_trans hlp (le_max_right _ _)

/-- **Theorem 9 (`ω(d) = 4, g = 1, q₀ = q₃, 2 ≤ e₃` — 100% Closed, `EffectiveABC` ALONE)**:
Combines `lock_c_omega_four_g1_master_synthesis` with Theorem 2 `(4, 3)` to close 100% of
`q₀ = q₃ ∧ 2 ≤ e₃` at `g = 1` under `EffectiveABCConjectureStmt K` ALONE. -/
theorem lock_c_omega_four_g1_q3_e3_ge2_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      eulerGeneratorCofactor P q₃ = 1 →
      2 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨B_g1, hB_g1⟩ := lock_c_omega_four_g1_master_synthesis K hABC
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_at_most_one_unbounded_exp_closed_of_abc K hABC 4 3
  refine ⟨max B_g1 B_nuc,
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 he3_2 ↦ ?_⟩
  by_cases hlt : n < B_g1
  · exact lt_of_lt_of_le hlt (le_max_left _ _)
  have hBg1_le : B_g1 ≤ n := by omega
  have hres := (hB_g1 n hodd hperf P q₁ q₂ q₃ q₄ q₃ hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 hBg1_le).2
  have hwalls : P.m.factorization q₄ = 1 ∧ P.m.factorization q₃ = 2 ∧ P.m.factorization q₂ ≤ 3 := by
    rcases hres with ⟨h34', _⟩ | ⟨_, he4_1, h1 | ⟨he3_eq2, he2_le3⟩⟩ | ⟨h32', _⟩ | ⟨h31', _⟩
    · omega
    · omega
    · exact ⟨he4_1, he3_eq2, he2_le3⟩
    · omega
    · omega
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hle : ∀ r ∈ P.index.primeFactors.erase q₁, P.m.factorization r ≤ 3 := fun r hr ↦ by
    have hne := Finset.ne_of_mem_erase hr
    have hd := Finset.mem_of_mem_erase hr
    rw [hpf] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  exact lt_of_lt_of_le (hB_nuc n hodd hperf P q₁ hα1 (le_of_eq hrad.1) hq₁_d hle) (le_max_right _ _)

/-! ### Block 4 — Two Capstone Syntheses + Anti-Spoof & Exact Margin Filter -/

private theorem two_unb_in_q1_q2_lc4n {q₁ q₂ q₃ q₄ E M : ℕ} {f : ℕ → ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hf3 : f q₃ ≤ M) (hf4 : f q₄ ≤ M)
    (h : ∃ a ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ).erase a,
      max E M < f a ∧ max E M < f b) :
    E < f q₁ ∧ E < f q₂ := by
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := h
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hb' : b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ) := Finset.mem_of_mem_erase hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;> omega

private theorem two_unb_in_q1_q2_q3_lc4n {q₁ q₂ q₃ q₄ E M : ℕ} {f : ℕ → ℕ}
    (hf4 : f q₄ ≤ M)
    (h : ∃ a ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ).erase a,
      max E M < f a ∧ max E M < f b) :
    ∃ a ∈ ({q₁, q₂, q₃} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a,
      E < f a ∧ E < f b := by
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := h
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hb' : b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ) := Finset.mem_of_mem_erase hb
  have ha_ne4 : a ≠ q₄ := fun h4 ↦ by rw [h4] at hfa; omega
  have hb_ne4 : b ≠ q₄ := fun h4 ↦ by rw [h4] at hfb; omega
  have ha3 : a ∈ ({q₁, q₂, q₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> tauto
  have hb3 : b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a := by
    refine Finset.mem_erase.mpr ⟨hba, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb' ⊢
    rcases hb' with rfl | rfl | rfl | rfl <;> tauto
  exact ⟨a, ha3, b, hb3, by omega, by omega⟩

/-- **Theorem 10 (`ω(d) = 4, g = 1` Nuclear Master Synthesis — `EffectiveABC` ALONE)**:
Under `EffectiveABCConjectureStmt K` ALONE (ZERO `hTV`, ZERO `Poly`, ZERO `JRB`), for EVERY
`E : ℕ`, above an explicit `B`, every `P.α = 1, ω(d) = 4, g = 1` odd perfect number satisfies
`¬ (q₀ ∣ P.s)` and EITHER:
- `q₀ = q₄ ∧ e₄ = 1` with TWO distinct primes in `{q₁, q₂, q₃}` having `E < e`, OR
- `q₀ ∈ {q₁, q₂, q₃} ∧ e₃ = 1 ∧ e₄ = 1 ∧ E < e₁ ∧ E < e₂`! -/
theorem lock_c_omega_four_g1_nuclear_master_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (E : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      eulerGeneratorCofactor P q₀ = 1 → B ≤ n →
      ¬ (q₀ ∣ P.s) ∧
      ((q₀ = q₄ ∧ P.m.factorization q₄ = 1 ∧
        ∃ a ∈ ({q₁, q₂, q₃} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a,
          E < P.m.factorization a ∧ E < P.m.factorization b) ∨
       ((q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃) ∧
        P.m.factorization q₃ = 1 ∧ P.m.factorization q₄ = 1 ∧
        E < P.m.factorization q₁ ∧ E < P.m.factorization q₂)) := by
  obtain ⟨B_g1, hB_g1⟩ := lock_c_omega_four_g1_master_synthesis K hABC
  obtain ⟨B_q4, hB_q4⟩ := lock_c_parametric_k_qmax_g1_k_closed_of_effective_abc K hABC 4 (by decide)
  obtain ⟨B_q12, hB_q12⟩ := lock_c_omega_four_all_g_q1_q2_e3_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_q3, hB_q3⟩ := lock_c_omega_four_g1_q3_e3_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_2u, hB_2u⟩ := lock_c_general_k_two_unbounded_exps_forced_of_abc K hABC 4 (max E 1) (by decide)
  let B : ℕ := max (max B_g1 B_q4) (max (max B_q12 B_q3) B_2u)
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 hBn ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have he3_pos : 1 ≤ P.m.factorization q₃ := (prime_mem_m_of_mem_index_lc4n P hq₃_d).2
  have he4_pos : 1 ≤ P.m.factorization q₄ := (prime_mem_m_of_mem_index_lc4n P hq₄_d).2
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have h2u := hB_2u n hodd hperf P hα1 hrad.1 (by omega)
  rw [hpf] at h2u
  have hg1_res := hB_g1 n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 (by omega)
  refine ⟨hg1_res.1, ?_⟩
  rcases hg1_res.2 with ⟨rfl, _⟩ | ⟨rfl, he4_1, _⟩ | ⟨rfl, he4_1, _⟩ | ⟨rfl, he4_1, _⟩
  · -- `q₀ = q₄`
    have he4_1 : P.m.factorization q₀ = 1 := by
      by_contra hne1
      have hlt := hB_q4 n hodd hperf P q₀ hα1 hrad.1 hq₀_m hp_dvd hg1 hq4_max (by omega)
      omega
    exact Or.inl ⟨rfl, he4_1, two_unb_in_q1_q2_q3_lc4n (by omega) h2u⟩
  · -- `q₀ = q₃`
    have he3_1 : P.m.factorization q₀ = 1 := by
      by_contra hne1
      have hlt := hB_q3 n hodd hperf P q₁ q₂ q₀ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr ⟨Or.inr (Or.inr rfl), he3_1, he4_1, hE1, hE2⟩
  · -- `q₀ = q₂`
    have he3_1 : P.m.factorization q₃ = 1 := by
      by_contra hne1
      have hlt := hB_q12 n hodd hperf P q₁ q₀ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd (Or.inr rfl) (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr ⟨Or.inr (Or.inl rfl), he3_1, he4_1, hE1, hE2⟩
  · -- `q₀ = q₁`
    have he3_1 : P.m.factorization q₃ = 1 := by
      by_contra hne1
      have hlt := hB_q12 n hodd hperf P q₀ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd (Or.inl rfl) (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr ⟨Or.inl rfl, he3_1, he4_1, hE1, hE2⟩

/-- **Theorem 11 (`ω(d) = 4, ALL g ≥ 1` Nuclear Master Synthesis — `EffectiveABC + hTV`)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt` (ALL `g ≥ 1`, ZERO `Poly`,
ZERO `JRB`), for EVERY `E : ℕ`, above an explicit `B`, every `P.α = 1, ω(d) = 4` odd perfect number
collapses into one of 4 ultra-thin nuclear walls with TWO unbounded exponents `> E`. -/
theorem lock_c_omega_four_all_g_nuclear_master_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (E : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      B ≤ n →
      (q₀ = q₄ ∧ P.m.factorization q₄ = 1 ∧
        ∃ a ∈ ({q₁, q₂, q₃} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a,
          E < P.m.factorization a ∧ E < P.m.factorization b) ∨
      (q₀ = q₄ ∧ P.m.factorization q₄ = 2 ∧ P.m.factorization q₃ = 1 ∧
        E < P.m.factorization q₁ ∧ E < P.m.factorization q₂) ∨
      (q₀ = q₃ ∧ (P.m.factorization q₃ = 1 ∨ P.m.factorization q₃ = 2) ∧
        P.m.factorization q₄ = 1 ∧
        E < P.m.factorization q₁ ∧ E < P.m.factorization q₂) ∨
      ((q₀ = q₁ ∨ q₀ = q₂) ∧ P.m.factorization q₃ = 1 ∧ P.m.factorization q₄ = 1 ∧
        E < P.m.factorization q₁ ∧ E < P.m.factorization q₂) := by
  obtain ⟨B_q4_ge3, hB_q4_ge3⟩ := lock_c_parametric_k_qmax_3k_sub_6_zero_poly_of_hirzebruch_vojta K hABC hTV 4 (by decide)
  obtain ⟨B_q4_2, hB_q4_2⟩ := lock_c_omega_four_all_g_q4_e4_two_e3_ge2_closed_zero_poly K hABC hTV
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_q3, hB_q3⟩ := lock_c_omega_four_all_g_q3_e3_ge3_closed_zero_poly K hABC hTV
  obtain ⟨B_q12, hB_q12⟩ := lock_c_omega_four_all_g_q1_q2_e3_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_2u, hB_2u⟩ := lock_c_general_k_two_unbounded_exps_forced_of_abc K hABC 4 (max E 2) (by decide)
  let B : ℕ := max (max (max B_q4_ge3 B_q4_2) (max B_e4 B_q3)) (max B_q12 B_2u)
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hBn ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4n P h12 h23 h34 hpf
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have he3_pos : 1 ≤ P.m.factorization q₃ := (prime_mem_m_of_mem_index_lc4n P hq₃_d).2
  have he4_pos : 1 ≤ P.m.factorization q₄ := (prime_mem_m_of_mem_index_lc4n P hq₄_d).2
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have h2u := hB_2u n hodd hperf P hα1 hrad.1 (by omega)
  rw [hpf] at h2u
  have hq₀_d := q0_mem_index_pf_lc4n hodd hperf P hα1 hq₀_m hp_dvd
  rw [hpf] at hq₀_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀_d
  rcases hq₀_d with rfl | rfl | rfl | rfl
  · -- `q₀ = q₁`
    have he4_1 : P.m.factorization q₄ = 1 := by
      by_contra hne1
      have hlt := hB_e4 n hodd hperf P q₀ q₄ hα1 hrad.1 hq₀_m hp_dvd hq₄_d hq4_max
        (lt_trans h12 (lt_trans h23 h34)) (by omega)
      omega
    have he3_1 : P.m.factorization q₃ = 1 := by
      by_contra hne1
      have hlt := hB_q12 n hodd hperf P q₀ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd (Or.inl rfl) (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, he3_1, he4_1, hE1, hE2⟩))
  · -- `q₀ = q₂`
    have he4_1 : P.m.factorization q₄ = 1 := by
      by_contra hne1
      have hlt := hB_e4 n hodd hperf P q₀ q₄ hα1 hrad.1 hq₀_m hp_dvd hq₄_d hq4_max
        (lt_trans h23 h34) (by omega)
      omega
    have he3_1 : P.m.factorization q₃ = 1 := by
      by_contra hne1
      have hlt := hB_q12 n hodd hperf P q₁ q₀ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd (Or.inr rfl) (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, he3_1, he4_1, hE1, hE2⟩))
  · -- `q₀ = q₃`
    have he4_1 : P.m.factorization q₄ = 1 := by
      by_contra hne1
      have hlt := hB_e4 n hodd hperf P q₀ q₄ hα1 hrad.1 hq₀_m hp_dvd hq₄_d hq4_max h34 (by omega)
      omega
    have he3_le2 : P.m.factorization q₀ ≤ 2 := by
      by_contra hgt2
      have hlt := hB_q3 n hodd hperf P q₁ q₂ q₀ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd (by omega)
      omega
    obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, he4_1, hE1, hE2⟩))
  · -- `q₀ = q₄`
    have he4_le2 : P.m.factorization q₀ ≤ 2 := by
      by_contra hgt2
      have hlt := hB_q4_ge3 n hodd hperf P q₀ hα1 hrad.1 hq₀_m hp_dvd hq4_max (by omega)
      omega
    rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2) with he4_1 | he4_2
    · exact Or.inl ⟨rfl, he4_1, two_unb_in_q1_q2_q3_lc4n (by omega) h2u⟩
    · have he3_1 : P.m.factorization q₃ = 1 := by
        by_contra hne1
        have hlt := hB_q4_2 n hodd hperf P q₁ q₂ q₃ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd he4_2 (by omega)
        omega
      obtain ⟨hE1, hE2⟩ := two_unb_in_q1_q2_lc4n h12 h23 h34 (by omega) (by omega) h2u
      exact Or.inr (Or.inl ⟨rfl, he4_2, he3_1, hE1, hE2⟩)

/-- **Theorem 12 (Anti-Spoof & Pure-`ℕ` Margin Certificate for Nuclear `ω(d) = 4` Zero-`Poly` Sweep)**:
Certifies Descartes' spoof (`22021 = 19^2 * 61`), Voight's negative spoof (`-127`),
`819 = 3^2 * 7 * 13`, `σ 1 (3^4) = 11^2`, Hirzebruch self-intersections (`8, 12`), BOTH all-`k`
parametric identities (`k + 2 → k` and `3k → 3k - 6`), and ALL 7 ordered LP weight certificates! -/
theorem descartes_and_voight_omega4_nuclear_closure_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    819 = 3 ^ 2 * 7 * 13 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧
    hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
    hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 ∧
    -- Both all-`k` (`4 ≤ k`) parametric upgrade identities
    ((∀ k : ℕ, 4 ≤ k → (1008 * k + 1227) + 24 * (50 * (k - 2)) = 23 * (96 * k - 51)) ∧
     (∀ k : ℕ, 4 ≤ k → (816 * k + 6027) + 72 * (50 * (k - 2)) = 23 * (192 * k - 51))) ∧
    -- LP 1 & LP 2: Thm 6 (`q₀ = q₁` and `q₀ = q₂`, `N = 96`, `w = (1, 1, 6, 11)`)
    ((22 + (1 * 97 + 6 * 97 + 11 * 97) = 1 * 1768 ∧
      266 + (1 * 291 + 6 * 97 + 11 * 97) = 1 * 2206 ∧
      261 + (1 * 291 + 1 * 97 + 11 * 97) = 6 * 286 ∧
      64 + (1 * 291 + 1 * 97 + 6 * 97) = 11 * 94) ∧
     (266 + (1 * 291 + 6 * 97 + 11 * 97) = 1 * 2206 ∧
      22 + (1 * 97 + 6 * 97 + 11 * 97) = 1 * 1768 ∧
      261 + (1 * 97 + 1 * 291 + 11 * 97) = 6 * 286 ∧
      64 + (1 * 97 + 1 * 291 + 6 * 97) = 11 * 94)) ∧
    -- LP 3 & LP 4: Thm 7 (`q₀ = q₃`, `11 ≤ e₃` & `3 ≤ e₃ ≤ 10`)
    ((1 + (3 * 291 + 10 * 97) = 1844 ∧
      1 + (3 * 291 + 10 * 97) + 1844 = 3688 ∧
      82 + 10 * 97 + 3688 = 3 * 1580 ∧
      67 + 3 * 291 = 10 * 94) ∧
     (24 + (1 * 49 + 6 * 144 + 21 * 49) = 1 * 1966 ∧
      24 + (1 * 49 + 6 * 144 + 21 * 49) = 1 * 1966 ∧
      19 + (1 * 49 + 1 * 49 + 21 * 49) = 6 * 191 ∧
      4 + (1 * 49 + 1 * 49 + 6 * 144) = 21 * 46)) ∧
    -- LP 5, LP 6 & LP 7: Thm 8 (`q₀ = q₄, e₄ = 2`, `3 ≤ e₃` [`15 ≤ e₁` & `15 ≤ e₂`] & `e₃ = 2`)
    ((36 + (10 * 49 + 6 * 144) = 1 * 1390 ∧
      1 + (1 * 49 + 10 * 49 + 6 * 144) = 1404 ∧
      63 + (1 * 49 + 6 * 144) + 1404 = 10 * 238 ∧
      31 + (1 * 49 + 10 * 49) = 6 * 95) ∧
     (1 + (1 * 49 + 10 * 49 + 6 * 144) = 1404 ∧
      36 + (10 * 49 + 6 * 144) + 1404 = 1 * 1390 + 1404 ∧
      63 + (1 * 49 + 6 * 144) + 1404 = 10 * 238 ∧
      31 + (1 * 49 + 10 * 49) = 6 * 95) ∧
     (55 + (13 * 97 + 26 * 97 + 21 * 288) = 1 * 9886 ∧
      43 + (1 * 97 + 26 * 97 + 21 * 288) = 13 * 670 ∧
      30 + (1 * 97 + 13 * 97 + 21 * 288) = 26 * 286 ∧
      131 + (1 * 97 + 13 * 97 + 26 * 97) = 21 * 191)) := by
  have h := descartes_and_voight_hirzebruch_filter
  have hσ34 : σ 1 (3 ^ 4) = 11 ^ 2 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    by norm_num, hσ34, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun k hk ↦ by zify [show 2 ≤ k by omega, show 51 ≤ 96 * k by omega]; ring,
      fun k hk ↦ by zify [show 2 ≤ k by omega, show 51 ≤ 192 * k by omega]; ring⟩
  · norm_num
  · norm_num
  · norm_num

end Strategy.Proofs
