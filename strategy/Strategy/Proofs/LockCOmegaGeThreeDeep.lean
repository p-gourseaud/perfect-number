module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.LockCOmegaTwoDeep
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
# Deep Residual Lock C (`3 ≤ ω(d)` & `5 ≤ α ∧ p^α < m`, `T9` — Passes 1 & 2)

Complete Lean 4 formalization (`v4.37.0`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero `instance` [`IMP-06`]):

- **Block 0**: private helpers (`_lc3`);
- **Block 1 (`T1–T2`)**:
  - `nielsen_bridge_and_alpha_ge_five_small_euler_bounds`: universal Nielsen bridge, unconditional
    lower-bound strengthening `1575289 ≤ P.index` on `hResC_alpha_ge5`, and *abc* + Nielsen couplings
    without `P.m < P.p ^ P.α` or `1 ≤ K`;
  - `alpha_one_universal_m0_and_omega_ge_three_radical_bounds`: universal unconditional lower-bound
    strengthenings `3315 ≤ m₀`, `10989227 ≤ P.index`, specializations `e₀ = 1` (`49725 ≤ m₀`),
    `e₀ = 2` (`9945 ≤ m₀`), and `3 ≤ ω(d) → 345 ≤ rad(d)` (100% `ℕ`);
- **Block 2 (`T3–T4`)**:
  - `alpha_one_cofactor_lte_decomposition_and_small_rigidity`: exact LTE decomposition
    `g = g_ram * g_unram` via the `q₀ % r = 1` split, universal `e₀ = 1` obstruction, and complete
    rigidity for the Fermat primes `g = 3` and `g = 5` (100% `ℕ / ZMod`);
  - `alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds`: *abc* refinement `R₀'`,
    parametric master bound `(c, j, E₀)`, and Nagell–Ljunggren *abc* bound at `ε = 1 / 24`;
- **Block 3 (`IsLockCOmegaThreeCaptured`, `T5–T6`)**:
  - `IsLockCOmegaThreeCaptured` (`@[expose]`): captured `ω(d) = 3` stratum (`4 ≤ e₀` or
    `e₀ = 3` under `1 < g`, `P.s ≤ q₀`, `q₁ ∣ (q₀ - 1) * P.v`, `q₂ ∣ (q₀ - 1) * P.v`, or
    `¬ q₀ ∣ σ 1 (q₂ ^ (2 * e₂))`);
  - `alpha_one_omega_three_and_parametric_k_effective_abc_bounds`: envelope `rad(d) < 9^21 * M₀^17`
    and parametric closure for every `ω(d) = k ≥ 2` whenever `k + 4 ≤ 2 * e₀`;
  - `lock_c_omega_ge_three_captured_finite_of_abc`: 4-variant finiteness (`EffectiveABC`, `ABC`,
    `NTermABC`, `BakerExplicitABC`);
- **Block 4 (`T7–T8`)**:
  - `close_lock_c_residual_strata_of_effective_abc`: effective anti-`IMP-12` reduction tightening
    the 3 residual locks of Lock C (`hResC_alpha_ge5`, `hResC_omega_ge3_g1`, `hResC_omega_ge3_g_gt1`);
  - `descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter`: anti-*spoof* filter and
    exact LTE / rigidity witnesses (100% `ℕ`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private helpers (`_lc3`) -/

private theorem m_pos_lc3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lc3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide : 2 ≠ 0)) _
  exact odd_of_dvd_odd_lc3 hodd hm_dvd_n

private theorem index_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lc3 hodd hd_dvd_n

private theorem u_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.v, by ring⟩

private theorem v_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.v := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.s * P.u, by ring⟩

private theorem s_odd_lc3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.s := by
  apply odd_of_dvd_odd_lc3 (m_odd_lc3 hodd P)
  dsimp only [OddPerfectParams.m]
  exact ⟨P.u * P.v, by ring⟩

private theorem sigma_prime_pow_pos_lc3 {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_lc3 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem three_pow_omega_le_of_odd_lc3 {v : ℕ} (hv_odd : Odd v) (hv_pos : 0 < v) :
    3 ^ omega v ≤ radical v ∧ radical v ≤ v := by
  have hrad_le : radical v ≤ v := Nat.le_of_dvd hv_pos (radical_dvd_self hv_pos.ne').1
  have h3_le : 3 ^ omega v ≤ radical v := by
    unfold omega radical
    calc
      3 ^ v.primeFactors.card = ∏ _ ∈ v.primeFactors, 3 := (Finset.prod_const 3).symm
      _ ≤ ∏ q ∈ v.primeFactors, q := Finset.prod_le_prod fun q hq ↦ by
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_odd : Odd q := odd_of_dvd_odd_lc3 hv_odd (Nat.dvd_of_mem_primeFactors hq)
        have hq2 := hq_prime.two_le
        have hqm := Nat.odd_iff.mp hq_odd
        omega
  exact ⟨h3_le, hrad_le⟩

private theorem radical_prod_ge_of_subset_avoiding_lc3
    {m₀ : ℕ} (hm₀_pos : 0 < m₀) (A : Finset ℕ) (p_next : ℕ)
    (hp_next : 1 ≤ p_next)
    (hA_le : ∀ x ∈ A, x ≤ p_next)
    (hcard : A.card + 1 ≤ omega m₀)
    (havoid : ∀ r ∈ m₀.primeFactors, r ∈ A ∨ p_next ≤ r) :
    (∏ x ∈ A, x) * p_next ≤ radical m₀ ∧ radical m₀ ≤ m₀ := by
  have hrad_le_m₀ : radical m₀ ≤ m₀ := Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1
  set S : Finset ℕ := m₀.primeFactors
  change A.card + 1 ≤ S.card at hcard
  have hS_prod : (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) = ∏ r ∈ S, r := by
    have h := Finset.prod_sdiff (Finset.inter_subset_left : S ∩ A ⊆ S) (f := fun x ↦ x)
    rwa [Finset.sdiff_inter_self_left] at h
  have hA_prod : (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) = ∏ x ∈ A, x := by
    have h := Finset.prod_sdiff (Finset.inter_subset_right : S ∩ A ⊆ A) (f := fun x ↦ x)
    rwa [Finset.inter_comm S A, Finset.sdiff_inter_self_left, Finset.inter_comm A S] at h
  have hS_card : (S \ A).card + (S ∩ A).card = S.card := Finset.card_sdiff_add_card_inter S A
  have hA_card : (A \ S).card + (S ∩ A).card = A.card := by
    rw [Finset.inter_comm S A]
    exact Finset.card_sdiff_add_card_inter A S
  have hcard_diff : (A \ S).card + 1 ≤ (S \ A).card := by omega
  have hA_diff_le : ∏ x ∈ A \ S, x ≤ p_next ^ (A \ S).card := by
    calc
      ∏ x ∈ A \ S, x ≤ ∏ _ ∈ A \ S, p_next :=
        Finset.prod_le_prod fun x hx ↦ hA_le x (Finset.mem_sdiff.mp hx).1
      _ = p_next ^ (A \ S).card := Finset.prod_const p_next
  have hS_diff_ge : p_next ^ (S \ A).card ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (S \ A).card = ∏ _ ∈ S \ A, p_next := (Finset.prod_const p_next).symm
      _ ≤ ∏ r ∈ S \ A, r := Finset.prod_le_prod fun r hr ↦ by
        rcases Finset.mem_sdiff.mp hr with ⟨hrS, hrA⟩
        exact (havoid r hrS).resolve_left hrA
  have hpow_le : p_next ^ (A \ S).card * p_next ≤ ∏ r ∈ S \ A, r := by
    calc
      p_next ^ (A \ S).card * p_next = p_next ^ ((A \ S).card + 1) := (pow_succ p_next _).symm
      _ ≤ p_next ^ (S \ A).card := Nat.pow_le_pow_right hp_next hcard_diff
      _ ≤ ∏ r ∈ S \ A, r := hS_diff_ge
  have hprod_le : (∏ x ∈ A, x) * p_next ≤ radical m₀ := by
    unfold radical
    change (∏ x ∈ A, x) * p_next ≤ ∏ r ∈ S, r
    rw [← hA_prod, ← hS_prod]
    calc
      (∏ x ∈ A \ S, x) * (∏ x ∈ S ∩ A, x) * p_next
        = ((∏ x ∈ A \ S, x) * p_next) * (∏ x ∈ S ∩ A, x) := by ring
      _ ≤ (p_next ^ (A \ S).card * p_next) * (∏ x ∈ S ∩ A, x) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p_next hA_diff_le)
      _ ≤ (∏ r ∈ S \ A, r) * (∏ r ∈ S ∩ A, r) :=
          Nat.mul_le_mul_right _ hpow_le
  exact ⟨hprod_le, hrad_le_m₀⟩

/-! ### Block 1 — Nielsen bridge (`hResC_alpha_ge5`) & unconditional lower bounds -/

/-- **[Block 1 — Thm 1]** Universal Nielsen bridge on `P.v`, unconditional lower-bound strengthening
`1575289 ≤ P.index` in `hResC_alpha_ge5`, and *abc* + Nielsen couplings without `P.m < P.p ^ P.α`
or spurious hypothesis `1 ≤ K`. -/
theorem nielsen_bridge_and_alpha_ge_five_small_euler_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Universal Nielsen bridge (100% ℕ, all α)
    (P.s * P.v ^ 2 < P.p ^ P.α ∧ P.v ^ 2 < P.p ^ P.α ∧
      3 ^ omega P.v ≤ P.v ∧ 9 ^ omega P.v < P.p ^ P.α ∧
      omega n ≤ 1 + omega P.index + omega P.v ∧
      (∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
        omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ∧
      (∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
        omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)))) ∧
    -- (2) Unconditional lower-bound strengthening on hResC_alpha_ge5 (×51 over 30889)
    (5 ≤ P.α → P.p ^ P.α < P.m → 8 * P.m < 5 * P.index ∧ 1575289 ≤ P.index) ∧
    -- (3) abc + Nielsen couplings without P.m < P.p ^ P.α or 1 ≤ K
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∀ (a b K_d X_s : ℕ), 5 ≤ P.α → 0 < b → 5 * a < 3 * b →
        omega P.index ≤ K_d →
        K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ) →
        P.s ^ b ≤ (P.p ^ P.α) ^ a →
        P.p ^ P.α < X_s ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) ∧
      (∀ (K_d S X_S : ℕ), 5 ≤ P.α → omega P.index ≤ K_d →
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
        ((∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
         (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
         (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
           ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
               (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
            (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
               (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
               s₁ ≤ S) ∨
            (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
               (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
               s₂ ≤ S)))) →
        P.p ^ P.α < X_S ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S))) ∧
      (∀ (K_d M V : ℕ), P.α = 1 → omega P.index ≤ K_d →
        K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ) →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        3 ≤ P.m.factorization q₀ → eulerGeneratorCofactor P q₀ * P.s ≤ M →
        P.v < V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))) := by
  have hsv2 : P.s * P.v ^ 2 < P.p ^ P.α := by
    have h4σ := (dris_abundancy_inequality n P).1
    rw [P.hsigma_p] at h4σ
    have hmul : 2 * P.s * P.v ^ 2 = 2 * (P.s * P.v ^ 2) := by ring
    rw [hmul] at h4σ
    omega
  have hv2 : P.v ^ 2 < P.p ^ P.α := by
    have hs1 : 1 ≤ P.s := P.hs_pos
    calc
      P.v ^ 2 = 1 * P.v ^ 2 := (one_mul _).symm
      _ ≤ P.s * P.v ^ 2 := Nat.mul_le_mul_right _ hs1
      _ < P.p ^ P.α := hsv2
  have h3v : 3 ^ omega P.v ≤ P.v := by
    have h3v_rad := three_pow_omega_le_of_odd_lc3 (v_odd_lc3 hodd P) P.hv_pos
    exact le_trans h3v_rad.1 h3v_rad.2
  have h9v : 9 ^ omega P.v < P.p ^ P.α := by
    calc
      9 ^ omega P.v = (3 ^ omega P.v) ^ 2 := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ P.v ^ 2 := Nat.pow_le_pow_left h3v 2
      _ < P.p ^ P.α := hv2
  have hωn : omega n ≤ 1 + omega P.index + omega P.v := by
    have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
    have hsub : P.m.primeFactors ⊆ P.index.primeFactors ∪ P.v.primeFactors := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hq
      rw [Finset.mem_union]
      rcases hq_prime.dvd_mul.mp hq_dvd with hsu | hv
      · left
        have hq_d : q ∣ P.index := by
          dsimp only [OddPerfectParams.index]
          rcases hq_prime.dvd_mul.mp hsu with hs | hu
          · exact dvd_mul_of_dvd_left hs (P.u ^ 2)
          · exact dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) P.s
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_d, (index_pos_lc3 P).ne'⟩
      · right
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hv, P.hv_pos.ne'⟩
    have hcard : omega P.m ≤ omega P.index + omega P.v := by
      unfold omega
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hn_nielsen : n < 2 ^ (4 ^ omega n) := nielsen_upper_bound n hodd hperf
  have hV_bridge : ∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
      omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)) := by
    intro K_d V hKd hV
    have hlog : omega P.v ≤ Nat.log 3 V :=
      Nat.le_log_of_pow_le (by decide : 1 < 3) (le_trans h3v (le_of_lt hV))
    have hω_le : omega n ≤ 1 + K_d + Nat.log 3 V := by omega
    have hpow4 : 4 ^ omega n ≤ 4 ^ (1 + K_d + Nat.log 3 V) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) hω_le
    have hpow2 : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (1 + K_d + Nat.log 3 V)) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow4
    exact ⟨hlog, lt_of_lt_of_le hn_nielsen hpow2⟩
  have hX_bridge : ∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
      omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)) := by
    intro K_d X hKd hX
    have hlog : omega P.v ≤ Nat.log 9 X :=
      Nat.le_log_of_pow_le (by decide : 1 < 9) (le_trans (le_of_lt h9v) (le_of_lt hX))
    have hω_le : omega n ≤ 1 + K_d + Nat.log 9 X := by omega
    have hpow4 : 4 ^ omega n ≤ 4 ^ (1 + K_d + Nat.log 9 X) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) hω_le
    have hpow2 : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpow4
    exact ⟨hlog, lt_of_lt_of_le hn_nielsen hpow2⟩
  refine ⟨⟨hsv2, hv2, h3v, h9v, hωn, hV_bridge, hX_bridge⟩, ?_, ?_⟩
  · intro _ hlt
    have h8m : 8 * P.m < 5 * P.index :=
      (small_euler_power_unconditional_structure n hodd hperf P hlt).2.2.1
    have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
    have hd_odd : Odd P.index := index_odd_lc3 hodd P
    have hd_mod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    exact ⟨h8m, by omega⟩
  · intro K hABC
    refine ⟨?_, ?_, ?_⟩
    · intro a b K_d X_s hα5 hb_pos hab hKd hXs hs_le
      have hfam := (alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
        5 a b (by decide : 5 ≤ 5) hα5 hb_pos hab hs_le
      dsimp only at hfam
      have hε_eq : ((5 - 2) * b - 5 * a : ℕ) = 3 * b - 5 * a := by rfl
      have hden_eq : 5 * a + (5 + 4) * b = 5 * a + 9 * b := by ring
      have hexp_eq : 3 * 5 * b = 15 * b := by ring
      have hpa_lt_r : ((P.p ^ P.α : ℕ) : ℝ) < (X_s : ℝ) := by
        have hlt := hfam.2.1
        rw [hε_eq, hden_eq, hexp_eq] at hlt
        exact lt_of_lt_of_le hlt hXs
      have hpa_lt : P.p ^ P.α < X_s := Nat.cast_lt.mp hpa_lt_r
      exact ⟨hpa_lt, (hX_bridge K_d X_s hKd hpa_lt).2⟩
    · intro K_d S X_S hα5 hKd hXS hcases
      have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
      have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow P.α P.p P.hp_prime.pos)
      set M_S : ℝ := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25
      have hpa_lt_MS : ((P.p ^ P.α : ℕ) : ℝ) < M_S := by
        have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
        dsimp only at hT5
        rcases hcases with ⟨sB, y, hsB_pos, hy_pos, hB_eq, hsB_le⟩ |
          ⟨hα9, sA, x, hsA_pos, hx_pos, hA_eq, hsA_le⟩ |
          ⟨hα17, hk3, h17_cases⟩
        · have hpa3 := (hT5.1 sB y hsB_pos hy_pos hB_eq).2.2.1
          have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans hsB_le (le_max_left S 1))
          have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 :=
            le_self_pow₀ hpα_ge1 (by decide)
          calc
            ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := hpa_le
            _ < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := hpa3
            _ ≤ M_S := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 25) (by positivity)
        · have hpa4 := ((hT5.2 sA x hsA_pos hx_pos hA_eq).2 hα9).2.1
          have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (le_trans hsA_le (le_max_left S 1))
          have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
            le_self_pow₀ hpα_ge1 (by decide)
          have hK_le : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤ M_S := by
            calc
              K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by ring
              _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                    (pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 25) (by positivity) (by positivity)
          exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
        · have hT6 :=
            alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds K hABC n P hα17 hk3
          dsimp only at hT6
          rcases h17_cases with ⟨s₀, y₀, hs₀_pos, hy₀_pos, hF0, hs₀_le⟩ |
            ⟨s₁, z₁, hs₁_pos, hz₁_pos, hF1, hs₁_le⟩ |
            ⟨s₂, z₂, hs₂_pos, hz₂_pos, hF2, hs₂_le⟩
          · have hpa1 := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.1
            have hs₀_r : (s₀ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₀_le (le_max_left S 1))
            exact lt_of_lt_of_le hpa1
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_r 25)
                (by positivity))
          · have hpa4 := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.1
            have hs₁_r : (s₁ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₁_le (le_max_left S 1))
            have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
              le_self_pow₀ hpα_ge1 (by decide)
            have h2_le : 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤ M_S :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (pow_le_pow_left₀ (Nat.cast_nonneg s₁) hs₁_r 25) (by positivity) (by positivity)
            exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) h2_le
          · have hpa4 := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.1
            have hs₂_r : (s₂ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (le_trans hs₂_le (le_max_left S 1))
            have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
              calc
                ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
                _ ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
                    mul_le_mul (by norm_num) (le_self_pow₀ hpα_ge1 (by decide))
                      (by positivity) (by positivity)
            have hK_le : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤ M_S := by
              calc
                K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by ring
                _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                      (pow_le_pow_left₀ (Nat.cast_nonneg s₂) hs₂_r 25) (by positivity) (by positivity)
            exact lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
      have hpa_lt : P.p ^ P.α < X_S := Nat.cast_lt.mp (lt_of_lt_of_le hpa_lt_MS hXS)
      exact ⟨hpa_lt, (hX_bridge K_d X_S hKd hpa_lt).2⟩
    · intro K_d M V hα1 hKd hV q₀ hq₀ hp_dvd he₀3 hgs_le
      have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
      have hcof := (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.1 he₀3
      have hv4 : (P.v : ℝ) ^ 4 < K (1 / 12) ^ 24 * ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 :=
        hcof.2.2.2
      have hv_ge1 : (1 : ℝ) ≤ (P.v : ℝ) := Nat.one_le_cast.mpr P.hv_pos
      have hv_le_v4 : (P.v : ℝ) ≤ (P.v : ℝ) ^ 4 := le_self_pow₀ hv_ge1 (by decide)
      have hgs_nat : eulerGeneratorCofactor P q₀ ^ 3 * P.s ≤ (max M 1) ^ 3 := by
        have h1 : eulerGeneratorCofactor P q₀ ^ 3 * P.s ≤ (eulerGeneratorCofactor P q₀ * P.s) ^ 3 := by
          have hs1 : 1 ≤ P.s := P.hs_pos
          calc
            eulerGeneratorCofactor P q₀ ^ 3 * P.s
              ≤ eulerGeneratorCofactor P q₀ ^ 3 * P.s ^ 3 :=
                Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) P.s)
            _ = (eulerGeneratorCofactor P q₀ * P.s) ^ 3 := by ring
        exact le_trans h1 (Nat.pow_le_pow_left (le_trans hgs_le (le_max_left M 1)) 3)
      have hgs_r : ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 ≤ ((max M 1 : ℕ) : ℝ) ^ 39 := by
        have hcast : ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ≤
            (((max M 1) ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hgs_nat
        rw [Nat.cast_pow] at hcast
        calc
          ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13
            ≤ (((max M 1 : ℕ) : ℝ) ^ 3) ^ 13 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 13
          _ = ((max M 1 : ℕ) : ℝ) ^ 39 := by ring
      have hv_lt_V_r : (P.v : ℝ) < (V : ℝ) := by
        calc
          (P.v : ℝ) ≤ (P.v : ℝ) ^ 4 := hv_le_v4
          _ < K (1 / 12) ^ 24 * ((eulerGeneratorCofactor P q₀ ^ 3 * P.s : ℕ) : ℝ) ^ 13 := hv4
          _ ≤ K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 :=
              mul_le_mul_of_nonneg_left hgs_r (pow_nonneg hK12_pos.le 24)
          _ ≤ (V : ℝ) := hV
      have hv_lt : P.v < V := Nat.cast_lt.mp hv_lt_V_r
      exact ⟨hv_lt, (hV_bridge K_d V hKd hv_lt).2⟩

private theorem sigma_one_sq_ge_add_two_lc3 {m₀ : ℕ} (hm₀_odd : Odd m₀)
    (hlt : m₀ ^ 2 < σ 1 (m₀ ^ 2)) (hσ_odd : Odd (σ 1 (m₀ ^ 2))) :
    m₀ ^ 2 + 2 ≤ σ 1 (m₀ ^ 2) := by
  have hsq_odd : Odd (m₀ ^ 2) := hm₀_odd.pow
  have h1 := Nat.odd_iff.mp hsq_odd
  have h2 := Nat.odd_iff.mp hσ_odd
  omega

private theorem sigma_prime_pow_dvd_sigma_sq_lc3 {M r : ℕ} (hM_pos : 0 < M)
    (hr : r ∈ M.primeFactors) :
    σ 1 (r ^ (2 * M.factorization r)) ∣ σ 1 (M ^ 2) := by
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  set e := M.factorization r
  set M' := M / r ^ e
  have hr_pow_dvd : r ^ e ∣ M := Nat.ordProj_dvd M r
  have hM_eq : r ^ e * M' = M := by rw [mul_comm]; exact Nat.div_mul_cancel hr_pow_dvd
  have hcop : Nat.Coprime r M' := Nat.coprime_ordCompl hr_prime hM_pos.ne'
  have hcop_sq : Nat.Coprime (r ^ (2 * e)) (M' ^ 2) := (hcop.pow_left (2 * e)).pow_right 2
  have hM2_eq : M ^ 2 = r ^ (2 * e) * M' ^ 2 := by
    rw [← hM_eq, mul_pow, ← pow_mul, mul_comm e 2]
  rw [hM2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
  exact dvd_mul_right _ _

private theorem radical_ge_2145_of_four_omega_lc3 {d : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d)
    (h105 : ¬ (105 ∣ d)) (hω4 : 4 ≤ omega d) :
    2145 ≤ radical d := by
  have hprop : ∀ r ∈ d.primeFactors, r.Prime ∧ Odd r := fun r hr ↦
    ⟨Nat.prime_of_mem_primeFactors hr, odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors hr)⟩
  by_cases h3 : 3 ∈ d.primeFactors
  · by_cases h5 : 5 ∈ d.primeFactors
    · have h7 : 7 ∉ d.primeFactors := fun h7 ↦ by
        apply h105
        have h3d : 3 ∣ d := Nat.dvd_of_mem_primeFactors h3
        have h5d : 5 ∣ d := Nat.dvd_of_mem_primeFactors h5
        have h7d : 7 ∣ d := Nat.dvd_of_mem_primeFactors h7
        have h15d : 15 ∣ d := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
        exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15d h7d
      have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({3, 5, 11} : Finset ℕ) 13
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 5, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h13 : 13 ≤ r
          · exact Or.inr h13
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl
            · decide
            · decide
            · exact absurd hr h7
            · exact absurd hr_prime (by decide)
            · decide)
      have hprod_eq : (∏ x ∈ ({3, 5, 11} : Finset ℕ), x) * 13 = 2145 := by decide
      rw [hprod_eq] at hrad
      exact hrad.1
    · have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({3, 7, 11} : Finset ℕ) 13
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h13 : 13 ≤ r
          · exact Or.inr h13
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hr h5
            · decide
            · exact absurd hr_prime (by decide)
            · decide)
      have hprod_eq : (∏ x ∈ ({3, 7, 11} : Finset ℕ), x) * 13 = 3003 := by decide
      rw [hprod_eq] at hrad
      exact le_trans (by decide : 2145 ≤ 3003) hrad.1
  · have hrad := radical_prod_ge_of_subset_avoiding_lc3 hd_pos ({5, 7, 11} : Finset ℕ) 13
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({5, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω4)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h13 : 13 ≤ r
        · exact Or.inr h13
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl
          · exact absurd hr h3
          · decide
          · decide
          · exact absurd hr_prime (by decide)
          · decide)
    have hprod_eq : (∏ x ∈ ({5, 7, 11} : Finset ℕ), x) * 13 = 5005 := by decide
    rw [hprod_eq] at hrad
    exact le_trans (by decide : 2145 ≤ 5005) hrad.1

private theorem m0_ge_3315_and_e0_spec_lc3
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    4 ≤ omega (nonGeneratorPart P q₀) ∧
    2145 ≤ radical (nonGeneratorPart P q₀) ∧
    3315 ≤ nonGeneratorPart P q₀ ∧
    (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀) ∧
    (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀) := by
  set m₀ := nonGeneratorPart P q₀
  set e₀ := P.m.factorization q₀
  have hm_pos := m_pos_lc3 P
  have hm_odd := m_odd_lc3 hodd P
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, hm₀_pf, hm₀_ω, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ :=
    hm₀_spec
  change 0 < m₀ at hm₀_pos
  change m₀ * q₀ ^ e₀ = P.m at hm₀_mul
  change Nat.Coprime q₀ m₀ at hcop_q₀_m₀
  change m₀.primeFactors = P.m.primeFactors.erase q₀ at hm₀_pf
  change omega m₀ = omega P.m - 1 at hm₀_ω
  change ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q at hm₀_fact
  have hω_m₀ : 4 ≤ omega m₀ := by
    have h6 := kuhnel_omega_ge_six n hodd hperf
    have hω_n := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hm₀_dvd_m : m₀ ∣ P.m := ⟨q₀ ^ e₀, hm₀_mul.symm⟩
  have hm₀_dvd_n : m₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hm₀_dvd_m (by decide : 2 ≠ 0)) _
  have hm₀_odd : Odd m₀ := odd_of_dvd_odd_lc3 hodd hm₀_dvd_n
  have h105_n : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have h105_m₀ : ¬ (105 ∣ m₀) := fun h ↦ h105_n (dvd_trans h hm₀_dvd_n)
  have hrad_2145 : 2145 ≤ radical m₀ :=
    radical_ge_2145_of_four_omega_lc3 hm₀_pos hm₀_odd h105_m₀ hω_m₀
  obtain ⟨hrad_m₀_dvd, hrad_m₀_pos⟩ := radical_dvd_self hm₀_pos.ne'
  set k₀ : ℕ := m₀ / radical m₀
  have hm₀_eq : k₀ * radical m₀ = m₀ := Nat.div_mul_cancel hrad_m₀_dvd
  have hk₀_pos : 0 < k₀ := Nat.div_pos (Nat.le_of_dvd hm₀_pos hrad_m₀_dvd) hrad_m₀_pos
  have hk₀_dvd_m₀ : k₀ ∣ m₀ := ⟨radical m₀, hm₀_eq.symm⟩
  have hk₀_odd : Odd k₀ := odd_of_dvd_odd_lc3 hm₀_odd hk₀_dvd_m₀
  have hrad_m₀_odd : Odd (radical m₀) := odd_of_dvd_odd_lc3 hm₀_odd hrad_m₀_dvd
  have hrad_m_eq : radical P.m = radical m₀ * q₀ := by
    unfold radical
    have hpf_ins : P.m.primeFactors = insert q₀ m₀.primeFactors := by
      ext q
      rw [Finset.mem_insert, hm₀_pf, Finset.mem_erase]
      constructor
      · intro hq
        by_cases hqq₀ : q = q₀
        · exact Or.inl hqq₀
        · exact Or.inr ⟨hqq₀, hq⟩
      · rintro (rfl | ⟨_, hq⟩) <;> assumption
    have hq₀_not_m₀ : q₀ ∉ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.notMem_erase q₀ P.m.primeFactors
    rw [hpf_ins, Finset.prod_insert hq₀_not_m₀, mul_comm]
  have hk_fact_rel : ∀ q ∈ m₀.primeFactors,
      m₀.factorization q = k₀.factorization q + 1 := by
    intro q hq
    have hrad_q : (radical m₀).factorization q = 1 := by
      have hsf : Squarefree (radical m₀) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        unfold radical at hp2
        have hndvd : ¬ (p ^ 2 ∣ ∏ r ∈ m₀.primeFactors, r) := by
          intro hp2_pow
          rw [sq] at hp2_pow
          have hmem : p ∈ m₀.primeFactors := by
            by_contra hnot
            have hcop : Nat.Coprime p (∏ r ∈ m₀.primeFactors, r) :=
              Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hp
                (Nat.prime_of_mem_primeFactors hr)).mpr (fun heq ↦ hnot (heq ▸ hr))
            have hp_dvd : p ∣ ∏ r ∈ m₀.primeFactors, r := dvd_trans ⟨p, rfl⟩ hp2_pow
            exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd)
          have hprod : ∏ r ∈ m₀.primeFactors, r = p * ∏ r ∈ m₀.primeFactors.erase p, r :=
            (Finset.mul_prod_erase m₀.primeFactors (fun r ↦ r) hmem).symm
          rw [hprod] at hp2_pow
          have hp_dvd_er : p ∣ ∏ r ∈ m₀.primeFactors.erase p, r :=
            Nat.dvd_of_mul_dvd_mul_left hp.pos hp2_pow
          have hcop : Nat.Coprime p (∏ r ∈ m₀.primeFactors.erase p, r) :=
            Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hp
              (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))).mpr
              (fun heq ↦ (Finset.mem_erase.mp hr).1 heq.symm)
          exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_er)
        exact hndvd (by rw [sq]; exact hp2)
      have hq_dvd_rad : q ∣ radical m₀ :=
        Finset.dvd_prod_of_mem (fun r ↦ r) hq
      have hge1 : 1 ≤ (radical m₀).factorization q :=
        ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hrad_m₀_pos.ne').mp
          hq_dvd_rad
      have hle1 : (radical m₀).factorization q ≤ 1 := by
        by_contra h2
        have hq2 : q ^ 2 ∣ radical m₀ :=
          ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hrad_m₀_pos.ne').mpr
            (by omega)
        rw [sq] at hq2
        exact (Nat.prime_of_mem_primeFactors hq).not_isUnit (hsf q hq2)
      exact Nat.le_antisymm hle1 hge1
    rw [← hm₀_eq, Nat.factorization_mul hk₀_pos.ne' hrad_m₀_pos.ne', add_apply, hrad_q]
  have hk_div_m_e1 : e₀ = 1 → P.m / radical P.m = k₀ := by
    intro he1
    have hm_eq : P.m = k₀ * (radical m₀ * q₀) := by
      rw [← hm₀_mul, he1, pow_one]
      conv_lhs => arg 1; rw [← hm₀_eq]
      ring
    rw [hrad_m_eq]
    conv_lhs => arg 1; rw [hm_eq]
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hrad_m₀_pos hq₀_prime.pos)]
  have he1_k₀_ge15 : e₀ = 1 → 15 ≤ k₀ ∧ ¬ k₀.Prime := by
    intro he1
    have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    obtain ⟨hrad_m_dvd, hrad_m_pos⟩ := radical_dvd_self hm_pos.ne'
    have h15_div : 15 ≤ P.m / radical P.m := by
      have hmul : 15 * radical P.m ≤ (P.m / radical P.m) * radical P.m := by
        rwa [Nat.div_mul_cancel hrad_m_dvd]
      exact Nat.le_of_mul_le_mul_right hmul hrad_m_pos
    rw [hk_div_m_e1 he1] at h15_div
    have hnot_prime : ¬ k₀.Prime := by
      intro hk_prime
      have hk_mem_m₀ : k₀ ∈ m₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_prime, hk₀_dvd_m₀, hm₀_pos.ne'⟩
      have hk_mem_m : k₀ ∈ P.m.primeFactors := by
        rw [hm₀_pf] at hk_mem_m₀
        exact Finset.mem_of_mem_erase hk_mem_m₀
      have hk_e : P.m.factorization k₀ = 2 := by
        rw [← hm₀_fact k₀ hk_mem_m₀, hk_fact_rel k₀ hk_mem_m₀, hk_prime.factorization_self]
      have hrest : ∀ q ∈ P.m.primeFactors, q ≠ k₀ → P.m.factorization q = 1 := by
        intro q hq hqk
        by_cases hqq₀ : q = q₀
        · rwa [hqq₀]
        · have hq_m₀ : q ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨hqq₀, hq⟩
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hkq : k₀.factorization q = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            right; left
            intro hdvd
            exact hqk ((Nat.prime_dvd_prime_iff_eq hq_prime hk_prime).mp hdvd)
          rw [← hm₀_fact q hq_m₀, hk_fact_rel q hq_m₀, hkq, zero_add]
      exact no_odd_perfect_brauer n hodd hperf P hk_mem_m hk_e hrest
    exact ⟨h15_div, hnot_prime⟩
  have he2_k₀_ge3 : e₀ = 2 → 3 ≤ k₀ := by
    intro he2
    have hk_ne1 : k₀ ≠ 1 := by
      intro hk1
      have hrest : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1 := by
        intro q hq hqq₀
        have hq_m₀ : q ∈ m₀.primeFactors := hm₀_pf ▸ Finset.mem_erase.mpr ⟨hqq₀, hq⟩
        rw [← hm₀_fact q hq_m₀, hk_fact_rel q hq_m₀, hk1, Nat.factorization_one, zero_apply]
      exact no_odd_perfect_brauer n hodd hperf P hq₀ he2 hrest
    have hmod := Nat.odd_iff.mp hk₀_odd
    omega
  have h11_dvd_k₀_of : 3 ∈ m₀.primeFactors → 5 ∈ m₀.primeFactors → 11 ∈ m₀.primeFactors →
      11 ∣ k₀ := by
    intro h3 h5 h11
    by_contra h11_ndvd
    have hk11 : k₀.factorization 11 = 0 := Nat.factorization_eq_zero_of_not_dvd h11_ndvd
    have hm₀_11 : m₀.factorization 11 = 1 := by rw [hk_fact_rel 11 h11, hk11]
    have hσ11_dvd : σ 1 (11 ^ (2 * m₀.factorization 11)) ∣ σ 1 (m₀ ^ 2) :=
      sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h11
    rw [hm₀_11, mul_one] at hσ11_dvd
    have h7_dvd_σ : 7 ∣ σ 1 (11 ^ 2) := by decide
    have h7_dvd_d : 7 ∣ P.index := dvd_trans h7_dvd_σ (dvd_trans hσ11_dvd hσm₀_dvd_d)
    have h7_dvd_n : 7 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact dvd_mul_of_dvd_right (dvd_trans h7_dvd_d hd_dvd_m2) _
    have h3_dvd_n : 3 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors h3) hm₀_dvd_n
    have h5_dvd_n : 5 ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors h5) hm₀_dvd_n
    have h15_dvd_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_dvd_n h5_dvd_n
    exact h105_n ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_dvd_n h7_dvd_n)
  have hprop_m₀ : ∀ r ∈ m₀.primeFactors, r.Prime ∧ Odd r := fun r hr ↦
    ⟨Nat.prime_of_mem_primeFactors hr, odd_of_dvd_odd_lc3 hm₀_odd (Nat.dvd_of_mem_primeFactors hr)⟩
  have hbranch_not3 : 3 ∉ m₀.primeFactors → 5005 ≤ radical m₀ := by
    intro h3
    have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({5, 7, 11} : Finset ℕ) 13
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({5, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h13 : 13 ≤ r
        · exact Or.inr h13
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl
          · exact absurd hr h3
          · decide
          · decide
          · exact absurd hr_prime (by decide)
          · decide)
    have hprod_eq : (∏ x ∈ ({5, 7, 11} : Finset ℕ), x) * 13 = 5005 := by decide
    rw [hprod_eq] at hrad
    exact hrad.1
  have hbranch_35_not11 : 3 ∈ m₀.primeFactors → 5 ∈ m₀.primeFactors → 11 ∉ m₀.primeFactors →
      3315 ≤ radical m₀ := by
    intro h3 h5 h11
    have h7 : 7 ∉ m₀.primeFactors := fun h7 ↦ by
      apply h105_m₀
      have h15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors h3) (Nat.dvd_of_mem_primeFactors h5)
      exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (Nat.dvd_of_mem_primeFactors h7)
    have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 5, 13} : Finset ℕ) 17
      (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
      (by rw [show ({3, 5, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
      (fun r hr ↦ by
        obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
        have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
        by_cases h17 : 17 ≤ r
        · exact Or.inr h17
        · left
          have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
            have := Nat.odd_iff.mp hr_odd; omega
          rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · exact absurd hr h7
          · exact absurd hr_prime (by decide)
          · exact absurd hr h11
          · decide
          · exact absurd hr_prime (by decide))
    have hprod_eq : (∏ x ∈ ({3, 5, 13} : Finset ℕ), x) * 17 = 3315 := by decide
    rw [hprod_eq] at hrad
    exact hrad.1
  have hbranch_3_not5 : 3 ∈ m₀.primeFactors → 5 ∉ m₀.primeFactors →
      3927 ≤ radical m₀ ∨ m₀.primeFactors = {3, 7, 11, 13} := by
    intro h3 h5
    by_cases h7 : 7 ∈ m₀.primeFactors
    · by_cases h11 : 11 ∈ m₀.primeFactors
      · by_cases h13 : 13 ∈ m₀.primeFactors
        · by_cases hpf_eq : m₀.primeFactors = {3, 7, 11, 13}
          · exact Or.inr hpf_eq
          · left
            have hω5 : 5 ≤ omega m₀ := by
              have hsub : ({3, 7, 11, 13} : Finset ℕ) ⊂ m₀.primeFactors := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun x hx ↦ ?_, fun heq ↦ hpf_eq heq.symm⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              have hcard := Finset.card_lt_card hsub
              rw [show ({3, 7, 11, 13} : Finset ℕ).card = 4 by decide] at hcard
              exact hcard
            have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 11, 13} : Finset ℕ) 17
              (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
              (by rw [show ({3, 7, 11, 13} : Finset ℕ).card = 4 by decide]; exact hω5)
              (fun r hr ↦ by
                obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
                have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
                by_cases h17 : 17 ≤ r
                · exact Or.inr h17
                · left
                  have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                    have := Nat.odd_iff.mp hr_odd; omega
                  rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · decide
                  · exact absurd hr h5
                  · decide
                  · exact absurd hr_prime (by decide)
                  · decide
                  · decide
                  · exact absurd hr_prime (by decide))
            have hprod_eq : (∏ x ∈ ({3, 7, 11, 13} : Finset ℕ), x) * 17 = 51051 := by decide
            rw [hprod_eq] at hrad
            exact le_trans (by decide : 3927 ≤ 51051) hrad.1
        · left
          have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 11} : Finset ℕ) 17
            (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
            (by rw [show ({3, 7, 11} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
            (fun r hr ↦ by
              obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
              have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
              by_cases h17 : 17 ≤ r
              · exact Or.inr h17
              · left
                have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                  have := Nat.odd_iff.mp hr_odd; omega
                rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · decide
                · exact absurd hr h5
                · decide
                · exact absurd hr_prime (by decide)
                · decide
                · exact absurd hr h13
                · exact absurd hr_prime (by decide))
          have hprod_eq : (∏ x ∈ ({3, 7, 11} : Finset ℕ), x) * 17 = 3927 := by decide
          rw [hprod_eq] at hrad
          exact hrad.1
      · left
        have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 7, 13} : Finset ℕ) 17
          (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
          (by rw [show ({3, 7, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
          (fun r hr ↦ by
            obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
            have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
            by_cases h17 : 17 ≤ r
            · exact Or.inr h17
            · left
              have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
                have := Nat.odd_iff.mp hr_odd; omega
              rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · decide
              · exact absurd hr h5
              · decide
              · exact absurd hr_prime (by decide)
              · exact absurd hr h11
              · decide
              · exact absurd hr_prime (by decide))
        have hprod_eq : (∏ x ∈ ({3, 7, 13} : Finset ℕ), x) * 17 = 4641 := by decide
        rw [hprod_eq] at hrad
        exact le_trans (by decide : 3927 ≤ 4641) hrad.1
    · left
      have hrad := radical_prod_ge_of_subset_avoiding_lc3 hm₀_pos ({3, 11, 13} : Finset ℕ) 17
        (by decide) (fun x hx ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega)
        (by rw [show ({3, 11, 13} : Finset ℕ).card = 3 by decide]; exact hω_m₀)
        (fun r hr ↦ by
          obtain ⟨hr_prime, hr_odd⟩ := hprop_m₀ r hr
          have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
          by_cases h17 : 17 ≤ r
          · exact Or.inr h17
          · left
            have hr_cases : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 := by
              have := Nat.odd_iff.mp hr_odd; omega
            rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · decide
            · exact absurd hr h5
            · exact absurd hr h7
            · exact absurd hr_prime (by decide)
            · decide
            · decide
            · exact absurd hr_prime (by decide))
      have hprod_eq : (∏ x ∈ ({3, 11, 13} : Finset ℕ), x) * 17 = 7293 := by decide
      rw [hprod_eq] at hrad
      exact le_trans (by decide : 3927 ≤ 7293) hrad.1
  have hexact_371113 : m₀.primeFactors = {3, 7, 11, 13} →
      3003 ≤ radical m₀ ∧ (7 ∣ k₀ ∨ 13 ∣ k₀) := by
    intro hpf
    have hrad_eq : radical m₀ = 3003 := by
      unfold radical
      rw [hpf]
      decide
    refine ⟨le_of_eq hrad_eq.symm, ?_⟩
    by_contra hneither
    have h7_ndvd : ¬ (7 ∣ k₀) := fun h ↦ hneither (Or.inl h)
    have h13_ndvd : ¬ (13 ∣ k₀) := fun h ↦ hneither (Or.inr h)
    have h7_mem : 7 ∈ m₀.primeFactors := by rw [hpf]; decide
    have h13_mem : 13 ∈ m₀.primeFactors := by rw [hpf]; decide
    have hm₀_7 : m₀.factorization 7 = 1 := by
      rw [hk_fact_rel 7 h7_mem, Nat.factorization_eq_zero_of_not_dvd h7_ndvd]
    have hm₀_13 : m₀.factorization 13 = 1 := by
      rw [hk_fact_rel 13 h13_mem, Nat.factorization_eq_zero_of_not_dvd h13_ndvd]
    have hσ7 : σ 1 (7 ^ 2) ∣ P.index := by
      have hdvd := sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h7_mem
      rw [hm₀_7, mul_one] at hdvd
      exact dvd_trans hdvd hσm₀_dvd_d
    have hσ13 : σ 1 (13 ^ 2) ∣ P.index := by
      have hdvd := sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos h13_mem
      rw [hm₀_13, mul_one] at hdvd
      exact dvd_trans hdvd hσm₀_dvd_d
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    have h19_m : 19 ∈ P.m.primeFactors := by
      have h19_dvd : 19 ∣ P.m ^ 2 := dvd_trans (by decide : 19 ∣ σ 1 (7 ^ 2)) (dvd_trans hσ7 hd_dvd_m2)
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : Nat.Prime 19).dvd_of_dvd_pow h19_dvd, hm_pos.ne'⟩
    have h61_m : 61 ∈ P.m.primeFactors := by
      have h61_dvd : 61 ∣ P.m ^ 2 := dvd_trans (by decide : 61 ∣ σ 1 (13 ^ 2)) (dvd_trans hσ13 hd_dvd_m2)
      exact Nat.mem_primeFactors.mpr ⟨by norm_num, (by norm_num : Nat.Prime 61).dvd_of_dvd_pow h61_dvd, hm_pos.ne'⟩
    have h19_not_m₀ : 19 ∉ m₀.primeFactors := by rw [hpf]; decide
    have h61_not_m₀ : 61 ∉ m₀.primeFactors := by rw [hpf]; decide
    have h19_eq : 19 = q₀ := by
      rw [hm₀_pf, Finset.mem_erase] at h19_not_m₀
      by_contra hne
      exact h19_not_m₀ ⟨hne, h19_m⟩
    have h61_eq : 61 = q₀ := by
      rw [hm₀_pf, Finset.mem_erase] at h61_not_m₀
      by_contra hne
      exact h61_not_m₀ ⟨hne, h61_m⟩
    omega
  have hm₀_3315 : 3315 ≤ m₀ := by
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          have h11_le : 11 ≤ k₀ := Nat.le_of_dvd hk₀_pos h11_dvd
          calc
            3315 ≤ 11 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h11_le hrad_2145
            _ = m₀ := hm₀_eq
        · exact le_trans (hbranch_35_not11 h3 h5 h11)
            (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · exact le_trans (le_trans (by decide : 3315 ≤ 3927) hrad)
            (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
        · obtain ⟨hrad3003, h7or13⟩ := hexact_371113 hpf
          have h7_le : 7 ≤ k₀ := by
            rcases h7or13 with h7 | h13
            · exact Nat.le_of_dvd hk₀_pos h7
            · exact le_trans (by decide : 7 ≤ 13) (Nat.le_of_dvd hk₀_pos h13)
          calc
            3315 ≤ 7 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h7_le hrad3003
            _ = m₀ := hm₀_eq
    · exact le_trans (le_trans (by decide : 3315 ≤ 5005) (hbranch_not3 h3))
        (Nat.le_of_dvd hm₀_pos (radical_dvd_self hm₀_pos.ne').1)
  have hm₀_e1 : e₀ = 1 → 49725 ≤ m₀ := by
    intro he1
    obtain ⟨hk15, hk_np⟩ := he1_k₀_ge15 he1
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          obtain ⟨t, ht⟩ := h11_dvd
          have ht_ne1 : t ≠ 1 := fun ht1 ↦ hk_np (by rw [ht, ht1, mul_one]; norm_num)
          have ht_odd : Odd t := by
            have hk_m := Nat.odd_iff.mp hk₀_odd
            rw [ht] at hk_m
            have ht2 : t % 2 = 1 := by omega
            exact Nat.odd_iff.mpr ht2
          have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
          have hk33 : 33 ≤ k₀ := by rw [ht]; omega
          calc
            49725 ≤ 33 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk33 hrad_2145
            _ = m₀ := hm₀_eq
        · have hrad := hbranch_35_not11 h3 h5 h11
          calc
            49725 = 15 * 3315 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
            _ = m₀ := hm₀_eq
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · calc
            49725 ≤ 15 * 3927 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
            _ = m₀ := hm₀_eq
        · obtain ⟨hrad3003, _⟩ := hexact_371113 hpf
          have h5_ndvd_k₀ : ¬ (5 ∣ k₀) := fun h5k ↦ h5 (by
            have h5_m₀ : 5 ∣ m₀ := dvd_trans h5k hk₀_dvd_m₀
            exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5_m₀, hm₀_pos.ne'⟩)
          have hk_ne15 : k₀ ≠ 15 := fun h ↦ h5_ndvd_k₀ (h ▸ (by decide : 5 ∣ 15))
          have hk_ne17 : k₀ ≠ 17 := fun h ↦ hk_np (h ▸ by norm_num)
          have hk_ne19 : k₀ ≠ 19 := fun h ↦ hk_np (h ▸ by norm_num)
          have hk_mod : k₀ % 2 = 1 := Nat.odd_iff.mp hk₀_odd
          have hk21 : 21 ≤ k₀ := by omega
          calc
            49725 ≤ 21 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk21 hrad3003
            _ = m₀ := hm₀_eq
    · have hrad := hbranch_not3 h3
      calc
        49725 ≤ 15 * 5005 := by norm_num
        _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk15 hrad
        _ = m₀ := hm₀_eq
  have hm₀_e2 : e₀ = 2 → 9945 ≤ m₀ := by
    intro he2
    have hk3 := he2_k₀_ge3 he2
    by_cases h3 : 3 ∈ m₀.primeFactors
    · by_cases h5 : 5 ∈ m₀.primeFactors
      · by_cases h11 : 11 ∈ m₀.primeFactors
        · have h11_dvd := h11_dvd_k₀_of h3 h5 h11
          have h11_le : 11 ≤ k₀ := Nat.le_of_dvd hk₀_pos h11_dvd
          calc
            9945 ≤ 11 * 2145 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h11_le hrad_2145
            _ = m₀ := hm₀_eq
        · have hrad := hbranch_35_not11 h3 h5 h11
          calc
            9945 = 3 * 3315 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
            _ = m₀ := hm₀_eq
      · rcases hbranch_3_not5 h3 h5 with hrad | hpf
        · calc
            9945 ≤ 3 * 3927 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
            _ = m₀ := hm₀_eq
        · obtain ⟨hrad3003, h7or13⟩ := hexact_371113 hpf
          have h7_le : 7 ≤ k₀ := by
            rcases h7or13 with h7 | h13
            · exact Nat.le_of_dvd hk₀_pos h7
            · exact le_trans (by decide : 7 ≤ 13) (Nat.le_of_dvd hk₀_pos h13)
          calc
            9945 ≤ 7 * 3003 := by norm_num
            _ ≤ k₀ * radical m₀ := Nat.mul_le_mul h7_le hrad3003
            _ = m₀ := hm₀_eq
    · have hrad := hbranch_not3 h3
      calc
        9945 ≤ 3 * 5005 := by norm_num
        _ ≤ k₀ * radical m₀ := Nat.mul_le_mul hk3 hrad
        _ = m₀ := hm₀_eq
  exact ⟨hω_m₀, hrad_2145, hm₀_3315, hm₀_e1, hm₀_e2⟩

private theorem finset_card_three_sorted_lc3 {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁ < q₂ ∧ q₂ < q₃ ∧ S = {q₁, q₂, q₃} := by
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := hcard
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · exact ⟨a, b, c, hab_lt, hbc_lt, hS⟩
    · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · refine ⟨a, c, b, hac_lt, hcb_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, a, b, hca_lt, hab_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
    · refine ⟨b, a, c, hba_lt, hac_lt, ?_⟩
      rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
      · refine ⟨b, c, a, hbc_lt, hca_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨c, b, a, hcb_lt, hba_lt, ?_⟩
        rw [hS]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem lt_three_pow_pred_lc3 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : ℓ < 3 ^ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 3 := ⟨ℓ - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]
    omega

private theorem m0_prime_sigma_minFac_edge_lc3
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hr_m₀ : r ∈ (nonGeneratorPart P q₀).primeFactors) :
    let ℓ := (2 * P.m.factorization r + 1).minFac
    ℓ.Prime ∧ Odd ℓ ∧ 3 ≤ ℓ ∧ ℓ ∣ 2 * P.m.factorization r + 1 ∧
    σ 1 (r ^ (ℓ - 1)) ∣ P.index ∧
    ∃ t ∈ P.index.primeFactors, t ≠ ℓ ∧ (2 * ℓ) ∣ (t - 1) := by
  intro ℓ
  set m₀ := nonGeneratorPart P q₀
  have hm_pos := m_pos_lc3 P
  have hd_pos := index_pos_lc3 P
  have hd_odd := index_odd_lc3 hodd P
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, _, _, _, _, hm₀_fact, hσm₀_dvd_d, _, _, _⟩ := hm₀_spec
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_m₀
  have hr_dvd_n : r ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hr_dvd_m : r ∣ P.m := dvd_trans (Nat.dvd_of_mem_primeFactors hr_m₀) ⟨q₀ ^ P.m.factorization q₀, hm₀_mul.symm⟩
    exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide : 2 ≠ 0)) _
  have hr_odd : Odd r := odd_of_dvd_odd_lc3 hodd hr_dvd_n
  have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have he_pos : 1 ≤ P.m.factorization r := by
    rw [← hm₀_fact r hr_m₀]
    exact (hr_prime.dvd_iff_one_le_factorization hm₀_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m₀)
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ 2 * P.m.factorization r + 1 := Nat.minFac_dvd _
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_lc3 ⟨P.m.factorization r, rfl⟩ hℓ_dvd
  have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ_prime.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
  have hσ_dvd_er : σ 1 (r ^ (ℓ - 1)) ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
    apply Int.natCast_dvd_natCast.mp
    rw [cyclotomic_sigma_factorization r (ℓ - 1) hr_prime,
      cyclotomic_sigma_factorization r (2 * P.m.factorization r) hr_prime]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    have hsucc : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
    rw [hsucc]
    exact Finset.erase_subset_erase 1 (Nat.divisors_subset_of_dvd (by omega) hℓ_dvd)
  have hσ_dvd_d : σ 1 (r ^ (ℓ - 1)) ∣ P.index := by
    have hdvd_m₀ : σ 1 (r ^ (2 * m₀.factorization r)) ∣ σ 1 (m₀ ^ 2) :=
      sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos hr_m₀
    rw [hm₀_fact r hr_m₀] at hdvd_m₀
    exact dvd_trans hσ_dvd_er (dvd_trans hdvd_m₀ hσm₀_dvd_d)
  have hσ_pos : 0 < σ 1 (r ^ (ℓ - 1)) := sigma_prime_pow_pos_lc3 hr_prime (ℓ - 1)
  have hfact_le1 : (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ 1 := by
    by_cases hmod : ℓ ∣ r - 1
    · have hfl := factorization_sigma_prime_pow_eq_of_mod_one (m := ℓ) hℓ_prime hℓ_odd hr_prime hmod
        (by omega)
      rw [hfl, hℓ_prime.factorization_self]
    · have hℓ_ndvd : ¬ (ℓ ∣ σ 1 (r ^ (ℓ - 1))) := by
        intro hℓ_dvd_σ
        have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (ℓ - 1)
        have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
        rw [hℓ_sub] at hgeom
        have hcop_r : Nat.Coprime r (σ 1 (r ^ (ℓ - 1))) :=
          coprime_prime_sigma_one_prime_pow hr_prime (ℓ - 1)
        have hℓ_ndvd_r : ¬ (ℓ ∣ r) := fun hℓr ↦ hℓ_prime.not_dvd_one
          (by rw [← hcop_r.gcd_eq_one]; exact Nat.dvd_gcd hℓr hℓ_dvd_σ)
        have : Fact ℓ.Prime := ⟨hℓ_prime⟩
        have hr_ne0 : (r : ZMod ℓ) ≠ 0 := fun h0 ↦ hℓ_ndvd_r ((ZMod.natCast_eq_zero_iff r ℓ).mp h0)
        have hpow_ℓ : (r : ZMod ℓ) ^ ℓ = 1 := by
          have h1 : 1 ≤ r ^ ℓ := Nat.one_le_pow ℓ r hr_prime.pos
          have hdvd_sub : ℓ ∣ r ^ ℓ - 1 := by
            have hsub : r ^ ℓ - 1 = (r - 1) * σ 1 (r ^ (ℓ - 1)) := by omega
            rw [hsub]
            exact dvd_mul_of_dvd_right hℓ_dvd_σ _
          have h0 : ((r ^ ℓ - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd_sub
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
          exact h0
        have hfermat : (r : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
        have hr_eq1 : (r : ZMod ℓ) = 1 := by
          have hmul : (r : ZMod ℓ) ^ ℓ = (r : ZMod ℓ) ^ (ℓ - 1) * (r : ZMod ℓ) := by
            conv_lhs => arg 2; rw [← hℓ_sub]
            rw [pow_succ]
          rw [hpow_ℓ, hfermat, one_mul] at hmul
          exact hmul.symm
        apply hmod
        have h0 : ((r - 1 : ℕ) : ZMod ℓ) = 0 := by
          rw [Nat.cast_sub hr_prime.one_le, Nat.cast_one, hr_eq1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
      rw [Nat.factorization_eq_zero_of_not_dvd hℓ_ndvd]
      omega
  have hℓ_lt_σ : ℓ < σ 1 (r ^ (ℓ - 1)) := by
    have h1 := lt_three_pow_pred_lc3 hℓ_ge3
    have h2 : 3 ^ (ℓ - 1) ≤ r ^ (ℓ - 1) := Nat.pow_le_pow_left hr_ge3 (ℓ - 1)
    have h3 := prime_pow_lt_sigma_lc3 hr_prime (by omega : 1 ≤ ℓ - 1)
    omega
  have hex_t : ∃ t ∈ (σ 1 (r ^ (ℓ - 1))).primeFactors, t ≠ ℓ := by
    by_contra hnone
    have hsub : (σ 1 (r ^ (ℓ - 1))).primeFactors ⊆ {ℓ} := by
      intro t ht
      rw [Finset.mem_singleton]
      by_contra hne
      exact hnone ⟨t, ht, hne⟩
    by_cases hmem : ℓ ∈ (σ 1 (r ^ (ℓ - 1))).primeFactors
    · have hpf_eq : (σ 1 (r ^ (ℓ - 1))).primeFactors = {ℓ} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      have hprod := Nat.prod_factorization_pow_eq_self hσ_pos.ne'
      change (∏ x ∈ (σ 1 (r ^ (ℓ - 1))).factorization.support,
        x ^ (σ 1 (r ^ (ℓ - 1))).factorization x) = _ at hprod
      rw [Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
      have hpow_le : ℓ ^ (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ ℓ := by
        calc
          ℓ ^ (σ 1 (r ^ (ℓ - 1))).factorization ℓ ≤ ℓ ^ 1 :=
            Nat.pow_le_pow_right hℓ_prime.pos hfact_le1
          _ = ℓ := pow_one ℓ
      rw [hprod] at hpow_le
      omega
    · have hpf_eq : (σ 1 (r ^ (ℓ - 1))).primeFactors = ∅ := by
        ext t
        simp only [Finset.notMem_empty, iff_false]
        intro ht
        exact hmem (Finset.mem_singleton.mp (hsub ht) ▸ ht)
      have hprod := Nat.prod_factorization_pow_eq_self hσ_pos.ne'
      change (∏ x ∈ (σ 1 (r ^ (ℓ - 1))).factorization.support,
        x ^ (σ 1 (r ^ (ℓ - 1))).factorization x) = _ at hprod
      rw [Nat.support_factorization, hpf_eq, Finset.prod_empty] at hprod
      omega
  obtain ⟨t, ht_pf, ht_ne⟩ := hex_t
  have ht_prime : t.Prime := Nat.prime_of_mem_primeFactors ht_pf
  have ht_dvd_σ : t ∣ σ 1 (r ^ (ℓ - 1)) := Nat.dvd_of_mem_primeFactors ht_pf
  have ht_dvd_d : t ∣ P.index := dvd_trans ht_dvd_σ hσ_dvd_d
  have ht_mem_d : t ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨ht_prime, ht_dvd_d, hd_pos.ne'⟩
  have ht_odd : Odd t := odd_of_dvd_odd_lc3 hd_odd ht_dvd_d
  have hℓ_dvd_t1 : ℓ ∣ t - 1 := by
    have hcop_rt : ¬ (t ∣ r) := by
      intro htr
      have hcop_r : Nat.Coprime r (σ 1 (r ^ (ℓ - 1))) :=
        coprime_prime_sigma_one_prime_pow hr_prime (ℓ - 1)
      exact ht_prime.not_dvd_one (by rw [← hcop_r.gcd_eq_one]; exact Nat.dvd_gcd htr ht_dvd_σ)
    have : Fact t.Prime := ⟨ht_prime⟩
    have hr_ne0 : (r : ZMod t) ≠ 0 := fun h0 ↦ hcop_rt ((ZMod.natCast_eq_zero_iff r t).mp h0)
    have hpow_t : (r : ZMod t) ^ ℓ = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_prime (ℓ - 1)
      have hℓ_sub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (by omega)
      rw [hℓ_sub] at hgeom
      have h1 : 1 ≤ r ^ ℓ := Nat.one_le_pow ℓ r hr_prime.pos
      have hdvd_sub : t ∣ r ^ ℓ - 1 := by
        have hsub : r ^ ℓ - 1 = (r - 1) * σ 1 (r ^ (ℓ - 1)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right ht_dvd_σ _
      have h0 : ((r ^ ℓ - 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ t).mpr hdvd_sub
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hord_dvd : orderOf (r : ZMod t) ∣ ℓ := orderOf_dvd_of_pow_eq_one hpow_t
    have hord_eq : orderOf (r : ZMod t) = ℓ := by
      rcases hℓ_prime.eq_one_or_self_of_dvd _ hord_dvd with h1 | hℓ_eq
      · exfalso
        have hr_z1 : (r : ZMod t) = 1 := orderOf_eq_one_iff.mp h1
        have hσ_z : ((σ 1 (r ^ (ℓ - 1)) : ℕ) : ZMod t) = (ℓ : ZMod t) := by
          rw [sigma_one_prime_pow hr_prime]
          simp only [Nat.cast_sum, Nat.cast_pow, hr_z1, one_pow, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, mul_one]
          rw [Nat.sub_add_cancel (by omega)]
        have h0 : ((σ 1 (r ^ (ℓ - 1)) : ℕ) : ZMod t) = 0 :=
          (ZMod.natCast_eq_zero_iff _ t).mpr ht_dvd_σ
        rw [hσ_z] at h0
        have ht_dvd_ℓ : t ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ t).mp h0
        exact ht_ne ((Nat.prime_dvd_prime_iff_eq ht_prime hℓ_prime).mp ht_dvd_ℓ)
      · exact hℓ_eq
    have hfermat : (r : ZMod t) ^ (t - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne0
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hfermat
  have h2ℓ_dvd_t1 : (2 * ℓ) ∣ (t - 1) := by
    have h2_dvd : 2 ∣ t - 1 := by
      have ht_mod := Nat.odd_iff.mp ht_odd
      omega
    exact (Nat.coprime_two_left.mpr hℓ_odd).mul_dvd_of_dvd_of_dvd h2_dvd hℓ_dvd_t1
  exact ⟨hℓ_prime, hℓ_odd, hℓ_ge3, hℓ_dvd, hσ_dvd_d, t, ht_mem_d, ht_ne, h2ℓ_dvd_t1⟩

private theorem omega_index_three_rad_ge_345_lc3
    {n q₀ q₁ q₂ q₃ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₁_prime : q₁.Prime) (hq₂_prime : q₂.Prime) (hq₃_prime : q₃.Prime)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₃_odd : Odd q₃)
    (hq₁₂ : q₁ < q₂) (hq₂₃ : q₂ < q₃)
    (hpf_d : P.index.primeFactors = {q₁, q₂, q₃}) :
    345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ := by
  have hd_pos := index_pos_lc3 P
  have h105_n : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have h105_d : ¬ (105 ∣ P.index) := fun h ↦ h105_n (by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right (dvd_trans h hd_dvd_m2) _)
  have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_prime.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
  have hq₂_ge5 : 5 ≤ q₂ := by have := Nat.odd_iff.mp hq₂_odd; omega
  have hq₃_ge11 : 11 ≤ q₃ := by
    by_contra hlt
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_le9 : q₃ ≤ 9 := by omega
    have hq₃_eq7 : q₃ = 7 := by
      rcases (by omega : q₃ = 7 ∨ q₃ = 9) with h7 | h9
      · exact h7
      · exact absurd (h9 ▸ hq₃_prime) (by decide)
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    have hq₁_mod := Nat.odd_iff.mp hq₁_odd
    have hq₂_eq5 : q₂ = 5 := by omega
    have hq₁_eq3 : q₁ = 3 := by omega
    apply h105_d
    have h3 : 3 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₁_eq3]; simp)
    have h5 : 5 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₂_eq5]; simp)
    have h7 : 7 ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d, hq₃_eq7]; simp)
    have h15 := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
  refine ⟨?_, hq₃_ge11⟩
  by_contra hlt
  have hlt345 : q₁ * q₂ * q₃ < 345 := by omega
  have hq₁_lt7 : q₁ < 7 := by
    by_contra h7
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    have hq₂_ge11 : 11 ≤ q₂ := by
      rcases (by omega : q₂ = 9 ∨ 11 ≤ q₂) with h9 | h11
      · exact absurd (h9 ▸ hq₂_prime) (by decide)
      · exact h11
    have hq₃_ge13 : 13 ≤ q₃ := by have := Nat.odd_iff.mp hq₃_odd; omega
    have hmul : 7 * 11 * 13 ≤ q₁ * q₂ * q₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq₂_ge11) hq₃_ge13
    omega
  have hq₁_eq3 : q₁ = 3 := by
    have hq₁_mod := Nat.odd_iff.mp hq₁_odd
    rcases (by omega : q₁ = 3 ∨ q₁ = 5) with h3 | h5
    · exact h3
    · have hq₂_ge7 : 7 ≤ q₂ := by have := Nat.odd_iff.mp hq₂_odd; omega
      have hmul : 5 * 7 * 11 ≤ q₁ * q₂ * q₃ :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) hq₂_ge7) hq₃_ge11
      omega
  have hq₂_lt11 : q₂ < 11 := by
    by_contra h11
    have hq₃_ge13 : 13 ≤ q₃ := by have := Nat.odd_iff.mp hq₃_odd; omega
    have hmul : 3 * 11 * 13 ≤ q₁ * q₂ * q₃ :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hq₃_ge13
    omega
  have hq₂_cases : q₂ = 5 ∨ q₂ = 7 := by
    have hq₂_mod := Nat.odd_iff.mp hq₂_odd
    rcases (by omega : q₂ = 5 ∨ q₂ = 7 ∨ q₂ = 9) with h5 | h7 | h9
    · exact Or.inl h5
    · exact Or.inr h7
    · exact absurd (h9 ▸ hq₂_prime) (by decide)
  have hm₀_pf : (nonGeneratorPart P q₀).primeFactors = P.m.primeFactors.erase q₀ :=
    (alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.1
  have hmem_m_of_d : ∀ q ∈ P.index.primeFactors, q ∈ P.m.primeFactors := by
    intro q hq
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact Nat.mem_primeFactors.mpr
      ⟨hq_p, hq_p.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2), (m_pos_lc3 P).ne'⟩
  have htwo_of_three : ∀ {a b : ℕ}, a ≠ b → a ∈ P.index.primeFactors → b ∈ P.index.primeFactors →
      a ∈ (nonGeneratorPart P q₀).primeFactors ∨ b ∈ (nonGeneratorPart P q₀).primeFactors := by
    intro a b hab ha hb
    rw [hm₀_pf, Finset.mem_erase, Finset.mem_erase]
    by_cases haq : a = q₀
    · exact Or.inr ⟨fun h ↦ hab (haq.trans h.symm), hmem_m_of_d b hb⟩
    · exact Or.inl ⟨haq, hmem_m_of_d a ha⟩
  have hbad_prime_factor : ∀ {r p_bad : ℕ}, p_bad.Prime → p_bad ∣ P.index →
      p_bad ∉ ({q₁, q₂, q₃} : Finset ℕ) → False := by
    intro r p_bad hp_bad hdvd_d hnot_in
    have hmem : p_bad ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_bad, hdvd_d, hd_pos.ne'⟩
    rw [hpf_d] at hmem
    exact hnot_in hmem
  rcases hq₂_cases with hq₂_eq5 | hq₂_eq7
  · have hq₃_lt23 : q₃ < 23 := by
      have hmul : 3 * 5 * 23 = 345 := by decide
      rw [hq₁_eq3, hq₂_eq5] at hlt345
      omega
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_cases : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 17 ∨ q₃ = 19 := by
      rcases (by omega : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 15 ∨ q₃ = 17 ∨ q₃ = 19 ∨ q₃ = 21) with
        h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd (h ▸ hq₃_prime) (by decide)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd (h ▸ hq₃_prime) (by decide)
    rcases hq₃_cases with hq₃_eq11 | hq₃_eq13 | hq₃_eq17 | hq₃_eq19
    · have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have h11_mem : 11 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq11]; simp
      rcases htwo_of_three (by decide : 5 ≠ 11) h5_mem h11_mem with hr5 | hr11
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ5 : (2 * P.m.factorization 5 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 5 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
        rw [hℓ5] at hσ_dvd
        have h71_σ : 71 ∣ σ 1 (5 ^ (5 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h71_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq11]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr11
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ5 : (2 * P.m.factorization 11 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
        rw [hℓ5] at hσ_dvd
        have h3221_σ : 3221 ∣ σ 1 (11 ^ (5 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
        exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h3221_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq11]; decide)
    · have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have h13_mem : 13 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq13]; simp
      rcases htwo_of_three (by decide : 5 ≠ 13) h5_mem h13_mem with hr5 | hr13
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 5 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 5 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 5 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 5 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 5 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 5 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h31_σ : 31 ∣ σ 1 (5 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h31_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq13]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 13 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 13 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 13 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 13 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 13 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h61_σ : 61 ∣ σ 1 (13 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num
        exact hbad_prime_factor (r := 13) (by norm_num) (dvd_trans h61_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq13]; decide)
    · have h3_mem : 3 ∈ P.index.primeFactors := by rw [hpf_d, hq₁_eq3]; simp
      have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      have hno17 : ∀ r ∈ (nonGeneratorPart P q₀).primeFactors, False := by
        intro r hr
        obtain ⟨_, hodd_ℓ, hℓ3, _, _, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr
        set ℓ := (2 * P.m.factorization r + 1).minFac
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq17] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        rcases ht_d with rfl | rfl | rfl
        · have : 2 * ℓ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
        · have : 2 * ℓ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
        · have hdvd8 : ℓ ∣ 8 := by
            have hmul : 2 * ℓ ∣ 2 * 8 := h2ℓ
            exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
          have h1 : ℓ = 1 := by
            have h2 := Nat.dvd_prime_pow Nat.prime_two |>.mp
              (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hdvd8)
            rcases h2 with ⟨j, _, hj⟩
            have hj0 : j = 0 := by
              by_contra hne
              have : 2 ∣ ℓ := by rw [hj]; exact dvd_pow_self 2 hne
              obtain ⟨u, hu⟩ := this
              have := Nat.odd_iff.mp hodd_ℓ
              omega
            rw [hj, hj0, pow_zero]
          omega
      rcases htwo_of_three (by decide : 3 ≠ 5) h3_mem h5_mem with hr3 | hr5
      · exact hno17 3 hr3
      · exact hno17 5 hr5
    · have h3_mem : 3 ∈ P.index.primeFactors := by rw [hpf_d, hq₁_eq3]; simp
      have h5_mem : 5 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq5]; simp
      rcases htwo_of_three (by decide : 3 ≠ 5) h3_mem h5_mem with hr3 | hr5
      · obtain ⟨hprime, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr3
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq19] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 3 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have hdvd9 : (2 * P.m.factorization 3 + 1).minFac ∣ 9 := by
              have hmul : 2 * (2 * P.m.factorization 3 + 1).minFac ∣ 2 * 9 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hdvd3 := hprime.dvd_of_dvd_pow
              (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hdvd9)
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3).resolve_left (by omega)
        rw [hℓ3_eq] at hσ_dvd
        have h13_σ : 13 ∣ σ 1 (3 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; norm_num
        exact hbad_prime_factor (r := 3) (by norm_num) (dvd_trans h13_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq19]; decide)
      · obtain ⟨hprime, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr5
        rw [hpf_d, hq₁_eq3, hq₂_eq5, hq₃_eq19] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 5 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have : 2 * _ ≤ 4 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have hdvd9 : (2 * P.m.factorization 5 + 1).minFac ∣ 9 := by
              have hmul : 2 * (2 * P.m.factorization 5 + 1).minFac ∣ 2 * 9 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hdvd3 := hprime.dvd_of_dvd_pow
              (by simpa only [show (9 : ℕ) = 3 ^ 2 by decide] using hdvd9)
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd3).resolve_left (by omega)
        rw [hℓ3_eq] at hσ_dvd
        have h31_σ : 31 ∣ σ 1 (5 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 5)]; norm_num
        exact hbad_prime_factor (r := 5) (by norm_num) (dvd_trans h31_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq5, hq₃_eq19]; decide)
  · have hq₃_lt17 : q₃ < 17 := by
      rw [hq₁_eq3, hq₂_eq7] at hlt345
      omega
    have hq₃_mod := Nat.odd_iff.mp hq₃_odd
    have hq₃_cases : q₃ = 11 ∨ q₃ = 13 := by
      rcases (by omega : q₃ = 11 ∨ q₃ = 13 ∨ q₃ = 15) with h11 | h13 | h15
      · exact Or.inl h11
      · exact Or.inr h13
      · exact absurd (h15 ▸ hq₃_prime) (by decide)
    rcases hq₃_cases with hq₃_eq11 | hq₃_eq13
    · have h7_mem : 7 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq7]; simp
      have h11_mem : 11 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq11]; simp
      rcases htwo_of_three (by decide : 7 ≠ 11) h7_mem h11_mem with hr7 | hr11
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ_cases : (2 * P.m.factorization 7 + 1).minFac = 3 ∨
            (2 * P.m.factorization 7 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
        rcases hℓ_cases with hℓ3_eq | hℓ5_eq
        · rw [hℓ3_eq] at hσ_dvd
          have h19_σ : 19 ∣ σ 1 (7 ^ (3 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
          exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h19_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
        · rw [hℓ5_eq] at hσ_dvd
          have h2801_σ : 2801 ∣ σ 1 (7 ^ (5 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
          exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h2801_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr11
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq11] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ_cases : (2 * P.m.factorization 11 + 1).minFac = 3 ∨
            (2 * P.m.factorization 11 + 1).minFac = 5 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inl (((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
          · have h2_dvd : (2 * P.m.factorization 11 + 1).minFac ∣ 5 := by
              have hmul : 2 * (2 * P.m.factorization 11 + 1).minFac ∣ 2 * 5 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact Or.inr (((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega))
        rcases hℓ_cases with hℓ3_eq | hℓ5_eq
        · rw [hℓ3_eq] at hσ_dvd
          have h19_σ : 19 ∣ σ 1 (11 ^ (3 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
          exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h19_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
        · rw [hℓ5_eq] at hσ_dvd
          have h5_σ : 5 ∣ σ 1 (11 ^ (5 - 1)) := by
            rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; norm_num
          exact hbad_prime_factor (r := 11) (by norm_num) (dvd_trans h5_σ hσ_dvd)
            (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq11]; decide)
    · have h7_mem : 7 ∈ P.index.primeFactors := by rw [hpf_d, hq₂_eq7]; simp
      have h13_mem : 13 ∈ P.index.primeFactors := by rw [hpf_d, hq₃_eq13]; simp
      rcases htwo_of_three (by decide : 7 ≠ 13) h7_mem h13_mem with hr7 | hr13
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 7 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
          · have h2_dvd : (2 * P.m.factorization 7 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 7 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 7 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 7 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 7 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 7 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr7).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h19_σ : 19 ∣ σ 1 (7 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; norm_num
        exact hbad_prime_factor (r := 7) (by norm_num) (dvd_trans h19_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq13]; decide)
      · obtain ⟨_, _, hℓ3, _, hσ_dvd, t, ht_d, _, h2ℓ⟩ :=
          m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13
        rw [hpf_d, hq₁_eq3, hq₂_eq7, hq₃_eq13] at ht_d
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_d
        have hℓ3_eq : (2 * P.m.factorization 13 + 1).minFac = 3 := by
          rcases ht_d with rfl | rfl | rfl
          · have : 2 * _ ≤ 2 := Nat.le_of_dvd (by decide) h2ℓ; omega
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 3 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 3 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            exact ((by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd _ h2_dvd).resolve_left (by omega)
          · have h2_dvd : (2 * P.m.factorization 13 + 1).minFac ∣ 6 := by
              have hmul : 2 * (2 * P.m.factorization 13 + 1).minFac ∣ 2 * 6 := h2ℓ
              exact Nat.dvd_of_mul_dvd_mul_left (by decide) hmul
            have hle6 : (2 * P.m.factorization 13 + 1).minFac ≤ 6 := Nat.le_of_dvd (by decide) h2_dvd
            have hne4 : (2 * P.m.factorization 13 + 1).minFac ≠ 4 := fun h4 ↦ by
              rw [h4] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne5 : (2 * P.m.factorization 13 + 1).minFac ≠ 5 := fun h5 ↦ by
              rw [h5] at h2_dvd; exact absurd h2_dvd (by decide)
            have hne6 : (2 * P.m.factorization 13 + 1).minFac ≠ 6 := fun h6 ↦ by
              have := (m0_prime_sigma_minFac_edge_lc3 hodd hperf P hα1 hq₀ hp_dvd hr13).1
              rw [h6] at this; exact absurd this (by decide)
            omega
        rw [hℓ3_eq] at hσ_dvd
        have h61_σ : 61 ∣ σ 1 (13 ^ (3 - 1)) := by
          rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; norm_num
        exact hbad_prime_factor (r := 13) (by norm_num) (dvd_trans h61_σ hσ_dvd)
          (by rw [hq₁_eq3, hq₂_eq7, hq₃_eq13]; decide)

/-- **[Block 1 — Thm 2 (`100% ℕ`)]** Universal unconditional lower-bound strengthenings on `α = 1` for
all `g ≥ 1`: `3315 ≤ m₀`, `10989227 ≤ P.index`, specializations `e₀ = 1` (`49725 ≤ m₀`) and
`e₀ = 2` (`9945 ≤ m₀`), and lower bound `3 ≤ ω(P.index) → 345 ≤ radical P.index`. -/
theorem alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (4 ≤ omega m₀ ∧ 2145 ≤ radical m₀ ∧ 3315 ≤ m₀ ∧
      10989227 ≤ σ 1 (m₀ ^ 2) ∧ 10989227 ≤ P.index ∧ 10989227 * P.p < 2 * P.m ^ 2) ∧
    (P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index ∧ 11002489 * P.p < 2 * P.m ^ 2) ∧
    (1 < g → 32967681 ≤ P.index ∧ 32967681 * P.p < 2 * P.m ^ 2) ∧
    (e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ σ 1 (m₀ ^ 2) ∧ 2472575627 ≤ P.index ∧
      (1 < g → 7417726881 ≤ P.index)) ∧
    (e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ σ 1 (m₀ ^ 2) ∧ 98903027 ≤ P.index ∧
      (1 < g → 296709081 ≤ P.index)) ∧
    (3 ≤ omega P.index → 345 ≤ radical P.index ∧ ∃ q ∈ P.index.primeFactors, 11 ≤ q) ∧
    (omega P.index = 3 →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        radical P.index = q₁ * q₂ * q₃ ∧ 345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ ∧
        (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃)) := by
  intro m₀ e₀ g
  have hd_pos := index_pos_lc3 P
  have hd_odd := index_odd_lc3 hodd P
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hm₀_pos, hm₀_mul, _, _, _, _, _, hσm₀_dvd_d, hm₀_sq_lt_σm₀, _, _⟩ := hm₀_spec
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hg_pos, _, hg_odd, _, hd_eq_gσ, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hstruct
  have hm₀_dvd_n : m₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨q₀ ^ e₀, hm₀_mul.symm⟩ (by decide : 2 ≠ 0)) _
  have hm₀_odd : Odd m₀ := odd_of_dvd_odd_lc3 hodd hm₀_dvd_n
  have hσm₀_odd : Odd (σ 1 (m₀ ^ 2)) := odd_of_dvd_odd_lc3 hd_odd hσm₀_dvd_d
  have hσm₀_ge : m₀ ^ 2 + 2 ≤ σ 1 (m₀ ^ 2) :=
    sigma_one_sq_ge_add_two_lc3 hm₀_odd hm₀_sq_lt_σm₀ hσm₀_odd
  have hprod_lt_of : ∀ K : ℕ, K ≤ P.index → K * P.p < 2 * P.m ^ 2 := by
    intro K hK
    have hσlt := (sigma_m_sq_lt_two_mul_m_sq n P).2
    rw [hα1, pow_one, mul_comm P.p P.index] at hσlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P.p hK) hσlt
  obtain ⟨hω4, hrad2145, hm₀_3315, hm₀_e1, hm₀_e2⟩ :=
    m0_ge_3315_and_e0_spec_lc3 hodd hperf P hα1 hq₀ hp_dvd
  have hσm₀_univ : 10989227 ≤ σ 1 (m₀ ^ 2) := by
    have hsq : 3315 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_3315 2
    have h1 : 10989225 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
    omega
  have hd_univ : 10989227 ≤ P.index := le_trans hσm₀_univ (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
  have hs1_part : P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index ∧ 11002489 * P.p < 2 * P.m ^ 2 := by
    intro hs1
    have hd_u2 : P.index = P.u ^ 2 := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul]
    have hu_odd : Odd P.u := u_odd_lc3 hodd P
    have hu_gt : 3315 < P.u := by
      by_contra hle
      have hu2_le : P.u ^ 2 ≤ 3315 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hsq : 3315 ^ 2 = 10989225 := by norm_num
      rw [← hd_u2, hsq] at hu2_le
      omega
    have hu_mod := Nat.odd_iff.mp hu_odd
    have hu_ge : 3317 ≤ P.u := by omega
    have hd_ge : 11002489 ≤ P.index := by
      rw [hd_u2]
      have hsq : 3317 ^ 2 ≤ P.u ^ 2 := Nat.pow_le_pow_left hu_ge 2
      norm_num at hsq
      exact hsq
    exact ⟨hu_ge, hd_ge, hprod_lt_of 11002489 hd_ge⟩
  have hg_gt1_part : 1 < g → 32967681 ≤ P.index ∧ 32967681 * P.p < 2 * P.m ^ 2 := by
    intro hg1
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    have hd_ge : 32967681 ≤ P.index := by
      calc
        32967681 = 3 * 10989227 := by norm_num
        _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσm₀_univ
        _ = P.index := hd_eq_gσ.symm
    exact ⟨hd_ge, hprod_lt_of 32967681 hd_ge⟩
  have he1_part : e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ σ 1 (m₀ ^ 2) ∧ 2472575627 ≤ P.index ∧
      (1 < g → 7417726881 ≤ P.index) := by
    intro he1
    have hm₀_ge := hm₀_e1 he1
    have hσ_ge : 2472575627 ≤ σ 1 (m₀ ^ 2) := by
      have hsq : 49725 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_ge 2
      have h1 : 2472575625 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
      omega
    have hd_ge : 2472575627 ≤ P.index := le_trans hσ_ge (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
    refine ⟨hm₀_ge, hσ_ge, hd_ge, fun hg1 ↦ ?_⟩
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    calc
      7417726881 = 3 * 2472575627 := by norm_num
      _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσ_ge
      _ = P.index := hd_eq_gσ.symm
  have he2_part : e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ σ 1 (m₀ ^ 2) ∧ 98903027 ≤ P.index ∧
      (1 < g → 296709081 ≤ P.index) := by
    intro he2
    have hm₀_ge := hm₀_e2 he2
    have hσ_ge : 98903027 ≤ σ 1 (m₀ ^ 2) := by
      have hsq : 9945 ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hm₀_ge 2
      have h1 : 98903025 ≤ m₀ ^ 2 := by norm_num at hsq; exact hsq
      omega
    have hd_ge : 98903027 ≤ P.index := le_trans hσ_ge (Nat.le_of_dvd hd_pos hσm₀_dvd_d)
    refine ⟨hm₀_ge, hσ_ge, hd_ge, fun hg1 ↦ ?_⟩
    have hg_mod := Nat.odd_iff.mp hg_odd
    have hg3 : 3 ≤ g := by omega
    calc
      296709081 = 3 * 98903027 := by norm_num
      _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul hg3 hσ_ge
      _ = P.index := hd_eq_gσ.symm
  have hω3_exact : omega P.index = 3 →
      ∃ q₁ q₂ q₃ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ Odd q₁ ∧ Odd q₂ ∧ Odd q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ P.index.primeFactors = {q₁, q₂, q₃} ∧
        radical P.index = q₁ * q₂ * q₃ ∧ 345 ≤ q₁ * q₂ * q₃ ∧ 11 ≤ q₃ ∧
        (q₀ = q₁ ∨ q₀ = q₂ ∨ q₀ = q₃) := by
    intro hω3
    obtain ⟨q₁, q₂, q₃, hq₁₂, hq₂₃, hpf_d⟩ := finset_card_three_sorted_lc3 hω3
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp)
    have hq₁_o : Odd q₁ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hq₂_o : Odd q₂ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hq₃_o : Odd q₃ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp))
    have hrad_eq : radical P.index = q₁ * q₂ * q₃ := by
      unfold radical
      rw [hpf_d,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton, mul_assoc]
    obtain ⟨h345, h11⟩ := omega_index_three_rad_ge_345_lc3 hodd hperf P hα1 hq₀ hp_dvd
      hq₁_p hq₂_p hq₃_p hq₁_o hq₂_o hq₃_o hq₁₂ hq₂₃ hpf_d
    have hq₀_dvd_d : q₀ ∣ P.index :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀, hq₀_dvd_d, hd_pos.ne'⟩
    rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₀_mem_d
    exact ⟨q₁, q₂, q₃, hq₁_p, hq₂_p, hq₃_p, hq₁_o, hq₂_o, hq₃_o, hq₁₂, hq₂₃, hpf_d, hrad_eq,
      h345, h11, hq₀_mem_d⟩
  have hω3_ge : 3 ≤ omega P.index → 345 ≤ radical P.index ∧ ∃ q ∈ P.index.primeFactors, 11 ≤ q := by
    intro hω3
    by_cases heq3 : omega P.index = 3
    · obtain ⟨q₁, q₂, q₃, _, _, _, _, _, _, _, _, hpf_d, hrad_eq, h345, h11, _⟩ := hω3_exact heq3
      exact ⟨hrad_eq ▸ h345, q₃, by rw [hpf_d]; simp, h11⟩
    · have hω4_d : 4 ≤ omega P.index := by omega
      have h105_d : ¬ (105 ∣ P.index) := fun h ↦ sylvester_not_dvd_105 n hodd hperf (by
        conv_rhs => rw [P.hn_eq]
        have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
          dsimp only [OddPerfectParams.index, OddPerfectParams.m]
          exact ⟨P.s * P.v ^ 2, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_trans h hd_dvd_m2) _)
      have hrad := radical_ge_2145_of_four_omega_lc3 hd_pos hd_odd h105_d hω4_d
      have hex11 : ∃ q ∈ P.index.primeFactors, 11 ≤ q := by
        by_contra hnone
        have hsub : P.index.primeFactors ⊆ {3, 5, 7} := by
          intro q hq
          have hq_p := Nat.prime_of_mem_primeFactors hq
          have hq_o := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors hq)
          have hq_lt11 : q < 11 := by
            by_contra h11
            exact hnone ⟨q, hq, by omega⟩
          have hq_mod := Nat.odd_iff.mp hq_o
          have hq2 := hq_p.two_le
          rcases (by omega : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9) with rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · exact absurd hq_p (by decide)
        have hcard : omega P.index ≤ ({3, 5, 7} : Finset ℕ).card := Finset.card_le_card hsub
        rw [show ({3, 5, 7} : Finset ℕ).card = 3 by decide] at hcard
        omega
      exact ⟨by omega, hex11⟩
  exact ⟨⟨hω4, hrad2145, hm₀_3315, hσm₀_univ, hd_univ, hprod_lt_of 10989227 hd_univ⟩,
    hs1_part, hg_gt1_part, he1_part, he2_part, hω3_ge, hω3_exact⟩

/-! ### Block 2 — Exact LTE decomposition of `g` & rigidity for `g ∈ {3, 5}` (`T3`) -/

private theorem sigma_prime_pow_mul_split_lc3 {q : ℕ} (hq : q.Prime) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    σ 1 (q ^ (a * b - 1)) =
      (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) := by
  have hsum : ∀ k : ℕ,
      ∑ i ∈ Finset.range (a * k), q ^ i =
        (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range k, (q ^ a) ^ j) := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add, ← pow_mul, mul_comm]
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsub : a * b - 1 + 1 = a * b := Nat.sub_add_cancel hab
  rw [sigma_one_prime_pow hq, hsub]
  exact hsum b

private theorem cofactor_lte_ram_unram_split_lc3
    {g q₀ e₀ : ℕ} (hq₀_prime : q₀.Prime) (hg_pos : 0 < g) (hg_odd : Odd g)
    (hg_cop_q₀ : Nat.Coprime g q₀) (hg_dvd_σ : g ∣ σ 1 (q₀ ^ (2 * e₀))) :
    ∃ g_ram g_unram : ℕ,
      0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
      g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
      (∀ r ∈ g_ram.primeFactors,
        q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r) ∧
      (∀ r ∈ g_unram.primeFactors,
        q₀ % r ≠ 1 ∧ 7 ≤ r ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1)) ∧
      (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1) := by
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := sigma_prime_pow_pos_lc3 hq₀_prime (2 * e₀)
  set S_ram : Finset ℕ := g.primeFactors.filter (fun r ↦ q₀ % r = 1)
  set S_unram : Finset ℕ := g.primeFactors.filter (fun r ↦ q₀ % r ≠ 1)
  set g_ram : ℕ := ∏ r ∈ S_ram, r ^ g.factorization r
  set g_unram : ℕ := ∏ r ∈ S_unram, r ^ g.factorization r
  have hg_ram_pos : 0 < g_ram := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hg_unram_pos : 0 < g_unram := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hg_split : g = g_ram * g_unram := by
    have hprod := (Nat.prod_factorization_pow_eq_self hg_pos.ne').symm
    change g = ∏ r ∈ g.factorization.support, r ^ g.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    have hdisj : Disjoint S_ram S_unram := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
    have hunion : S_ram ∪ S_unram = g.primeFactors := by
      ext r
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hmod : q₀ % r = 1
      · simp only [hmod, and_true, ne_eq, not_true_eq_false, and_false, or_false]
      · simp only [hmod, and_false, ne_eq, not_false_eq_true, and_true, false_or]
    rw [hprod, ← hunion, Finset.prod_union hdisj]
  have hg_ram_odd : Odd g_ram := odd_of_dvd_odd_lc3 hg_odd ⟨g_unram, hg_split⟩
  have hg_unram_odd : Odd g_unram :=
    odd_of_dvd_odd_lc3 hg_odd ⟨g_ram, by rw [hg_split, mul_comm]⟩
  have hg_ram_pf : g_ram.primeFactors = S_ram := by
    ext r
    constructor
    · intro hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ x ∈ S_ram, x ^ g.factorization x := Nat.dvd_of_mem_primeFactors hr
      by_contra hnot
      have hcop : Nat.Coprime r (∏ x ∈ S_ram, x ^ g.factorization x) :=
        Nat.Coprime.prod_right fun x hx ↦
          ((Nat.coprime_primes hr_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1)).mpr
            fun heq ↦ hnot (heq ▸ hx)).pow_right _
      exact hr_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
    · intro hr
      have hr_g := (Finset.mem_filter.mp hr).1
      have hr_prime := Nat.prime_of_mem_primeFactors hr_g
      have hpow_dvd : r ^ g.factorization r ∣ g_ram :=
        Finset.dvd_prod_of_mem (fun x ↦ x ^ g.factorization x) hr
      have hr_e1 : 1 ≤ g.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_g)
      exact Nat.mem_primeFactors.mpr
        ⟨hr_prime, dvd_trans (by simpa only [pow_one] using pow_dvd_pow r hr_e1) hpow_dvd,
          hg_ram_pos.ne'⟩
  have hg_unram_pf : g_unram.primeFactors = S_unram := by
    ext r
    constructor
    · intro hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ ∏ x ∈ S_unram, x ^ g.factorization x := Nat.dvd_of_mem_primeFactors hr
      by_contra hnot
      have hcop : Nat.Coprime r (∏ x ∈ S_unram, x ^ g.factorization x) :=
        Nat.Coprime.prod_right fun x hx ↦
          ((Nat.coprime_primes hr_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1)).mpr
            fun heq ↦ hnot (heq ▸ hx)).pow_right _
      exact hr_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
    · intro hr
      have hr_g := (Finset.mem_filter.mp hr).1
      have hr_prime := Nat.prime_of_mem_primeFactors hr_g
      have hpow_dvd : r ^ g.factorization r ∣ g_unram :=
        Finset.dvd_prod_of_mem (fun x ↦ x ^ g.factorization x) hr
      have hr_e1 : 1 ≤ g.factorization r :=
        (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_g)
      exact Nat.mem_primeFactors.mpr
        ⟨hr_prime, dvd_trans (by simpa only [pow_one] using pow_dvd_pow r hr_e1) hpow_dvd,
          hg_unram_pos.ne'⟩
  have hcop_ram_unram : Nat.Coprime g_ram g_unram := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set p := (g_ram.gcd g_unram).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne1
    have hp_dvd : p ∣ g_ram.gcd g_unram := Nat.minFac_dvd _
    have hp_ram : p ∈ g_ram.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_left _ _), hg_ram_pos.ne'⟩
    have hp_unram : p ∈ g_unram.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd (Nat.gcd_dvd_right _ _), hg_unram_pos.ne'⟩
    rw [hg_ram_pf, Finset.mem_filter] at hp_ram
    rw [hg_unram_pf, Finset.mem_filter] at hp_unram
    exact hp_unram.2 hp_ram.2
  have hram_mem_spec : ∀ r ∈ g_ram.primeFactors,
      q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r := by
    intro r hr
    rw [hg_ram_pf, Finset.mem_filter] at hr
    obtain ⟨hr_g, hmod1⟩ := hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_g
    have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_g
    have hr_odd : Odd r := odd_of_dvd_odd_lc3 hg_odd hr_dvd_g
    have hr_dvd_q1 : r ∣ q₀ - 1 := by
      have hq1 := hq₀_prime.one_le
      have hdiv := Nat.div_add_mod q₀ r
      rw [hmod1] at hdiv
      exact ⟨q₀ / r, by omega⟩
    have hfl := factorization_sigma_prime_pow_eq_of_mod_one (m := 2 * e₀ + 1)
      hr_prime hr_odd hq₀_prime hr_dvd_q1 (by omega)
    have hadd1 : 2 * e₀ + 1 - 1 = 2 * e₀ := by omega
    rw [hadd1] at hfl
    have hg_le_σ : g.factorization r ≤ (σ 1 (q₀ ^ (2 * e₀))).factorization r :=
      Nat.factorization_le_iff_dvd hg_pos.ne' hσ_pos.ne' |>.mpr hg_dvd_σ r
    rw [hfl] at hg_le_σ
    have hr_ge1_g : 1 ≤ g.factorization r :=
      (hr_prime.dvd_iff_one_le_factorization hg_pos.ne').mp hr_dvd_g
    have hr_ge1_2e1 : 1 ≤ (2 * e₀ + 1).factorization r := le_trans hr_ge1_g hg_le_σ
    have hr_dvd_2e1 : r ∣ 2 * e₀ + 1 :=
      (hr_prime.dvd_iff_one_le_factorization (by omega)).mpr hr_ge1_2e1
    exact ⟨hmod1, hr_dvd_2e1, hg_le_σ⟩
  have hg_ram_dvd : g_ram ∣ 2 * e₀ + 1 := by
    refine (Nat.factorization_le_iff_dvd hg_ram_pos.ne' (by omega)).mp fun r ↦ ?_
    by_cases hr : r ∈ g_ram.primeFactors
    · have hspec := hram_mem_spec r hr
      have hg_eq : g.factorization r = g_ram.factorization r := by
        have hr_not_unram : ¬ (r ∣ g_unram) := fun hd ↦ by
          have hr_p := Nat.prime_of_mem_primeFactors hr
          exact hr_p.not_dvd_one
            (by rw [← hcop_ram_unram.gcd_eq_one]; exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        rw [hg_split, Nat.factorization_mul hg_ram_pos.ne' hg_unram_pos.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hr_not_unram, add_zero]
      rw [← hg_eq]
      exact hspec.2.2
    · have h0 : g_ram.factorization r = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hr
      rw [h0]
      exact Nat.zero_le _
  have hunram_mem_spec : ∀ r ∈ g_unram.primeFactors,
      q₀ % r ≠ 1 ∧ 7 ≤ r ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1) := by
    intro r hr
    rw [hg_unram_pf, Finset.mem_filter] at hr
    obtain ⟨hr_g, hmod_ne1⟩ := hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_g
    have hr_dvd_g : r ∣ g := Nat.dvd_of_mem_primeFactors hr_g
    have hr_odd : Odd r := odd_of_dvd_odd_lc3 hg_odd hr_dvd_g
    have hr_ge3 : 3 ≤ r := by have := hr_prime.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_ndvd_q₀ : ¬ (r ∣ q₀) := fun hrq ↦ hr_prime.not_dvd_one
      (by rw [← hg_cop_q₀.gcd_eq_one]; exact Nat.dvd_gcd hr_dvd_g hrq)
    have hr_dvd_σ : r ∣ σ 1 (q₀ ^ (2 * e₀)) := dvd_trans hr_dvd_g hg_dvd_σ
    have : Fact r.Prime := ⟨hr_prime⟩
    have hq₀_ne0 : (q₀ : ZMod r) ≠ 0 := fun h0 ↦ hr_ndvd_q₀ ((ZMod.natCast_eq_zero_iff q₀ r).mp h0)
    have hpow_r : (q₀ : ZMod r) ^ (2 * e₀ + 1) = 1 := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_prime (2 * e₀)
      have h1 : 1 ≤ q₀ ^ (2 * e₀ + 1) := Nat.one_le_pow _ q₀ hq₀_prime.pos
      have hdvd_sub : r ∣ q₀ ^ (2 * e₀ + 1) - 1 := by
        have hsub : q₀ ^ (2 * e₀ + 1) - 1 = (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := by omega
        rw [hsub]
        exact dvd_mul_of_dvd_right hr_dvd_σ _
      have h0 : ((q₀ ^ (2 * e₀ + 1) - 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ r).mpr hdvd_sub
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hq₀_ne1 : (q₀ : ZMod r) ≠ 1 := by
      intro h1
      have hdvd_sub : r ∣ q₀ - 1 := by
        have h0 : ((q₀ - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub hq₀_prime.one_le, Nat.cast_one, h1, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ r).mp h0
      have hmod0 : (q₀ - 1) % r = 0 := Nat.mod_eq_zero_of_dvd hdvd_sub
      have hq₀_eq : q₀ = (q₀ - 1) + 1 := (Nat.sub_add_cancel hq₀_prime.one_le).symm
      apply hmod_ne1
      rw [hq₀_eq, Nat.add_mod, hmod0, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hr_prime.one_lt
    set k : ℕ := orderOf (q₀ : ZMod r)
    have hk_ne1 : k ≠ 1 := fun hk1 ↦ hq₀_ne1 (orderOf_eq_one_iff.mp hk1)
    have hk_dvd_2e1 : k ∣ 2 * e₀ + 1 := orderOf_dvd_of_pow_eq_one hpow_r
    have hk_dvd_r1 : k ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq₀_ne0)
    set ℓ : ℕ := k.minFac
    have hℓ_prime : ℓ.Prime := Nat.minFac_prime hk_ne1
    have hℓ_dvd_k : ℓ ∣ k := Nat.minFac_dvd k
    have hℓ_dvd_2e1 : ℓ ∣ 2 * e₀ + 1 := dvd_trans hℓ_dvd_k hk_dvd_2e1
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_lc3 ⟨e₀, rfl⟩ hℓ_dvd_2e1
    have hℓ_ge3 : 3 ≤ ℓ := by have := hℓ_prime.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
    have hℓ_dvd_r1 : ℓ ∣ r - 1 := dvd_trans hℓ_dvd_k hk_dvd_r1
    have h2ℓ_dvd_r1 : (2 * ℓ) ∣ (r - 1) := by
      have h2_dvd : 2 ∣ r - 1 := by have := Nat.odd_iff.mp hr_odd; omega
      exact (Nat.coprime_two_left.mpr hℓ_odd).mul_dvd_of_dvd_of_dvd h2_dvd hℓ_dvd_r1
    have hr_ge7 : 7 ≤ r := by
      have hle : 2 * ℓ ≤ r - 1 := Nat.le_of_dvd (by omega) h2ℓ_dvd_r1
      omega
    exact ⟨hmod_ne1, hr_ge7, ℓ, hℓ_prime, hℓ_odd, hℓ_dvd_2e1, h2ℓ_dvd_r1⟩
  have hg_unram_one : g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 := by
    intro h1
    have hg_eq : g = g_ram := by rw [hg_split, h1, mul_one]
    rw [hg_eq]
    exact ⟨hg_ram_dvd, Nat.le_of_dvd (by omega) hg_ram_dvd⟩
  exact ⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩

private theorem cofactor_prime_rigidity_lc3
    {p g q₀ e₀ : ℕ} (hp_prime : p.Prime) (hq₀_prime : q₀.Prime) (hq₀_ge3 : 3 ≤ q₀)
    (hg_pos : 0 < g) (hg_odd : Odd g) (hg_prime : g.Prime)
    (hpg : p * g = σ 1 (q₀ ^ (2 * e₀))) (hg_dvd_2e1 : g ∣ 2 * e₀ + 1)
    (hmod1 : q₀ % g = 1) :
    2 * e₀ + 1 = g := by
  by_contra hne
  obtain ⟨b, hb_eq⟩ := hg_dvd_2e1
  have hb_odd : Odd b := by
    have hm1 := Nat.odd_iff.mp (⟨e₀, rfl⟩ : Odd (2 * e₀ + 1))
    rw [hb_eq] at hm1
    have hbm : b % 2 = 1 := by
      by_contra h0
      have hb2 : b % 2 = 0 := by omega
      rw [Nat.mul_mod, hb2, mul_zero] at hm1
      omega
    exact Nat.odd_iff.mpr hbm
  have hb_ne1 : b ≠ 1 := fun hb1 ↦ hne (by rw [hb_eq, hb1, mul_one])
  have hb_ge3 : 3 ≤ b := by have := Nat.odd_iff.mp hb_odd; omega
  have hsplit_σ := sigma_prime_pow_mul_split_lc3 hq₀_prime hg_prime.pos (by omega : 1 ≤ b)
  have hsub : g * b - 1 = 2 * e₀ := by omega
  rw [hsub, ← hpg] at hsplit_σ
  set A : ℕ := ∑ i ∈ Finset.range g, q₀ ^ i
  set B : ℕ := ∑ j ∈ Finset.range b, (q₀ ^ g) ^ j
  have hg_ge3 : 3 ≤ g := by have := hg_prime.two_le; have := Nat.odd_iff.mp hg_odd; omega
  have hA_gt_g : g < A := by
    have h3 : ∑ i ∈ Finset.range 3, q₀ ^ i ≤ A := Finset.sum_le_sum_of_subset (Finset.range_mono hg_ge3)
    have hval : ∑ i ∈ Finset.range 3, q₀ ^ i = 1 + q₀ + q₀ ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have hq₀_gt_g : g < q₀ := by
      have hle : g ≤ q₀ := by
        by_contra hlt
        have hmod_lt : q₀ % g = q₀ := Nat.mod_eq_of_lt (by omega)
        omega
      have hne_qg : q₀ ≠ g := fun heq ↦ by rw [heq, Nat.mod_self] at hmod1; omega
      omega
    have hq₀2 : g < q₀ ^ 2 := lt_of_lt_of_le hq₀_gt_g (Nat.le_self_pow (by decide : 2 ≠ 0) q₀)
    omega
  have hB_gt_g : g < B := by
    have h1 : 1 + q₀ ^ g ≤ B := by
      have h2 : ∑ j ∈ Finset.range 2, (q₀ ^ g) ^ j ≤ B :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 2 ≤ b))
      have hval2 : ∑ j ∈ Finset.range 2, (q₀ ^ g) ^ j = 1 + q₀ ^ g := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      omega
    have hg_lt_pow : g < q₀ ^ g := lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < 3))
      (Nat.pow_le_pow_left hq₀_ge3 g)
    omega
  have hg_dvd_AB : g ∣ A * B := ⟨p, by rw [← hsplit_σ, mul_comm]⟩
  rcases hg_prime.dvd_mul.mp hg_dvd_AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_ge2 : 2 ≤ A' := by
      by_contra hlt2
      have hle : A' ≤ 1 := by omega
      have hmul : g * A' ≤ g * 1 := Nat.mul_le_mul_left g hle
      omega
    have hp_fac : p = A' * B := by
      have hmul : p * g = (A' * B) * g := by
        rw [hsplit_σ, hA']
        ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    rcases hp_prime.eq_one_or_self_of_dvd A' ⟨B, hp_fac⟩ with h1 | heq
    · omega
    · have hB_eq1 : B = 1 := by
        have : p * 1 = p * B := by rw [mul_one]; conv_lhs => rw [hp_fac, heq]
        exact (Nat.mul_left_cancel hp_prime.pos this).symm
      omega
  · have hB'_ge2 : 2 ≤ B' := by
      by_contra hlt2
      have hle : B' ≤ 1 := by omega
      have hmul : g * B' ≤ g * 1 := Nat.mul_le_mul_left g hle
      omega
    have hp_fac : p = A * B' := by
      have hmul : p * g = (A * B') * g := by
        rw [hsplit_σ, hB']
        ring
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
    rcases hp_prime.eq_one_or_self_of_dvd B' ⟨A, by rw [hp_fac, mul_comm]⟩ with h1 | heq
    · omega
    · have hA_eq1 : A = 1 := by
        have : p * 1 = A * p := by rw [mul_one]; conv_lhs => rw [hp_fac, heq]
        rw [mul_comm A p] at this
        exact (Nat.mul_left_cancel hp_prime.pos this).symm
      omega

/-- **[Block 2 — Thm 3 (`100% ℕ / ZMod`)]** Exact LTE decomposition `g = g_ram * g_unram` via the
`q₀ % r = 1` split, universal obstruction `e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)`,
criterion `g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g`, and complete rigidity for the Fermat primes
`g = 3` and `g = 5`. -/
theorem alpha_one_cofactor_lte_decomposition_and_small_rigidity
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let m₀ := nonGeneratorPart P q₀
    (∃ g_ram g_unram : ℕ,
      0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
      g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
      (∀ r ∈ g_ram.primeFactors,
        q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r) ∧
      (∀ r ∈ g_unram.primeFactors,
        q₀ % r ≠ 1 ∧ 7 ≤ r ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1)) ∧
      (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1)) ∧
    (e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
    (g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g) ∧
    (g = 3 →
      e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧ 3 * P.p = q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index) ∧
    (g = 5 →
      e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
      5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index) := by
  intro e₀ g m₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide : 2 ≠ 0)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc3 hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hg_pos, hpg, hg_odd, hg_cop_q₀, hd_eq_gσ, _, hg_dvd_σ, _, _, _, _, hq₀4_3,
    hq₀_iff_p1, hq₀_ndvd_sv, _, _, _, _⟩ := hstruct
  have hlte := cofactor_lte_ram_unram_split_lc3 hq₀_prime hg_pos hg_odd hg_cop_q₀ hg_dvd_σ
  obtain ⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩ := hlte
  change g = g_ram * g_unram at hg_split
  change ∀ r ∈ g_ram.primeFactors,
    q₀ % r = 1 ∧ r ∣ 2 * e₀ + 1 ∧ g.factorization r ≤ (2 * e₀ + 1).factorization r at hram_mem_spec
  change ∀ r ∈ g_unram.primeFactors,
    q₀ % r ≠ 1 ∧ 7 ≤ r ∧
    ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ 2 * e₀ + 1 ∧ (2 * ℓ) ∣ (r - 1) at hunram_mem_spec
  change g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1 at hg_unram_one
  have he1_obs : e₀ = 1 → ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) := by
    intro he1
    have hndvd_g1 : ¬ (q₀ ∣ g + 1) := by
      intro hqg1
      have hqp1 : q₀ ∣ P.p + 1 := hq₀_iff_p1.mpr hqg1
      have h2g1 : 2 ∣ g + 1 := by have := Nat.odd_iff.mp hg_odd; omega
      have h2p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
      have h2qg1 : 2 * q₀ ∣ g + 1 := (Nat.coprime_two_left.mpr hq₀_odd).mul_dvd_of_dvd_of_dvd h2g1 hqg1
      have h2qp1 : 2 * q₀ ∣ P.p + 1 := (Nat.coprime_two_left.mpr hq₀_odd).mul_dvd_of_dvd_of_dvd h2p1 hqp1
      have hle_g : 2 * q₀ - 1 ≤ g := by
        have hle := Nat.le_of_dvd (by omega : 0 < g + 1) h2qg1
        omega
      have hle_p : 2 * q₀ - 1 ≤ P.p := by
        have hle := Nat.le_of_dvd (by omega : 0 < P.p + 1) h2qp1
        omega
      have hmul_le : (2 * q₀ - 1) ^ 2 ≤ P.p * g := by
        rw [sq]
        exact Nat.mul_le_mul hle_p hle_g
      have hpg_eq : P.p * g = q₀ ^ 2 + q₀ + 1 := by
        change P.m.factorization q₀ = 1 at he1
        rw [hpg, he1, mul_one, sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
        ring
      rw [hpg_eq] at hmul_le
      have h2q₀_ge1 : 1 ≤ 2 * q₀ := by omega
      zify [h2q₀_ge1] at hmul_le
      nlinarith
    exact ⟨hndvd_g1, hq₀_ndvd_sv hndvd_g1⟩
  have hprime_rig : g.Prime → q₀ % g = 1 → 2 * e₀ + 1 = g := by
    intro hg_prime hmod1
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ g := ⟨g_ram, by rw [hg_split, mul_comm]⟩
      rcases hg_prime.eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | hg_eq
      · exact h1
      · exfalso
        have hg_mem : g ∈ g_unram.primeFactors := by
          rw [hg_eq]
          exact Nat.mem_primeFactors.mpr ⟨hg_prime, dvd_refl g, hg_pos.ne'⟩
        exact (hunram_mem_spec g hg_mem).1 hmod1
    exact cofactor_prime_rigidity_lc3 P.hp_prime hq₀_prime hq₀_ge3 hg_pos hg_odd hg_prime
      hpg (hg_unram_one hg_unram1).1 hmod1
  have huniv := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at huniv
  have hg3_rig : g = 3 →
      e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧ 3 * P.p = q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index := by
    intro hg3
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ 3 := ⟨g_ram, by rw [← hg3, hg_split, mul_comm]⟩
      rcases (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | h3
      · exact h1
      · exfalso
        have h3_mem : 3 ∈ g_unram.primeFactors := by
          rw [h3]
          exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 3, by decide⟩
        have hge7 := (hunram_mem_spec 3 h3_mem).2.1
        omega
    have hg_ram3 : g_ram = 3 := by rw [hg_unram1, mul_one] at hg_split; omega
    have hmod3 : q₀ % 3 = 1 := by
      have h3_mem : 3 ∈ g_ram.primeFactors := by
        rw [hg_ram3]
        exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 3, by decide⟩
      exact (hram_mem_spec 3 h3_mem).1
    have he1 : e₀ = 1 := by
      have h2e1 := hprime_rig (hg3.symm ▸ by norm_num) (hg3.symm ▸ hmod3)
      omega
    have hq₀4 : q₀ % 4 = 1 := by
      have hne3 : q₀ % 4 ≠ 3 := fun h3 ↦ by
        have hg1 := hq₀4_3 h3
        omega
      have hmod2 := Nat.odd_iff.mp hq₀_odd
      omega
    have hq₀12 : q₀ % 12 = 1 := by omega
    have hq₀13 : 13 ≤ q₀ := by omega
    have h3p : 3 * P.p = q₀ ^ 2 + q₀ + 1 := by
      change P.m.factorization q₀ = 1 at he1
      change P.p * g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) at hpg
      rw [← hg3, mul_comm g P.p, hpg, he1, mul_one, sigma_one_prime_pow hq₀_prime,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    have hp12 : P.p % 12 = 1 := by
      set t : ℕ := q₀ / 12
      have hq₀_eq : q₀ = 12 * t + 1 := by omega
      have h3p' : 3 * P.p = 3 * (48 * t ^ 2 + 12 * t + 1) := by
        rw [h3p, hq₀_eq]
        ring
      have hp_eq : P.p = 12 * (4 * t ^ 2 + t) + 1 := by omega
      have hp3 : P.p % 3 = 1 := by omega
      have hp4 := P.hp4
      omega
    obtain ⟨hnd1, hnds, hndv⟩ := he1_obs he1
    obtain ⟨hm₀_ge, _, _, hd_ge⟩ := huniv.2.2.2.1 he1
    exact ⟨he1, hq₀12, hq₀13, hp12, h3p, hnd1, hnds, hndv, hm₀_ge, hd_ge (by omega)⟩
  have hg5_rig : g = 5 →
      e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
      5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧
      ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index := by
    intro hg5
    have hg_unram1 : g_unram = 1 := by
      have hg_u_dvd : g_unram ∣ 5 := ⟨g_ram, by rw [← hg5, hg_split, mul_comm]⟩
      rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd g_unram hg_u_dvd with h1 | h5
      · exact h1
      · exfalso
        have h5_mem : 5 ∈ g_unram.primeFactors := by
          rw [h5]
          exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 5, by decide⟩
        have hge7 := (hunram_mem_spec 5 h5_mem).2.1
        omega
    have hg_ram5 : g_ram = 5 := by rw [hg_unram1, mul_one] at hg_split; omega
    have hmod5 : q₀ % 5 = 1 := by
      have h5_mem : 5 ∈ g_ram.primeFactors := by
        rw [hg_ram5]
        exact Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_refl 5, by decide⟩
      exact (hram_mem_spec 5 h5_mem).1
    have he2 : e₀ = 2 := by
      have h2e1 := hprime_rig (hg5.symm ▸ by norm_num) (hg5.symm ▸ hmod5)
      omega
    have hq₀11 : 11 ≤ q₀ := by
      have hmod2 := Nat.odd_iff.mp hq₀_odd
      omega
    have h5p : 5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
      change P.m.factorization q₀ = 2 at he2
      change P.p * g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) at hpg
      rw [← hg5, mul_comm g P.p, hpg, he2, show 2 * 2 = 4 by decide,
        sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      ring
    have hp20 : P.p % 20 = 1 := by
      set t : ℕ := q₀ / 5
      have hq₀_eq : q₀ = 5 * t + 1 := by omega
      have h5p' : 5 * P.p = 5 * (125 * t ^ 4 + 125 * t ^ 3 + 50 * t ^ 2 + 10 * t + 1) := by
        rw [h5p, hq₀_eq]
        ring
      have hp_eq : P.p = 5 * (25 * t ^ 4 + 25 * t ^ 3 + 10 * t ^ 2 + 2 * t) + 1 := by omega
      have hp5 : P.p % 5 = 1 := by omega
      have hp4 := P.hp4
      omega
    have hndvd_g1 : ¬ (q₀ ∣ g + 1) := by
      intro hd
      have hle : q₀ ≤ g + 1 := Nat.le_of_dvd (by omega) hd
      omega
    obtain ⟨hnds, hndv⟩ := hq₀_ndvd_sv hndvd_g1
    obtain ⟨hm₀_ge, hσ_ge, _, _⟩ := huniv.2.2.2.2.1 he2
    have hd_ge : 494515135 ≤ P.index := by
      calc
        494515135 = 5 * 98903027 := by norm_num
        _ ≤ g * σ 1 (m₀ ^ 2) := Nat.mul_le_mul (by omega) hσ_ge
        _ = P.index := hd_eq_gσ.symm
    exact ⟨he2, hmod5, hq₀11, hp20, h5p, hndvd_g1, hnds, hndv, hm₀_ge, hd_ge⟩
  exact ⟨⟨g_ram, g_unram, hg_ram_pos, hg_unram_pos, hg_ram_odd, hg_unram_odd, hcop_ram_unram,
    hg_split, hg_ram_dvd, hram_mem_spec, hunram_mem_spec, hg_unram_one⟩,
    he1_obs, hprime_rig, hg3_rig, hg5_rig⟩

/-! ### Pass 2a — `_lc3` utilities, *abc* engines (`T4`), `IsLockCOmegaThreeCaptured` & envelopes (`T5`) -/

private theorem cube_linear_le_lc3 {x₀ d : ℕ} (hx : 5 ≤ x₀) :
    (x₀ + 2 * d) ^ 3 ≤ x₀ ^ 3 * 3 ^ d := by
  induction d with
  | zero => simp only [mul_zero, add_zero, pow_zero, mul_one, le_refl]
  | succ k ih =>
    have hstep : (x₀ + 2 * (k + 1)) ^ 3 ≤ 3 * (x₀ + 2 * k) ^ 3 := by
      set X : ℕ := x₀ + 2 * k
      have hX : 5 ≤ X := by omega
      have h6 : 6 * X ^ 2 + 12 * X + 8 ≤ 2 * X ^ 3 := by
        have h1 : 10 * X ^ 2 ≤ 2 * X ^ 3 := by
          calc
            10 * X ^ 2 = (2 * 5) * X ^ 2 := by ring
            _ ≤ (2 * X) * X ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hX)
            _ = 2 * X ^ 3 := by ring
        have h2 : 20 * X ≤ 4 * X ^ 2 := by
          calc
            20 * X = (4 * 5) * X := by ring
            _ ≤ (4 * X) * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hX)
            _ = 4 * X ^ 2 := by ring
        have h3 : 40 ≤ 8 * X := by omega
        omega
      calc
        (x₀ + 2 * (k + 1)) ^ 3 = (X + 2) ^ 3 := by ring
        _ = X ^ 3 + (6 * X ^ 2 + 12 * X + 8) := by ring
        _ ≤ X ^ 3 + 2 * X ^ 3 := Nat.add_le_add_left h6 _
        _ = 3 * (x₀ + 2 * k) ^ 3 := by ring
    calc
      (x₀ + 2 * (k + 1)) ^ 3 ≤ 3 * (x₀ + 2 * k) ^ 3 := hstep
      _ ≤ 3 * (x₀ ^ 3 * 3 ^ k) := Nat.mul_le_mul_left 3 ih
      _ = x₀ ^ 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring

private theorem rpow_div_nat_pow_lc3 {x : ℝ} (hx : 0 ≤ x) (a : ℕ) {N : ℕ} (hN : 0 < N) :
    (x ^ ((a : ℝ) / (N : ℝ))) ^ N = x ^ a := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Real.rpow_natCast (x ^ ((a : ℝ) / (N : ℝ))) N, ← Real.rpow_mul hx,
    div_mul_cancel₀ (a : ℝ) hN_ne, Real.rpow_natCast]

private theorem le_pow_self_of_prime_pow_lt_lc3 {M B : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
    (h : ∀ q ∈ M.primeFactors, q ^ (2 * M.factorization q) < B) :
    M ≤ B ^ B := by
  have hsub : M.primeFactors ⊆ Finset.range B := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hfq : 1 ≤ M.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hM.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq_le : q ≤ q ^ (2 * M.factorization q) := by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * M.factorization q) := Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact Finset.mem_range.mpr (lt_of_le_of_lt hq_le (h q hq))
  have hcard : M.primeFactors.card ≤ B := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    rw [← Nat.support_factorization M]
    exact Nat.prod_factorization_pow_eq_self hM.ne'
  have hprod_le : ∏ q ∈ M.primeFactors, q ^ M.factorization q ≤ ∏ _q ∈ M.primeFactors, B := by
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpow_le : q ^ M.factorization q ≤ q ^ (2 * M.factorization q) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact le_of_lt (lt_of_le_of_lt hpow_le (h q hq))
  calc
    M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := hprod_eq.symm
    _ ≤ ∏ _q ∈ M.primeFactors, B := hprod_le
    _ = B ^ M.primeFactors.card := Finset.prod_const B
    _ ≤ B ^ B := Nat.pow_le_pow_right hB hcard

private theorem n_lt_of_alpha_one_radical_bound_lc3 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K)
    {n R B₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hp_lt : P.p < P.m) (hrad : radical P.index ≤ R)
    (hB₀_pos : 1 ≤ B₀)
    (hB₀ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₀ : ℝ)) :
    n < (B₀ ^ B₀) ^ 12 := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hmax_eq : ((max R 1 : ℕ) : ℝ) = (max R 1 : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
  obtain ⟨q₀, hq₀, hp_dvd, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_le : nonGeneratorPart P q₀ ≤ B₀ ^ B₀ := by
    refine le_pow_self_of_prime_pow_lt_lc3 hm₀_pos hB₀_pos fun q hq ↦ ?_
    have hq_er : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hq
    rcases Finset.mem_erase.mp hq_er with ⟨hq_ne, hq_m⟩
    rw [hm₀_fact q hq]
    have hndvd : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) :=
      fun hd ↦ hq_ne (huniq q hq_m hd)
    have hcomp :=
      ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.2 hndvd).2.1
    have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
      rw [← hmax_eq]
      exact_mod_cast le_trans hrad (le_max_left R 1)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
    have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₀ : ℝ) := by
      rw [Nat.cast_pow]
      exact lt_trans
        (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6))) hB₀
    exact Nat.cast_lt.mp hlt
  have hn_lt : n < (nonGeneratorPart P q₀) ^ 12 :=
    ((alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
      hp_dvd).2.2.2.2.2.2.2.2.2 hp_lt).1
  exact lt_of_lt_of_le hn_lt (Nat.pow_le_pow_left hm₀_le 12)

private theorem s_div_gcd_le_prod_erase_lc3 {n : ℕ} (P : OddPerfectParams n)
    {M : ℕ} :
    let s₂ := Nat.gcd P.s M
    let s₁ := P.s / s₂
    P.s = s₁ * s₂ ∧
    (∀ r ∈ s₂.primeFactors, r ∣ M) ∧
    s₁.primeFactors ⊆ P.index.primeFactors \ M.primeFactors ∧
    s₁ = ∏ r ∈ s₁.primeFactors, r := by
  intro s₂ s₁
  have hs₂_dvd_s : s₂ ∣ P.s := Nat.gcd_dvd_left P.s M
  have hs₂_dvd_M : s₂ ∣ M := Nat.gcd_dvd_right P.s M
  have hs_eq : P.s = s₁ * s₂ := (Nat.div_mul_cancel hs₂_dvd_s).symm
  have hs₁_dvd_s : s₁ ∣ P.s := ⟨s₂, by rw [hs_eq]⟩
  have hs₁_pos : 0 < s₁ := by
    by_contra h0
    have hs₁_0 : s₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs₁_0, zero_mul] at hs_eq
    exact P.hs_pos.ne' hs_eq
  have hs₁_sqf : Squarefree s₁ := P.hs_squarefree.squarefree_of_dvd hs₁_dvd_s
  have hr_dvd_M : ∀ r ∈ s₂.primeFactors, r ∣ M :=
    fun r hr ↦ dvd_trans (Nat.dvd_of_mem_primeFactors hr) hs₂_dvd_M
  have hs₁_sub : s₁.primeFactors ⊆ P.index.primeFactors \ M.primeFactors := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_s1 : r ∣ s₁ := Nat.dvd_of_mem_primeFactors hr
    have hr_s : r ∣ P.s := dvd_trans hr_s1 hs₁_dvd_s
    have hr_d : r ∣ P.index := by
      dsimp only [OddPerfectParams.index]
      exact dvd_mul_of_dvd_left hr_s _
    have hr_not_M : r ∉ M.primeFactors := by
      intro hr_M
      have hr_dvd_M' : r ∣ M := Nat.dvd_of_mem_primeFactors hr_M
      have hr_dvd_s2 : r ∣ s₂ := Nat.dvd_gcd hr_s hr_dvd_M'
      have hr2_dvd_s : r * r ∣ P.s := by
        rw [hs_eq]
        exact mul_dvd_mul hr_s1 hr_dvd_s2
      exact hr_p.not_isUnit (P.hs_squarefree r hr2_dvd_s)
    exact Finset.mem_sdiff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr_p, hr_d, (index_pos_lc3 P).ne'⟩, hr_not_M⟩
  have hs₁_eq : s₁ = ∏ r ∈ s₁.primeFactors, r := by
    have hprod := (Nat.prod_factorization_pow_eq_self hs₁_pos.ne').symm
    change s₁ = ∏ r ∈ s₁.factorization.support, r ^ s₁.factorization r at hprod
    rw [Nat.support_factorization] at hprod
    conv_lhs => rw [hprod]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
    have h1 : 1 ≤ s₁.factorization r :=
      (hr_p.dvd_iff_one_le_factorization hs₁_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    have hle1 : s₁.factorization r ≤ 1 := by
      by_contra h2
      have hr2 : r * r ∣ s₁ := by
        have hpow : r ^ s₁.factorization r ∣ s₁ := Nat.ordProj_dvd s₁ r
        rw [← sq]
        exact dvd_trans (pow_dvd_pow r (by omega : 2 ≤ s₁.factorization r)) hpow
      exact hr_p.not_isUnit (hs₁_sqf r hr2)
    have heq1 : s₁.factorization r = 1 := by omega
    rw [heq1, pow_one]
  exact ⟨hs_eq, hr_dvd_M, hs₁_sub, hs₁_eq⟩

/-- **[Block 2 — Thm 4]** *abc* refinement `R₀'` absorbing any factor `s₂` of `P.s` supported on
`q₀ * g * (q₀ - 1) * P.v`, parametric master bound `(c, j, E₀ = (3c + j + 6) / 2)` absorbing
`(2 * e₀ + 1) ^ 3`, and Nagell–Ljunggren *abc* bound at `ε = 1 / 24` with no spurious constant. -/
theorem alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    -- (1) abc refinement R₀' absorbing any s₂ whose prime factors divide q₀*g*(q₀-1)*P.v
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ∀ s₁ s₂ : ℕ, P.s = s₁ * s₂ →
      (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
      ∀ ε : ℝ, 0 < ε →
        (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * P.m.factorization q₀ + 2) <
          K ε ^ 2 * ((eulerGeneratorCofactor P q₀ ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) *
            (q₀ : ℝ) ^ (((2 * P.m.factorization q₀ + 6 : ℕ) : ℝ) * (1 + ε))) ∧
    -- (2) Parametric master bound (c, j, E₀ = (3c + j + 6) / 2) absorbing (2e₀ + 1)^3
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      ∀ s₁ s₂ c j : ℕ, P.s = s₁ * s₂ →
      (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
      s₁ ≤ q₀ ^ j →
      eulerGeneratorCofactor P q₀ ≤ (2 * P.m.factorization q₀ + 1) * q₀ ^ c →
      let m := 3 * c + j
      let N := 2 * m + 12
      let E₀ := (m + 6) / 2
      E₀ ≤ P.m.factorization q₀ →
        (q₀ : ℝ) < K (1 / (N : ℝ)) ^ (2 * N) * ((2 * E₀ + 1 : ℕ) : ℝ) ^ (3 * (N + 1)) ∧
        (eulerGeneratorCofactor P q₀ = 1 → c = 0 →
          (q₀ : ℝ) < K (1 / ((2 * j + 12 : ℕ) : ℝ)) ^ (4 * j + 24))) ∧
    -- (3) Nagell–Ljunggren abc bound at ε = 1 / 24 (zero spurious constant, exact at e = 1)
    (∀ q q₁ e b : ℕ, q.Prime → Odd q → q₁.Prime → 1 ≤ e → 3 ≤ b →
      σ 1 (q ^ (2 * e)) = q₁ ^ b →
      (q : ℝ) ^ (94 * e - 78) < K (1 / 24) ^ 72 ∧
      (q : ℝ) ^ (2 * e) < K (1 / 24) ^ 9 ∧
      ((q * q₁ : ℕ) : ℝ) < K (1 / 24) ^ 9) := by
  have hpart1 :
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ∀ s₁ s₂ : ℕ, P.s = s₁ * s₂ →
        (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
        ∀ ε : ℝ, 0 < ε →
          (s₂ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (4 * P.m.factorization q₀ + 2) <
            K ε ^ 2 * ((eulerGeneratorCofactor P q₀ ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) *
              (q₀ : ℝ) ^ (((2 * P.m.factorization q₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by
    intro n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ hs_eq hs₂_sub ε hε
    set e₀ : ℕ := P.m.factorization q₀
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide : 2 ≠ 0)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc3 hodd hq₀_dvd_n
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
    have hs₁_pos : 0 < s₁ := by
      by_contra h0
      have : s₁ = 0 := by omega
      rw [this, zero_mul] at hs_eq
      exact P.hs_pos.ne' hs_eq
    have hs₂_pos : 0 < s₂ := by
      by_contra h0
      have : s₂ = 0 := by omega
      rw [this, mul_zero] at hs_eq
      exact P.hs_pos.ne' hs_eq
    have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hg_pos : 0 < g := hstruct.1
    have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := hstruct.2.2.2.2.2.2.2.1
    have ha_ge1 : 1 ≤ g * (q₀ - 1) - 1 := hstruct.2.2.2.2.2.2.2.2.1
    have habc_eq : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
      hstruct.2.2.2.2.2.2.2.2.2.1
    set a : ℕ := g * (q₀ - 1) - 1
    set b : ℕ := q₀ ^ (2 * e₀ + 1)
    set c : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
    have hb_pos : 0 < b := pow_pos hq₀_prime.pos (2 * e₀ + 1)
    have hc_pos : 0 < c := by rw [← habc_eq]; omega
    set G : ℕ := Nat.gcd a b
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left b ha_ge1
    have hG_dvd_a : G ∣ a := Nat.gcd_dvd_left a b
    have hG_dvd_b : G ∣ b := Nat.gcd_dvd_right a b
    have hG_dvd_c : G ∣ c := by rw [← habc_eq]; exact dvd_add hG_dvd_a hG_dvd_b
    set a' : ℕ := a / G
    set b' : ℕ := b / G
    set c' : ℕ := c / G
    have ha_eq : a = G * a' := (Nat.mul_div_cancel' hG_dvd_a).symm
    have hb_eq : b = G * b' := (Nat.mul_div_cancel' hG_dvd_b).symm
    have hc_eq : c = G * c' := (Nat.mul_div_cancel' hG_dvd_c).symm
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha_ge1 hG_dvd_a) hG_pos
    have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hG_dvd_b) hG_pos
    have habc'_eq : a' + b' = c' := by
      have hmul : G * (a' + b') = G * c' := by
        rw [mul_add, ← ha_eq, ← hb_eq, ← hc_eq, habc_eq]
      exact Nat.mul_left_cancel hG_pos hmul
    have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hG_pos
    obtain ⟨hK_pos, hABC_bound⟩ := hABC ε hε
    have habc_ineq := hABC_bound a' b' c' ha'_pos hb'_pos habc'_eq hcop'
    set R₀' : ℕ := a' * q₀ * g * (q₀ - 1) * s₁ * P.v
    have hR₀'_pos : 0 < R₀' :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha'_pos hq₀_prime.pos)
        hg_pos) (by omega)) hs₁_pos) P.hv_pos
    have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
      obtain ⟨t, ht⟩ := hq₀_odd
      exact ⟨t, by omega⟩
    have hrad_le : radical (a' * b' * c') ≤ R₀' := by
      refine radical_le_of_primeFactors_dvd hR₀'_pos fun r hr ↦ ?_
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ a' * b' * c' := Nat.dvd_of_mem_primeFactors hr
      rcases hr_prime.dvd_mul.mp hr_dvd with hab' | hc'
      · rcases hr_prime.dvd_mul.mp hab' with ha' | hb'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha' q₀) g) (q₀ - 1)) s₁) P.v
        · have hrb : r ∣ q₀ ^ (2 * e₀ + 1) := dvd_trans hb' (Nat.div_dvd_of_dvd hG_dvd_b)
          have hrq₀ : r ∣ q₀ := hr_prime.dvd_of_dvd_pow hrb
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq₀ a') g) (q₀ - 1)) s₁) P.v
      · have hrc : r ∣ 2 * g * (q₀ - 1) * (s₁ * s₂) * P.v ^ 2 := by
          have := dvd_trans hc' (Nat.div_dvd_of_dvd hG_dvd_c)
          simpa only [c, hs_eq] using this
        have hdvd_core : ∀ (x : ℕ), x ∣ q₀ * g * (q₀ - 1) * P.v → x ∣ R₀' := by
          intro x hx
          have hsub_dvd : q₀ * g * (q₀ - 1) * P.v ∣ R₀' :=
            ⟨a' * s₁, by dsimp only [R₀']; ring⟩
          exact dvd_trans hx hsub_dvd
        rcases hr_prime.dvd_mul.mp hrc with hrest | hv2
        · rcases hr_prime.dvd_mul.mp hrest with h2gq | hs12
          · rcases hr_prime.dvd_mul.mp h2gq with h2g | hqm1
            · rcases hr_prime.dvd_mul.mp h2g with h2 | hg_dvd
              · exact hdvd_core r (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                  (dvd_trans h2 h2_dvd_qm1) (q₀ * g)) P.v)
              · exact hdvd_core r (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right hg_dvd q₀) (q₀ - 1)) P.v)
            · exact hdvd_core r (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 (q₀ * g)) P.v)
          · rcases hr_prime.dvd_mul.mp hs12 with hs1_dvd | hs2_dvd
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs1_dvd _) P.v
            · have hr_mem_s2 : r ∈ s₂.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr_prime, hs2_dvd, hs₂_pos.ne'⟩
              exact hdvd_core r (hs₂_sub r hr_mem_s2)
        · have hrv : r ∣ P.v := hr_prime.dvd_of_dvd_pow hv2
          exact dvd_mul_of_dvd_right hrv _
    have ha_lt_gq : a < g * q₀ := by
      calc
        a = g * (q₀ - 1) - 1 := rfl
        _ < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos (by omega)) one_pos
        _ < g * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
    have ha_lt_b : a < b := by
      calc
        a < g * q₀ := ha_lt_gq
        _ ≤ (3 * g) * q₀ := Nat.mul_le_mul_right q₀ (by omega)
        _ < q₀ ^ (2 * e₀) * q₀ := Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_prime.pos
        _ = q₀ ^ (2 * e₀ + 1) := (pow_succ q₀ (2 * e₀)).symm
    have hc_lt_2b : c < 2 * b := by
      rw [← habc_eq]
      omega
    have hb_lt_c : b < c := by rw [← habc_eq]; omega
    have hb'_lt_c' : b' < c' := by
      by_contra hle
      have h1 : G * c' ≤ G * b' := Nat.mul_le_mul_left G (by omega)
      rw [← hc_eq, ← hb_eq] at h1
      omega
    have hprod_lt : s₂ * (G * R₀') ^ 2 < (g ^ 3 * s₁) * q₀ ^ (2 * e₀ + 6) := by
      have hGR₀' : G * R₀' = a * q₀ * g * (q₀ - 1) * s₁ * P.v := by
        calc
          G * R₀' = (G * a') * q₀ * g * (q₀ - 1) * s₁ * P.v := by dsimp only [R₀']; ring
          _ = a * q₀ * g * (q₀ - 1) * s₁ * P.v := by rw [← ha_eq]
      have h2_eq : 2 * s₂ * (G * R₀') ^ 2 = (a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * s₁) * c := by
        rw [hGR₀']
        dsimp only [c]
        rw [hs_eq]
        ring
      have hleft_lt : a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * s₁ < g ^ 3 * s₁ * q₀ ^ 5 := by
        have ha2_lt : a ^ 2 < (g * q₀) ^ 2 := Nat.pow_lt_pow_left ha_lt_gq (by decide : 2 ≠ 0)
        have hqm1_lt : q₀ - 1 < q₀ := by omega
        have h1 : a ^ 2 * q₀ ^ 2 * g < (g * q₀) ^ 2 * q₀ ^ 2 * g :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha2_lt (pow_pos hq₀_prime.pos 2))
            hg_pos
        have h2 : a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) < (g * q₀) ^ 2 * q₀ ^ 2 * g * q₀ :=
          Nat.mul_lt_mul'' h1 hqm1_lt
        have h3 : a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * s₁ <
            ((g * q₀) ^ 2 * q₀ ^ 2 * g * q₀) * s₁ :=
          Nat.mul_lt_mul_of_pos_right h2 hs₁_pos
        have hrhs : ((g * q₀) ^ 2 * q₀ ^ 2 * g * q₀) * s₁ = g ^ 3 * s₁ * q₀ ^ 5 := by ring
        rwa [hrhs] at h3
      have h2_lt : 2 * (s₂ * (G * R₀') ^ 2) < 2 * ((g ^ 3 * s₁) * q₀ ^ (2 * e₀ + 6)) := by
        calc
          2 * (s₂ * (G * R₀') ^ 2) = 2 * s₂ * (G * R₀') ^ 2 := by ring
          _ = (a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * s₁) * c := h2_eq
          _ < (g ^ 3 * s₁ * q₀ ^ 5) * (2 * b) := Nat.mul_lt_mul'' hleft_lt hc_lt_2b
          _ = 2 * ((g ^ 3 * s₁) * q₀ ^ (2 * e₀ + 6)) := by
              dsimp only [b]
              rw [show q₀ ^ (2 * e₀ + 6) = q₀ ^ 5 * q₀ ^ (2 * e₀ + 1) by rw [← pow_add]; congr 1; omega]
              ring
      omega
    have hb'_lt_R : (b' : ℝ) < K ε * (R₀' : ℝ) ^ (1 + ε) := by
      have hrad_r : (radical (a' * b' * c') : ℝ) ≤ (R₀' : ℝ) := by exact_mod_cast hrad_le
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith : (0 : ℝ) ≤ 1 + ε)
      have hb'c' : (b' : ℝ) < (c' : ℝ) := by exact_mod_cast hb'_lt_c'
      exact lt_of_lt_of_le (lt_trans hb'c' habc_ineq) (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
    have hb_lt_GR : (b : ℝ) < K ε * ((G * R₀' : ℕ) : ℝ) ^ (1 + ε) := by
      have hG_r_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
      have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := Nat.one_le_cast.mpr hG_pos
      have hG_rpow : (G : ℝ) ≤ (G : ℝ) ^ (1 + ε) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hG_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
      have hmul := mul_lt_mul_of_pos_left hb'_lt_R hG_r_pos
      have hL : (G : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast hb_eq.symm
      rw [hL] at hmul
      calc
        (b : ℝ) < (G : ℝ) * (K ε * (R₀' : ℝ) ^ (1 + ε)) := hmul
        _ = K ε * ((G : ℝ) * (R₀' : ℝ) ^ (1 + ε)) := by ring
        _ ≤ K ε * ((G : ℝ) ^ (1 + ε) * (R₀' : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hG_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              hK_pos.le
        _ = K ε * ((G : ℝ) * (R₀' : ℝ)) ^ (1 + ε) := by
            rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        _ = K ε * ((G * R₀' : ℕ) : ℝ) ^ (1 + ε) := by
            rw [← Nat.cast_mul G R₀']
    have hb2_lt : (q₀ : ℝ) ^ (4 * e₀ + 2) < K ε ^ 2 * (((G * R₀' : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
      have hsq := pow_lt_pow_left₀ hb_lt_GR hb_nn (by decide : 2 ≠ 0)
      have hb2_eq : (b : ℝ) ^ 2 = (q₀ : ℝ) ^ (4 * e₀ + 2) := by
        dsimp only [b]
        rw [Nat.cast_pow, ← pow_mul]
        congr 1
        ring
      have hGR2_eq : (((G * R₀' : ℕ) : ℝ) ^ (1 + ε)) ^ 2 = (((G * R₀' : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        have hnn : 0 ≤ ((G * R₀' : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [← Real.rpow_natCast (((G * R₀' : ℕ) : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul hnn,
          mul_comm (1 + ε) (2 : ℕ), Real.rpow_mul hnn, Real.rpow_natCast, Nat.cast_pow]
      rw [hb2_eq, mul_pow, hGR2_eq] at hsq
      exact hsq
    have hs₂_rpow_pos : 0 < (s₂ : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs₂_pos) _
    have hmul_s2 := mul_lt_mul_of_pos_left hb2_lt hs₂_rpow_pos
    have hprod_r : ((s₂ * (G * R₀') ^ 2 : ℕ) : ℝ) <
        ((g ^ 3 * s₁ : ℕ) : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 6) := by
      exact_mod_cast hprod_lt
    have hrpow_prod := Real.rpow_lt_rpow (Nat.cast_nonneg _) hprod_r (by linarith : (0 : ℝ) < 1 + ε)
    have hL_s2 : (s₂ : ℝ) ^ (1 + ε) * (K ε ^ 2 * (((G * R₀' : ℕ) ^ 2 : ℕ) : ℝ) ^ (1 + ε)) =
        K ε ^ 2 * ((s₂ * (G * R₀') ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    have hR_prod : (((g ^ 3 * s₁ : ℕ) : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 6)) ^ (1 + ε) =
        ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 6), ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [hL_s2] at hmul_s2
    rw [hR_prod] at hrpow_prod
    have hfin := lt_trans hmul_s2 (mul_lt_mul_of_pos_left hrpow_prod (pow_pos hK_pos 2))
    simpa only [mul_assoc] using hfin
  have hpart2 :
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ∀ s₁ s₂ c j : ℕ, P.s = s₁ * s₂ →
        (∀ r ∈ s₂.primeFactors, r ∣ q₀ * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v) →
        s₁ ≤ q₀ ^ j →
        eulerGeneratorCofactor P q₀ ≤ (2 * P.m.factorization q₀ + 1) * q₀ ^ c →
        let m := 3 * c + j
        let N := 2 * m + 12
        let E₀ := (m + 6) / 2
        E₀ ≤ P.m.factorization q₀ →
          (q₀ : ℝ) < K (1 / (N : ℝ)) ^ (2 * N) * ((2 * E₀ + 1 : ℕ) : ℝ) ^ (3 * (N + 1)) ∧
          (eulerGeneratorCofactor P q₀ = 1 → c = 0 →
            (q₀ : ℝ) < K (1 / ((2 * j + 12 : ℕ) : ℝ)) ^ (4 * j + 24)) := by
    intro n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ c j hs_eq hs₂_sub hs₁_le hg_le m N E₀ hE₀
    set e₀ : ℕ := P.m.factorization q₀
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide : 2 ≠ 0)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_lc3 hodd hq₀_dvd_n
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
    have hs₂_pos : 0 < s₂ := by
      by_contra h0
      have : s₂ = 0 := by omega
      rw [this, mul_zero] at hs_eq
      exact P.hs_pos.ne' hs_eq
    have hN_ge12 : 12 ≤ N := by dsimp only [N]; omega
    have hN_pos : 0 < N := by omega
    have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have h1 := hpart1 n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ hs_eq hs₂_sub (1 / (N : ℝ)) hε_pos
    have hs₂_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) ^ (1 + 1 / (N : ℝ)) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hs₂_pos) (by positivity)
    have hq₀_ineq : (q₀ : ℝ) ^ (4 * e₀ + 2) <
        K (1 / (N : ℝ)) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
          (q₀ : ℝ) ^ ((((2 * e₀ + 6) * (N + 1) : ℕ) : ℝ) / (N : ℝ)) := by
      have hdiv : 1 + 1 / (N : ℝ) = ((N + 1 : ℕ) : ℝ) / (N : ℝ) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        push_cast
        field_simp [hN_ne]
      have hmul_div : ((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / (N : ℝ)) =
          (((2 * e₀ + 6) * (N + 1) : ℕ) : ℝ) / (N : ℝ) := by
        rw [hdiv, Nat.cast_mul]
        ring
      have hle_lhs : (q₀ : ℝ) ^ (4 * e₀ + 2) ≤
          (s₂ : ℝ) ^ (1 + 1 / (N : ℝ)) * (q₀ : ℝ) ^ (4 * e₀ + 2) :=
        le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) hs₂_ge1
      have hlt := lt_of_le_of_lt hle_lhs h1
      change (q₀ : ℝ) ^ (4 * e₀ + 2) <
        K (1 / (N : ℝ)) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + 1 / (N : ℝ)) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / (N : ℝ))) at hlt
      rwa [hmul_div, hdiv] at hlt
    have hpowN := pow_lt_pow_left₀ hq₀_ineq (pow_nonneg (Nat.cast_nonneg _) _) hN_pos.ne'
    have hL_powN : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ N = (q₀ : ℝ) ^ (N * (4 * e₀ + 2)) := by
      rw [← pow_mul, mul_comm]
    have hR_powN : (K (1 / (N : ℝ)) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
          (q₀ : ℝ) ^ ((((2 * e₀ + 6) * (N + 1) : ℕ) : ℝ) / (N : ℝ))) ^ N =
        K (1 / (N : ℝ)) ^ (2 * N) * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (N + 1) *
          (q₀ : ℝ) ^ ((2 * e₀ + 6) * (N + 1)) := by
      rw [mul_pow, mul_pow, ← pow_mul,
        rpow_div_nat_pow_lc3 (Nat.cast_nonneg _) (N + 1) hN_pos,
        rpow_div_nat_pow_lc3 (Nat.cast_nonneg _) ((2 * e₀ + 6) * (N + 1)) hN_pos]
    rw [hL_powN, hR_powN] at hpowN
    set d : ℕ := e₀ - E₀
    have he₀_eq : e₀ = E₀ + d := (Nat.add_sub_cancel' hE₀).symm
    have h2E₀_bounds : m + 5 ≤ 2 * E₀ ∧ 2 * E₀ ≤ m + 6 := by
      dsimp only [E₀]
      omega
    set r : ℕ := 2 * E₀ - (m + 5)
    have hr_le1 : r ≤ 1 := by omega
    have h2E₀_eq : 2 * E₀ = m + 5 + r := by omega
    have hexp_ident : N * (4 * e₀ + 2) =
        (2 * e₀ + 6 + m + d) * (N + 1) + (1 + (N - 1) * r + (N - 3) * d) := by
      have hN_eq : N = 2 * m + 12 := rfl
      have hN1 : N - 1 = 2 * m + 11 := by omega
      have hN3 : N - 3 = 2 * m + 9 := by omega
      have h2e₀_eq : 2 * e₀ = m + 5 + r + 2 * d := by omega
      have h4e₀_eq : 4 * e₀ + 2 = 2 * (2 * e₀) + 2 := by ring
      rw [h4e₀_eq, h2e₀_eq, hN1, hN3, hN_eq]
      ring
    have hrem_ge1 : 1 ≤ 1 + (N - 1) * r + (N - 3) * d := by omega
    have hL_split : (q₀ : ℝ) * (q₀ : ℝ) ^ ((2 * e₀ + 6 + m + d) * (N + 1)) ≤
        (q₀ : ℝ) ^ (N * (4 * e₀ + 2)) := by
      have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_prime.one_le
      have hq₀_rem : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (1 + (N - 1) * r + (N - 3) * d) := by
        simpa only [pow_one] using pow_le_pow_right₀ hq₀_ge1 hrem_ge1
      rw [hexp_ident, pow_add, mul_comm ((q₀ : ℝ) ^ ((2 * e₀ + 6 + m + d) * (N + 1)))]
      exact mul_le_mul_of_nonneg_right hq₀_rem (pow_nonneg (Nat.cast_nonneg _) _)
    have hbase_step : ∀ (C : ℕ), g ^ 3 * s₁ ≤ C * q₀ ^ (m + d) →
        (q₀ : ℝ) < K (1 / (N : ℝ)) ^ (2 * N) * (C : ℝ) ^ (N + 1) := by
      intro C hC
      have hC_pow : ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (N + 1) ≤
          (C : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ ((m + d) * (N + 1)) := by
        have h1' : ((g ^ 3 * s₁ : ℕ) : ℝ) ≤ (C : ℝ) * (q₀ : ℝ) ^ (m + d) := by exact_mod_cast hC
        have h2' := pow_le_pow_left₀ (Nat.cast_nonneg _) h1' (N + 1)
        rwa [mul_pow, ← pow_mul] at h2'
      have hK_nn : 0 ≤ K (1 / (N : ℝ)) ^ (2 * N) := pow_nonneg (hABC _ hε_pos).1.le _
      have hq_nn : 0 ≤ (q₀ : ℝ) ^ ((2 * e₀ + 6) * (N + 1)) := pow_nonneg (Nat.cast_nonneg _) _
      have hbound := lt_of_le_of_lt hL_split (lt_of_lt_of_le hpowN
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC_pow hK_nn) hq_nn))
      have hR_eq : K (1 / (N : ℝ)) ^ (2 * N) *
            ((C : ℝ) ^ (N + 1) * (q₀ : ℝ) ^ ((m + d) * (N + 1))) *
            (q₀ : ℝ) ^ ((2 * e₀ + 6) * (N + 1)) =
          (K (1 / (N : ℝ)) ^ (2 * N) * (C : ℝ) ^ (N + 1)) *
            (q₀ : ℝ) ^ ((2 * e₀ + 6 + m + d) * (N + 1)) := by
        rw [show (2 * e₀ + 6 + m + d) * (N + 1) = (m + d) * (N + 1) + (2 * e₀ + 6) * (N + 1) by
          ring, pow_add]
        ring
      rw [hR_eq] at hbound
      exact lt_of_mul_lt_mul_right hbound (pow_nonneg (Nat.cast_nonneg _) _)
    refine ⟨?_, ?_⟩
    · have hg3s₁_le : g ^ 3 * s₁ ≤ (2 * E₀ + 1) ^ 3 * q₀ ^ (m + d) := by
        have h2E₀_ge5 : 5 ≤ 2 * E₀ + 1 := by omega
        have hcube := cube_linear_le_lc3 (d := d) h2E₀_ge5
        have h2e₀_eq : 2 * e₀ + 1 = 2 * E₀ + 1 + 2 * d := by omega
        have h3_le_q : 3 ^ d ≤ q₀ ^ d := Nat.pow_le_pow_left hq₀_ge3 d
        have h2e₀_cube : (2 * e₀ + 1) ^ 3 ≤ (2 * E₀ + 1) ^ 3 * q₀ ^ d := by
          rw [h2e₀_eq]
          exact le_trans hcube (Nat.mul_le_mul_left _ h3_le_q)
        have hg3_le : g ^ 3 ≤ (2 * e₀ + 1) ^ 3 * q₀ ^ (3 * c) := by
          have h := Nat.pow_le_pow_left hg_le 3
          rwa [mul_pow, ← pow_mul, mul_comm c 3] at h
        calc
          g ^ 3 * s₁ ≤ ((2 * e₀ + 1) ^ 3 * q₀ ^ (3 * c)) * q₀ ^ j := Nat.mul_le_mul hg3_le hs₁_le
          _ = (2 * e₀ + 1) ^ 3 * q₀ ^ m := by
              dsimp only [m]; rw [mul_assoc, ← pow_add]
          _ ≤ ((2 * E₀ + 1) ^ 3 * q₀ ^ d) * q₀ ^ m :=
              Nat.mul_le_mul_right _ h2e₀_cube
          _ = (2 * E₀ + 1) ^ 3 * q₀ ^ (m + d) := by rw [mul_assoc, ← pow_add, add_comm d m]
      have hres := hbase_step ((2 * E₀ + 1) ^ 3) hg3s₁_le
      rwa [Nat.cast_pow, ← pow_mul] at hres
    · intro hg1 hc0
      have hm_eq : m = j := by dsimp only [m]; rw [hc0, mul_zero, zero_add]
      have hN_eq' : N = 2 * j + 12 := by dsimp only [N]; rw [hm_eq]
      have hg3s₁_le : g ^ 3 * s₁ ≤ 1 * q₀ ^ (m + d) := by
        rw [hg1, one_pow, one_mul, one_mul, hm_eq]
        exact le_trans hs₁_le (Nat.pow_le_pow_right hq₀_prime.pos (Nat.le_add_right j d))
      have hres := hbase_step 1 hg3s₁_le
      rw [Nat.cast_one, one_pow, mul_one, hN_eq', show 2 * (2 * j + 12) = 4 * j + 24 by ring] at hres
      exact hres
  have hpart3 :
      ∀ q q₁ e b : ℕ, q.Prime → Odd q → q₁.Prime → 1 ≤ e → 3 ≤ b →
        σ 1 (q ^ (2 * e)) = q₁ ^ b →
        (q : ℝ) ^ (94 * e - 78) < K (1 / 24) ^ 72 ∧
        (q : ℝ) ^ (2 * e) < K (1 / 24) ^ 9 ∧
        ((q * q₁ : ℕ) : ℝ) < K (1 / 24) ^ 9 := by
    intro q q₁ e b hq hq_odd hq₁ he hb hσ
    have hq_ge3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hq_odd; omega
    obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
    rw [hσ] at hgeom
    set b_abc : ℕ := (q - 1) * q₁ ^ b
    set c_abc : ℕ := q ^ (2 * e + 1)
    have hb_pos : 0 < b_abc := Nat.mul_pos (by omega) (pow_pos hq₁.pos b)
    have hc_pos : 0 < c_abc := pow_pos hq.pos (2 * e + 1)
    have hcop : Nat.Coprime 1 b_abc := Nat.coprime_one_left b_abc
    have habc := hABC_bound 1 b_abc c_abc one_pos hb_pos hgeom hcop
    have hrad_le : radical (1 * b_abc * c_abc) ≤ (q - 1) * q * q₁ := by
      rw [one_mul]
      have hrad_mul := radical_mul_le hb_pos.ne' hc_pos.ne'
      have hrad_b := radical_mul_le (by omega : q - 1 ≠ 0) (pow_ne_zero b hq₁.ne_zero)
      have hrad_qm1 : radical (q - 1) ≤ q - 1 :=
        Nat.le_of_dvd (by omega) (radical_dvd_self (by omega : q - 1 ≠ 0)).1
      have hrad_q1b : radical (q₁ ^ b) ≤ q₁ :=
        le_trans (radical_pow_le b) (Nat.le_of_dvd hq₁.pos (radical_dvd_self hq₁.ne_zero).1)
      have hrad_c : radical (q ^ (2 * e + 1)) ≤ q :=
        le_trans (radical_pow_le (2 * e + 1)) (Nat.le_of_dvd hq.pos (radical_dvd_self hq.ne_zero).1)
      calc
        radical (b_abc * c_abc) ≤ radical b_abc * radical c_abc := hrad_mul
        _ ≤ (radical (q - 1) * radical (q₁ ^ b)) * radical c_abc := Nat.mul_le_mul_right _ hrad_b
        _ ≤ ((q - 1) * q₁) * q := Nat.mul_le_mul (Nat.mul_le_mul hrad_qm1 hrad_q1b) hrad_c
        _ = (q - 1) * q * q₁ := by ring
    have hq1_3_le : q₁ ^ 3 ≤ q₁ ^ b := Nat.pow_le_pow_right hq₁.pos hb
    have hqm1_q1_3_lt : (q - 1) * q₁ ^ 3 < c_abc := by
      calc
        (q - 1) * q₁ ^ 3 ≤ (q - 1) * q₁ ^ b := Nat.mul_le_mul_left (q - 1) hq1_3_le
        _ < 1 + (q - 1) * q₁ ^ b := by omega
        _ = c_abc := hgeom
    have hrad_cube_lt : radical (1 * b_abc * c_abc) ^ 3 < q ^ (2 * e + 6) := by
      have hqm1_sq : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
      calc
        radical (1 * b_abc * c_abc) ^ 3 ≤ ((q - 1) * q * q₁) ^ 3 := Nat.pow_le_pow_left hrad_le 3
        _ = (q - 1) ^ 2 * q ^ 3 * ((q - 1) * q₁ ^ 3) := by ring
        _ < (q - 1) ^ 2 * q ^ 3 * c_abc :=
            Nat.mul_lt_mul_of_pos_left hqm1_q1_3_lt
              (Nat.mul_pos (pow_pos (by omega) 2) (pow_pos hq.pos 3))
        _ ≤ q ^ 2 * q ^ 3 * q ^ (2 * e + 1) :=
            Nat.mul_le_mul_right c_abc (Nat.mul_le_mul_right (q ^ 3) hqm1_sq)
        _ = q ^ (2 * e + 6) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
    rw [h25] at habc
    have hpow72 := pow_lt_pow_left₀ habc (Nat.cast_nonneg _) (by decide : 72 ≠ 0)
    have hR72 : (K (1 / 24) * (radical (1 * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 72 =
        K (1 / 24) ^ 72 * ((radical (1 * b_abc * c_abc) : ℝ) ^ 3) ^ 25 := by
      have hrad_nn : 0 ≤ (radical (1 * b_abc * c_abc) : ℝ) := Nat.cast_nonneg _
      rw [mul_pow, ← Real.rpow_natCast ((radical (1 * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 72,
        ← Real.rpow_mul hrad_nn]
      have h75 : (25 : ℝ) / 24 * (72 : ℕ) = (75 : ℕ) := by norm_num
      rw [h75, Real.rpow_natCast, ← pow_mul]
    rw [hR72] at hpow72
    have hrad3_r : (radical (1 * b_abc * c_abc) : ℝ) ^ 3 < (q : ℝ) ^ (2 * e + 6) := by
      exact_mod_cast hrad_cube_lt
    have hpow25 := pow_lt_pow_left₀ hrad3_r (by positivity) (by decide : 25 ≠ 0)
    have hR_bound : K (1 / 24) ^ 72 * ((radical (1 * b_abc * c_abc) : ℝ) ^ 3) ^ 25 <
        K (1 / 24) ^ 72 * (q : ℝ) ^ (50 * e + 150) := by
      rw [← pow_mul (q : ℝ) (2 * e + 6) 25, show (2 * e + 6) * 25 = 50 * e + 150 by ring] at hpow25
      exact mul_lt_mul_of_pos_left hpow25 (pow_pos hK_pos 72)
    have h78_le : 78 ≤ 94 * e := by omega
    have hL72 : (c_abc : ℝ) ^ 72 = (q : ℝ) ^ (94 * e - 78) * (q : ℝ) ^ (50 * e + 150) := by
      dsimp only [c_abc]
      rw [Nat.cast_pow, ← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hL72] at hpow72
    have h94 : (q : ℝ) ^ (94 * e - 78) < K (1 / 24) ^ 72 :=
      lt_of_mul_lt_mul_right (lt_trans hpow72 hR_bound) (pow_nonneg (Nat.cast_nonneg _) _)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq.one_le
    have h2e : (q : ℝ) ^ (2 * e) < K (1 / 24) ^ 9 := by
      have h16_le : 16 * e ≤ 94 * e - 78 := by omega
      have hpow8 : ((q : ℝ) ^ (2 * e)) ^ 8 < (K (1 / 24) ^ 9) ^ 8 := by
        rw [← pow_mul, ← pow_mul, show 2 * e * 8 = 16 * e by ring, show 9 * 8 = 72 by decide]
        exact lt_of_le_of_lt (pow_le_pow_right₀ hq_ge1 h16_le) h94
      exact lt_of_pow_lt_pow_left₀ 8 (pow_nonneg hK_pos.le 9) hpow8
    have hqq₁ : ((q * q₁ : ℕ) : ℝ) < K (1 / 24) ^ 9 := by
      have hq1_3_lt_c : q₁ ^ 3 < c_abc := by
        have h2qm1 : 2 ≤ q - 1 := by omega
        calc
          q₁ ^ 3 = 1 * q₁ ^ 3 := (one_mul _).symm
          _ < (q - 1) * q₁ ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hq₁.pos 3)
          _ < c_abc := hqm1_q1_3_lt
      have hprod24_lt : (q * q₁) ^ 24 < q ^ (16 * e + 32) := by
        have h8 : (q₁ ^ 3) ^ 8 < c_abc ^ 8 := Nat.pow_lt_pow_left hq1_3_lt_c (by decide : 8 ≠ 0)
        calc
          (q * q₁) ^ 24 = q ^ 24 * (q₁ ^ 3) ^ 8 := by ring
          _ < q ^ 24 * c_abc ^ 8 := Nat.mul_lt_mul_of_pos_left h8 (pow_pos hq.pos 24)
          _ = q ^ (16 * e + 32) := by
              dsimp only [c_abc]
              rw [← pow_mul, ← pow_add]
              congr 1
              omega
      have h16_32_le : 16 * e + 32 ≤ (94 * e - 78) * 3 := by omega
      have hpow24 : (((q * q₁ : ℕ) : ℝ)) ^ 24 < (K (1 / 24) ^ 9) ^ 24 := by
        have h1' : (((q * q₁ : ℕ) : ℝ)) ^ 24 < (q : ℝ) ^ (16 * e + 32) := by exact_mod_cast hprod24_lt
        have h2' : (q : ℝ) ^ (16 * e + 32) ≤ ((q : ℝ) ^ (94 * e - 78)) ^ 3 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hq_ge1 h16_32_le
        have h3' : ((q : ℝ) ^ (94 * e - 78)) ^ 3 < (K (1 / 24) ^ 72) ^ 3 :=
          pow_lt_pow_left₀ h94 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
        have h72_3 : (K (1 / 24) ^ 72) ^ 3 = (K (1 / 24) ^ 9) ^ 24 := by
          rw [← pow_mul, ← pow_mul]
        exact lt_trans h1' (lt_of_le_of_lt h2' (h72_3 ▸ h3'))
      exact lt_of_pow_lt_pow_left₀ 24 (pow_nonneg hK_pos.le 9) hpow24
    exact ⟨h94, h2e, hqq₁⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **[Block 3 — Captured `ω(d) = 3` predicate]** Complete captured predicate on the stratum
`P.α = 1 ∧ omega P.index = 3` with `q₀ = max(P.index.primeFactors)` and `g ∣ 2 * e₀ + 1`, covering
`4 ≤ e₀` as well as `e₀ = 3` whenever `1 < g`, `P.s ≤ q₀`, `q₁ ∣ (q₀ - 1) * P.v`,
`q₂ ∣ (q₀ - 1) * P.v`, or `¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))`. -/
@[expose] def IsLockCOmegaThreeCaptured {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : Prop :=
  let e₀ := P.m.factorization q₀
  let g := eulerGeneratorCofactor P q₀
  P.α = 1 ∧ omega P.index = 3 ∧
  q₀ ∈ P.m.primeFactors ∧ P.p ∣ σ 1 (q₀ ^ (2 * e₀)) ∧
  g ∣ 2 * e₀ + 1 ∧
  ∃ q₁ q₂ : ℕ,
    P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ ∧
    (4 ≤ e₀ ∨
      (e₀ = 3 ∧ (1 < g ∨ P.s ≤ q₀ ∨
        q₁ ∣ (q₀ - 1) * P.v ∨ q₂ ∣ (q₀ - 1) * P.v ∨
        ¬ (q₀ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))))))

/-- **[Block 3 — Thm 5]** Explicit envelope `rad(d) < 9 ^ 21 * M₀ ^ 17 ∧ n < B` at `ε = 1 / 24`
over the entire `IsLockCOmegaThreeCaptured` stratum (valid whenever `1 ≤ M₀`, with tightenings
`< M₀ ^ 17` and `< M₀ ^ 5` when `g = 1`), and parametric closure for every `ω(d) = k ≥ 2`
whenever `q₀ = max(d.pf)`, `g ∣ 2 * e₀ + 1`, and `k + 4 ≤ 2 * e₀`. -/
theorem alpha_one_omega_three_and_parametric_k_effective_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    -- (1) Explicit envelope at ε = 1 / 24 over the entire IsLockCOmegaThreeCaptured stratum (valid whenever 1 ≤ M₀)
    (∀ (M₀ B₀ B : ℕ),
      K (1 / 24) < (M₀ : ℝ) →
      K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ) →
      (B₀ ^ B₀) ^ 12 ≤ B →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        IsLockCOmegaThreeCaptured P q₀ →
        radical P.index < 9 ^ 21 * M₀ ^ 17 ∧ n < B ∧
        (eulerGeneratorCofactor P q₀ = 1 →
          radical P.index < M₀ ^ 17 ∧
          (4 ≤ P.m.factorization q₀ → radical P.index < M₀ ^ 5))) ∧
    -- (2) Parametric closure for EVERY ω(d) = k ≥ 2, q₀ = max(d.pf), g ∣ 2e₀+1, k+4 ≤ 2e₀
    (∀ (k : ℕ), 2 ≤ k →
      let N_k := 2 * k + 10
      let E_k := (k + 5) / 2
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = k →
        ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
        eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 →
        k + 4 ≤ 2 * P.m.factorization q₀ →
        (q₀ : ℝ) < K (1 / (N_k : ℝ)) ^ (2 * N_k) * ((2 * E_k + 1 : ℕ) : ℝ) ^ (3 * (N_k + 1)) ∧
        (radical P.index : ℝ) <
          (K (1 / (N_k : ℝ)) ^ (2 * N_k) * ((2 * E_k + 1 : ℕ) : ℝ) ^ (3 * (N_k + 1))) ^ k ∧
        (eulerGeneratorCofactor P q₀ = 1 →
          (radical P.index : ℝ) < K (1 / (N_k : ℝ)) ^ (2 * k * N_k))) := by
  have hT4 := alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds K hABC
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  refine ⟨?_, ?_⟩
  · intro M₀ B₀ B hM₀ hB₀ hB n hodd hperf P q₀ hcap
    have hM₀_ge1 : 1 ≤ M₀ := by
      have h0 : (0 : ℝ) < (M₀ : ℝ) := lt_trans hK24_pos hM₀
      exact Nat.cast_pos.mp h0
    have hB₀_ge1 : 1 ≤ B₀ := by
      have hR_pos : (0 : ℝ) < ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) := by positivity
      have h0 : (0 : ℝ) < (B₀ : ℝ) :=
        lt_trans (mul_pos (pow_pos hK6_pos 6) (pow_pos hR_pos 7)) hB₀
      exact Nat.cast_pos.mp h0
    rcases hcap with ⟨hα1, hω3, hq₀, hp_dvd, hg_dvd, q₁, q₂, hpf_d, hq₁₂, hq₂₀, hcases⟩
    set e₀ : ℕ := P.m.factorization q₀
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hd_pos := index_pos_lc3 P
    have hd_odd := index_odd_lc3 hodd P
    have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, true_or])
    have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₁_o : Odd q₁ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, true_or]))
    have hq₂_o : Odd q₂ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
    have hq₀_o : Odd q₀ := odd_of_dvd_odd_lc3 hd_odd (Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]))
    have hq₁_ge3 : 3 ≤ q₁ := by have := hq₁_p.two_le; have := Nat.odd_iff.mp hq₁_o; omega
    have hq₂_ge5 : 5 ≤ q₂ := by have := hq₂_p.two_le; have := Nat.odd_iff.mp hq₂_o; omega
    have hq₀_ge3 : 3 ≤ q₀ := by omega
    have hrad_eq : radical P.index = q₁ * q₂ * q₀ := by
      unfold radical
      rw [hpf_d,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton, mul_assoc]
    have hrad_lt_q03 : radical P.index < q₀ ^ 3 := by
      rw [hrad_eq]
      have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
      calc
        q₁ * q₂ * q₀ < (q₀ * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h12 hq₀_p.pos
        _ = q₀ ^ 3 := by ring
    obtain ⟨hg_pos, _, _, hcop_g_q₀, hd_eq_gσ, hg_dvd_d, _, _, _, _, _, _, _, hndvd_sv, _, _, _, _⟩ :=
      alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hg_le : g ≤ 2 * e₀ + 1 := Nat.le_of_dvd (by omega) hg_dvd
    have hstep24 : ∀ s₁ s₂ : ℕ, P.s = s₁ * s₂ →
        (∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v) →
        (q₀ : ℝ) ^ (96 * e₀ + 48) <
          K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150) := by
      intro s₁ s₂ hs_eq hs₂_dvd
      have hs₂_pos : 0 < s₂ := by
        by_contra h0
        have : s₂ = 0 := by omega
        rw [this, mul_zero] at hs_eq
        exact P.hs_pos.ne' hs_eq
      have hε_pos : (0 : ℝ) < 1 / 24 := by norm_num
      have habc := hT4.1 n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ hs_eq hs₂_dvd (1 / 24) hε_pos
      change (s₂ : ℝ) ^ (1 + (1 : ℝ) / 24) * (q₀ : ℝ) ^ (4 * e₀ + 2) <
        K (1 / 24) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 24) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + (1 : ℝ) / 24)) at habc
      have hs₂_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) ^ (1 + (1 : ℝ) / 24) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hs₂_pos) (by norm_num)
      have hq₀_ineq : (q₀ : ℝ) ^ (4 * e₀ + 2) <
          K (1 / 24) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (((25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ)) *
            (q₀ : ℝ) ^ ((((2 * e₀ + 6) * 25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ)) := by
        have h1' : (q₀ : ℝ) ^ (4 * e₀ + 2) ≤
            (s₂ : ℝ) ^ (1 + (1 : ℝ) / 24) * (q₀ : ℝ) ^ (4 * e₀ + 2) :=
          le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) hs₂_ge1
        have h2' := lt_of_le_of_lt h1' habc
        have hdiv : (1 : ℝ) + 1 / 24 = ((25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) := by norm_num
        have hmul : ((2 * e₀ + 6 : ℕ) : ℝ) * (1 + (1 : ℝ) / 24) =
            (((2 * e₀ + 6) * 25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ) := by
          rw [hdiv, Nat.cast_mul]; ring
        rwa [hmul, hdiv] at h2'
      have hpow24 := pow_lt_pow_left₀ hq₀_ineq (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 24 ≠ 0)
      have hL24 : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ 24 = (q₀ : ℝ) ^ (96 * e₀ + 48) := by
        rw [← pow_mul]; congr 1; ring
      have hR24 : (K (1 / 24) ^ 2 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ (((25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ)) *
            (q₀ : ℝ) ^ ((((2 * e₀ + 6) * 25 : ℕ) : ℝ) / ((24 : ℕ) : ℝ))) ^ 24 =
          K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150) := by
        rw [mul_pow, mul_pow, ← pow_mul,
          rpow_div_nat_pow_lc3 (Nat.cast_nonneg _) 25 (by decide : 0 < 24),
          rpow_div_nat_pow_lc3 (Nat.cast_nonneg _) ((2 * e₀ + 6) * 25) (by decide : 0 < 24)]
        congr 2
        ring
      rwa [hL24, hR24] at hpow24
    have hrad_bounds :
        (g = 1 → radical P.index < M₀ ^ 17 ∧ (4 ≤ e₀ → radical P.index < M₀ ^ 5)) ∧
        radical P.index < 9 ^ 21 * M₀ ^ 17 := by
      rcases hcases with he4 | ⟨he3, he3_cases⟩
      · set s₂ := Nat.gcd P.s q₀
        set s₁ := P.s / s₂
        obtain ⟨hs_eq, hs₂_sub, hs₁_sub, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₀)
        have hs₁_sub_pair : s₁.primeFactors ⊆ {q₁, q₂} := by
          intro r hr
          have hmem := hs₁_sub hr
          rw [Finset.mem_sdiff, hpf_d, hq₀_p.primeFactors] at hmem
          rcases hmem with ⟨h1, h2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
          rcases h1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl h2
        have hs₁_le_prod : s₁ ≤ q₁ * q₂ := by
          have hprod_le : ∏ r ∈ s₁.primeFactors, r ≤ ∏ r ∈ ({q₁, q₂} : Finset ℕ), r :=
            Finset.prod_le_prod_of_subset_of_one_le hs₁_sub_pair fun r hr _ ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              rcases hr with rfl | rfl
              · exact hq₁_p.one_le
              · exact hq₂_p.one_le
          rw [← hs₁_eq, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
            Finset.prod_singleton] at hprod_le
          exact hprod_le
        have hs₁_lt_q02 : s₁ < q₀ ^ 2 := by
          have h12 : q₁ * q₂ < q₀ * q₀ := Nat.mul_lt_mul'' (lt_trans hq₁₂ hq₂₀) hq₂₀
          calc
            s₁ ≤ q₁ * q₂ := hs₁_le_prod
            _ < q₀ * q₀ := h12
            _ = q₀ ^ 2 := (sq q₀).symm
        have hs₂_dvd : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
          intro r hr
          have hrq₀ := hs₂_sub r hr
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrq₀ g) (q₀ - 1)) P.v
        have h24 := hstep24 s₁ s₂ hs_eq hs₂_dvd
        have hrad_gen : radical P.index < 9 ^ 21 * M₀ ^ 17 := by
          set d : ℕ := e₀ - 4
          have he₀_eq : e₀ = 4 + d := (Nat.add_sub_cancel' he4).symm
          have hcube : (2 * e₀ + 1) ^ 3 ≤ 9 ^ 3 * q₀ ^ d := by
            have h1' := cube_linear_le_lc3 (d := d) (by decide : 5 ≤ 9)
            have h2e : 2 * e₀ + 1 = 9 + 2 * d := by omega
            have h3q : 3 ^ d ≤ q₀ ^ d := Nat.pow_le_pow_left hq₀_ge3 d
            rw [h2e]
            exact le_trans h1' (Nat.mul_le_mul_left _ h3q)
          have hg3s₁_lt : g ^ 3 * s₁ < 9 ^ 3 * q₀ ^ (d + 2) := by
            have hg3 : g ^ 3 ≤ 9 ^ 3 * q₀ ^ d :=
              le_trans (Nat.pow_le_pow_left hg_le 3) hcube
            calc
              g ^ 3 * s₁ < (9 ^ 3 * q₀ ^ d) * q₀ ^ 2 :=
                Nat.mul_lt_mul_of_le_of_lt' hg3 hs₁_lt_q02 (pow_pos hg_pos 3)
              _ = 9 ^ 3 * q₀ ^ (d + 2) := by rw [mul_assoc, ← pow_add]
          have hg3s₁_r : ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 < (9 : ℝ) ^ 75 * (q₀ : ℝ) ^ (25 * d + 50) := by
            have h1' : ((g ^ 3 * s₁ : ℕ) : ℝ) < (9 : ℝ) ^ 3 * (q₀ : ℝ) ^ (d + 2) := by
              exact_mod_cast hg3s₁_lt
            have h2' := pow_lt_pow_left₀ h1' (Nat.cast_nonneg _) (by decide : 25 ≠ 0)
            rw [mul_pow, ← pow_mul, ← pow_mul] at h2'
            simpa only [show (3 : ℕ) * 25 = 75 by decide,
              show (d + 2) * 25 = 25 * d + 50 by ring] using h2'
          have hR_bound : K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150) <
              (9 : ℝ) ^ 75 * K (1 / 24) ^ 48 * (q₀ : ℝ) ^ (50 * e₀ + 25 * d + 200) := by
            have h1' := mul_lt_mul_of_pos_left hg3s₁_r (pow_pos hK24_pos 48)
            have h1'' : K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 <
                K (1 / 24) ^ 48 * (9 : ℝ) ^ 75 * (q₀ : ℝ) ^ (25 * d + 50) := by
              simpa only [mul_assoc] using h1'
            have h2'' := mul_lt_mul_of_pos_right h1'' (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) (50 * e₀ + 150))
            calc
              K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150)
                < K (1 / 24) ^ 48 * (9 : ℝ) ^ 75 * (q₀ : ℝ) ^ (25 * d + 50) *
                    (q₀ : ℝ) ^ (50 * e₀ + 150) := h2''
              _ = (9 : ℝ) ^ 75 * K (1 / 24) ^ 48 * (q₀ : ℝ) ^ (50 * e₀ + 25 * d + 200) := by
                  rw [mul_assoc (K (1 / 24) ^ 48 * (9 : ℝ) ^ 75), ← pow_add,
                    show (25 * d + 50) + (50 * e₀ + 150) = 50 * e₀ + 25 * d + 200 by ring]
                  ring
          have hq₀_32 : (q₀ : ℝ) ^ 32 < (9 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48 := by
            have hlt := lt_trans h24 hR_bound
            have hexp_ge : 32 + (50 * e₀ + 25 * d + 200) ≤ 96 * e₀ + 48 := by omega
            have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
            have hL_le : (q₀ : ℝ) ^ 32 * (q₀ : ℝ) ^ (50 * e₀ + 25 * d + 200) ≤
                (q₀ : ℝ) ^ (96 * e₀ + 48) := by
              rw [← pow_add]
              exact pow_le_pow_right₀ hq_ge1 hexp_ge
            have hq32_K : (q₀ : ℝ) ^ 32 < (9 : ℝ) ^ 75 * K (1 / 24) ^ 48 :=
              lt_of_mul_lt_mul_right (lt_of_le_of_lt hL_le hlt)
                (pow_nonneg (Nat.cast_nonneg _) _)
            have hK48_lt : K (1 / 24) ^ 48 < (M₀ : ℝ) ^ 48 :=
              pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0)
            exact lt_trans hq32_K (mul_lt_mul_of_pos_left hK48_lt (by positivity))
          have hrad_pow32 : ((radical P.index : ℕ) : ℝ) ^ 32 <
              ((9 ^ 8 * M₀ ^ 5 : ℕ) : ℝ) ^ 32 := by
            have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
            have h1' : (radical P.index : ℝ) ^ 32 < ((q₀ : ℝ) ^ 32) ^ 3 := by
              have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 32 ≠ 0)
              rwa [← pow_mul, mul_comm 3 32, pow_mul] at h'
            have h2' : ((q₀ : ℝ) ^ 32) ^ 3 < ((9 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48) ^ 3 :=
              pow_lt_pow_left₀ hq₀_32 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
            have h3' : ((9 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48) ^ 3 ≤ ((9 ^ 8 * M₀ ^ 5 : ℕ) : ℝ) ^ 32 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
                mul_pow, ← pow_mul, ← pow_mul]
              exact mul_le_mul
                (pow_le_pow_right₀ (by norm_num) (by decide : 75 * 3 ≤ 8 * 32))
                (pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 5 * 32))
                (by positivity) (by positivity)
            exact lt_trans h1' (lt_of_lt_of_le h2' h3')
          have hrad_lt_8 : radical P.index < 9 ^ 8 * M₀ ^ 5 :=
            Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 32 (by positivity) hrad_pow32)
          have hle_big : 9 ^ 8 * M₀ ^ 5 ≤ 9 ^ 21 * M₀ ^ 17 :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide : 1 ≤ 9) (by decide : 8 ≤ 21))
              (Nat.pow_le_pow_right hM₀_ge1 (by decide : 5 ≤ 17))
          exact lt_of_lt_of_le hrad_lt_8 hle_big
        have hg1_part : g = 1 → radical P.index < M₀ ^ 17 ∧ (4 ≤ e₀ → radical P.index < M₀ ^ 5) := by
          intro hg1
          have hg3s₁_r : ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 < (q₀ : ℝ) ^ 50 := by
            have hs₁_r : ((g ^ 3 * s₁ : ℕ) : ℝ) < (q₀ : ℝ) ^ 2 := by
              rw [hg1, one_pow, one_mul]
              exact_mod_cast hs₁_lt_q02
            have h2' := pow_lt_pow_left₀ hs₁_r (Nat.cast_nonneg _) (by decide : 25 ≠ 0)
            rwa [← pow_mul] at h2'
          have hR_bound : K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150) <
              K (1 / 24) ^ 48 * (q₀ : ℝ) ^ (50 * e₀ + 200) := by
            have h1' := mul_lt_mul_of_pos_left hg3s₁_r (pow_pos hK24_pos 48)
            have h2' := mul_lt_mul_of_pos_right h1' (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) (50 * e₀ + 150))
            have hq_eq : (q₀ : ℝ) ^ 50 * (q₀ : ℝ) ^ (50 * e₀ + 150) =
                (q₀ : ℝ) ^ (50 * e₀ + 200) := by
              rw [← pow_add, show 50 + (50 * e₀ + 150) = 50 * e₀ + 200 by ring]
            calc
              K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 150)
                < K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 50 * (q₀ : ℝ) ^ (50 * e₀ + 150) := h2'
              _ = K (1 / 24) ^ 48 * (q₀ : ℝ) ^ (50 * e₀ + 200) := by rw [mul_assoc, hq_eq]
          have hq₀_32 : (q₀ : ℝ) ^ 32 < (M₀ : ℝ) ^ 48 := by
            have hlt := lt_trans h24 hR_bound
            have hexp_ge : 32 + (50 * e₀ + 200) ≤ 96 * e₀ + 48 := by omega
            have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_p.one_le
            have hL_le : (q₀ : ℝ) ^ 32 * (q₀ : ℝ) ^ (50 * e₀ + 200) ≤ (q₀ : ℝ) ^ (96 * e₀ + 48) := by
              rw [← pow_add]; exact pow_le_pow_right₀ hq_ge1 hexp_ge
            have hq32_K : (q₀ : ℝ) ^ 32 < K (1 / 24) ^ 48 :=
              lt_of_mul_lt_mul_right (lt_of_le_of_lt hL_le hlt) (pow_nonneg (Nat.cast_nonneg _) _)
            exact lt_trans hq32_K (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0))
          have hrad_pow32 : ((radical P.index : ℕ) : ℝ) ^ 32 < ((M₀ ^ 5 : ℕ) : ℝ) ^ 32 := by
            have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
            have h1' : (radical P.index : ℝ) ^ 32 < ((q₀ : ℝ) ^ 32) ^ 3 := by
              have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 32 ≠ 0)
              rwa [← pow_mul, mul_comm 3 32, pow_mul] at h'
            have h2' : ((q₀ : ℝ) ^ 32) ^ 3 < ((M₀ : ℝ) ^ 48) ^ 3 :=
              pow_lt_pow_left₀ hq₀_32 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
            have h3' : ((M₀ : ℝ) ^ 48) ^ 3 ≤ ((M₀ ^ 5 : ℕ) : ℝ) ^ 32 := by
              rw [← pow_mul, Nat.cast_pow, ← pow_mul]
              exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 5 * 32)
            exact lt_trans h1' (lt_of_lt_of_le h2' h3')
          have hrad_lt_5 : radical P.index < M₀ ^ 5 :=
            Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 32 (by positivity) hrad_pow32)
          exact ⟨lt_of_lt_of_le hrad_lt_5 (Nat.pow_le_pow_right hM₀_ge1 (by decide : 5 ≤ 17)),
            fun _ ↦ hrad_lt_5⟩
        exact ⟨hg1_part, hrad_gen⟩
      · have hg_dvd_7 : g ∣ 7 := by simpa only [he3] using hg_dvd
        have hg_cases : g = 1 ∨ g = 7 :=
          (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd g hg_dvd_7
        by_cases hg1 : g = 1
        · have hq₀_ndvd_s : ¬ (q₀ ∣ P.s) := by
            refine (hndvd_sv ?_).1
            change ¬ (q₀ ∣ g + 1)
            rw [hg1]
            intro hd2
            have hle2 := Nat.le_of_dvd (by decide : 0 < 1 + 1) hd2
            omega
          have hs_sub_pair : P.s.primeFactors ⊆ {q₁, q₂} := by
            set s₂ := Nat.gcd P.s q₀
            set s₁ := P.s / s₂
            obtain ⟨_, _, hs₁_sub, _⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₀)
            have hcop_s_q0 : Nat.Coprime P.s q₀ := (hq₀_p.coprime_iff_not_dvd.mpr hq₀_ndvd_s).symm
            have hs₂_eq1 : s₂ = 1 := hcop_s_q0.gcd_eq_one
            have hs₁_eq_s : s₁ = P.s := by dsimp only [s₁]; rw [hs₂_eq1, Nat.div_one]
            intro r hr
            rw [← hs₁_eq_s] at hr
            have hmem := hs₁_sub hr
            rw [Finset.mem_sdiff, hpf_d, hq₀_p.primeFactors] at hmem
            rcases hmem with ⟨h1, h2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
            rcases h1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl h2
          have hs_le_prod : P.s ≤ q₁ * q₂ := by
            have hs_eq_prod : P.s = ∏ r ∈ P.s.primeFactors, r := by
              set s₂ := Nat.gcd P.s q₀
              set s₁ := P.s / s₂
              obtain ⟨_, _, _, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₀)
              have hcop_s_q0 : Nat.Coprime P.s q₀ := (hq₀_p.coprime_iff_not_dvd.mpr hq₀_ndvd_s).symm
              have hs₁_eq_s : s₁ = P.s := by dsimp only [s₁, s₂]; rw [hcop_s_q0.gcd_eq_one, Nat.div_one]
              change s₁ = ∏ r ∈ s₁.primeFactors, r at hs₁_eq
              rwa [hs₁_eq_s] at hs₁_eq
            have hp : ∏ r ∈ P.s.primeFactors, r ≤ ∏ r ∈ ({q₁, q₂} : Finset ℕ), r :=
              Finset.prod_le_prod_of_subset_of_one_le hs_sub_pair fun r hr _ ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl
                · exact hq₁_p.one_le
                · exact hq₂_p.one_le
            rwa [← hs_eq_prod, Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
              Finset.prod_singleton] at hp
          rcases he3_cases with hg_gt1 | hs_le | hq1_dvd | hq2_dvd | hq0_ndvd
          · exfalso; omega
          · have hsub_s : ∃ s₁ s₂ : ℕ, P.s = s₁ * s₂ ∧
                (∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v) ∧ s₁ ≤ q₀ :=
              ⟨P.s, 1, (mul_one P.s).symm, fun r hr ↦ by simp only [Nat.primeFactors_one,
                Finset.notMem_empty] at hr, hs_le⟩
            obtain ⟨s₁, s₂, hs_eq, hs₂_dvd, hs₁_le⟩ := hsub_s
            have h24 := hstep24 s₁ s₂ hs_eq hs₂_dvd
            rw [he3, hg1] at h24
            have hq₀_11 : (q₀ : ℝ) ^ 11 < (M₀ : ℝ) ^ 48 := by
              have hg3s₁_le : ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 ≤ (q₀ : ℝ) ^ 25 := by
                have h1' : ((1 ^ 3 * s₁ : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
                  rw [one_pow, one_mul]; exact_mod_cast hs₁_le
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 25
              have hR_bound : K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 ≤
                  K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by
                have h1' := mul_le_mul_of_nonneg_left hg3s₁_le (pow_nonneg hK24_pos.le 48)
                have h2' := mul_le_mul_of_nonneg_right h1' (pow_nonneg (Nat.cast_nonneg q₀) 300)
                calc
                  K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300
                    ≤ K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 := h2'
                  _ = K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by
                      rw [mul_assoc, ← pow_add]
              have hlt := lt_of_lt_of_le (by simpa only [(by decide : 96 * 3 + 48 = 336),
                (by decide : 50 * 3 + 150 = 300)] using h24) hR_bound
              rw [show (336 : ℕ) = 11 + 325 by decide, pow_add] at hlt
              have hq11_K := lt_of_mul_lt_mul_right hlt (pow_nonneg (Nat.cast_nonneg _) _)
              exact lt_trans hq11_K (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0))
            have hrad_pow11 : ((radical P.index : ℕ) : ℝ) ^ 11 < ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
              have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
              have h1' : (radical P.index : ℝ) ^ 11 < ((q₀ : ℝ) ^ 11) ^ 3 := by
                have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 11 ≠ 0)
                rwa [← pow_mul, mul_comm 3 11, pow_mul] at h'
              have h2' : ((q₀ : ℝ) ^ 11) ^ 3 < ((M₀ : ℝ) ^ 48) ^ 3 :=
                pow_lt_pow_left₀ hq₀_11 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
              have h3' : ((M₀ : ℝ) ^ 48) ^ 3 ≤ ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
                rw [← pow_mul, Nat.cast_pow, ← pow_mul]
                exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 17 * 11)
              exact lt_trans h1' (lt_of_lt_of_le h2' h3')
            have hrad_lt_17 : radical P.index < M₀ ^ 17 :=
              Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (by positivity) hrad_pow11)
            have hle_big : M₀ ^ 17 ≤ 9 ^ 21 * M₀ ^ 17 :=
              Nat.le_mul_of_pos_left _ (by positivity)
            exact ⟨fun _ ↦ ⟨hrad_lt_17, fun he4 ↦ by omega⟩, lt_of_lt_of_le hrad_lt_17 hle_big⟩
          · set s₂ := Nat.gcd P.s q₁
            set s₁ := P.s / s₂
            obtain ⟨hs_eq, hs₂_sub, hs₁_sub, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₁)
            have hs₁_sub2 : s₁.primeFactors ⊆ {q₂} := by
              intro r hr
              have hmem := hs₁_sub hr
              rw [Finset.mem_sdiff, hpf_d, hq₁_p.primeFactors] at hmem
              rcases hmem with ⟨h1, h2⟩
              have hr_s1 : r ∣ s₁ := Nat.dvd_of_mem_primeFactors hr
              have hr_s : r ∣ P.s := dvd_trans hr_s1 ⟨s₂, by rw [hs_eq]⟩
              have hr_ne_q0 : r ≠ q₀ := fun heq ↦ hq₀_ndvd_s (heq ▸ hr_s)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl | rfl
              · exact absurd rfl h2
              · exact Finset.mem_singleton.mpr rfl
              · exact absurd rfl hr_ne_q0
            have hs₁_le : s₁ ≤ q₀ := by
              have hp : ∏ r ∈ s₁.primeFactors, r ≤ ∏ r ∈ ({q₂} : Finset ℕ), r :=
                Finset.prod_le_prod_of_subset_of_one_le hs₁_sub2 fun r hr _ ↦ by
                  rw [Finset.mem_singleton.mp hr]; exact hq₂_p.one_le
              rw [← hs₁_eq, Finset.prod_singleton] at hp
              exact le_trans hp (le_of_lt hq₂₀)
            have hs₂_dvd : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
              intro r hr
              have h1' : r ∣ (q₀ - 1) * P.v := dvd_trans (hs₂_sub r hr) hq1_dvd
              have h2' : r ∣ (q₀ * g) * ((q₀ - 1) * P.v) := dvd_mul_of_dvd_right h1' (q₀ * g)
              simpa only [mul_assoc] using h2'
            have h24 := hstep24 s₁ s₂ hs_eq hs₂_dvd
            rw [he3, hg1] at h24
            have hq₀_11 : (q₀ : ℝ) ^ 11 < (M₀ : ℝ) ^ 48 := by
              have hg3s₁_le : ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 ≤ (q₀ : ℝ) ^ 25 := by
                have h1' : ((1 ^ 3 * s₁ : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
                  rw [one_pow, one_mul]; exact_mod_cast hs₁_le
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 25
              have hR_bound : K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 ≤
                  K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by
                have h1' := mul_le_mul_of_nonneg_left hg3s₁_le (pow_nonneg hK24_pos.le 48)
                have h2' := mul_le_mul_of_nonneg_right h1' (pow_nonneg (Nat.cast_nonneg q₀) 300)
                calc
                  K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300
                    ≤ K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 := h2'
                  _ = K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by rw [mul_assoc, ← pow_add]
              have hlt := lt_of_lt_of_le (by simpa only [(by decide : 96 * 3 + 48 = 336),
                (by decide : 50 * 3 + 150 = 300)] using h24) hR_bound
              rw [show (336 : ℕ) = 11 + 325 by decide, pow_add] at hlt
              have hq11_K := lt_of_mul_lt_mul_right hlt (pow_nonneg (Nat.cast_nonneg _) _)
              exact lt_trans hq11_K (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0))
            have hrad_pow11 : ((radical P.index : ℕ) : ℝ) ^ 11 < ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
              have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
              have h1' : (radical P.index : ℝ) ^ 11 < ((q₀ : ℝ) ^ 11) ^ 3 := by
                have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 11 ≠ 0)
                rwa [← pow_mul, mul_comm 3 11, pow_mul] at h'
              have h2' : ((q₀ : ℝ) ^ 11) ^ 3 < ((M₀ : ℝ) ^ 48) ^ 3 :=
                pow_lt_pow_left₀ hq₀_11 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
              have h3' : ((M₀ : ℝ) ^ 48) ^ 3 ≤ ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
                rw [← pow_mul, Nat.cast_pow, ← pow_mul]
                exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 17 * 11)
              exact lt_trans h1' (lt_of_lt_of_le h2' h3')
            have hrad_lt_17 : radical P.index < M₀ ^ 17 :=
              Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (by positivity) hrad_pow11)
            exact ⟨fun _ ↦ ⟨hrad_lt_17, fun he4 ↦ by omega⟩,
              lt_of_lt_of_le hrad_lt_17 (Nat.le_mul_of_pos_left _ (by positivity))⟩
          · set s₂ := Nat.gcd P.s q₂
            set s₁ := P.s / s₂
            obtain ⟨hs_eq, hs₂_sub, hs₁_sub, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₂)
            have hs₁_sub1 : s₁.primeFactors ⊆ {q₁} := by
              intro r hr
              have hmem := hs₁_sub hr
              rw [Finset.mem_sdiff, hpf_d, hq₂_p.primeFactors] at hmem
              rcases hmem with ⟨h1, h2⟩
              have hr_s1 : r ∣ s₁ := Nat.dvd_of_mem_primeFactors hr
              have hr_s : r ∣ P.s := dvd_trans hr_s1 ⟨s₂, by rw [hs_eq]⟩
              have hr_ne_q0 : r ≠ q₀ := fun heq ↦ hq₀_ndvd_s (heq ▸ hr_s)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl | rfl
              · exact Finset.mem_singleton.mpr rfl
              · exact absurd rfl h2
              · exact absurd rfl hr_ne_q0
            have hs₁_le : s₁ ≤ q₀ := by
              have hp : ∏ r ∈ s₁.primeFactors, r ≤ ∏ r ∈ ({q₁} : Finset ℕ), r :=
                Finset.prod_le_prod_of_subset_of_one_le hs₁_sub1 fun r hr _ ↦ by
                  rw [Finset.mem_singleton.mp hr]; exact hq₁_p.one_le
              rw [← hs₁_eq, Finset.prod_singleton] at hp
              exact le_trans hp (le_of_lt (lt_trans hq₁₂ hq₂₀))
            have hs₂_dvd : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
              intro r hr
              have h1' : r ∣ (q₀ - 1) * P.v := dvd_trans (hs₂_sub r hr) hq2_dvd
              have h2' : r ∣ (q₀ * g) * ((q₀ - 1) * P.v) := dvd_mul_of_dvd_right h1' (q₀ * g)
              simpa only [mul_assoc] using h2'
            have h24 := hstep24 s₁ s₂ hs_eq hs₂_dvd
            rw [he3, hg1] at h24
            have hq₀_11 : (q₀ : ℝ) ^ 11 < (M₀ : ℝ) ^ 48 := by
              have hg3s₁_le : ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 ≤ (q₀ : ℝ) ^ 25 := by
                have h1' : ((1 ^ 3 * s₁ : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
                  rw [one_pow, one_mul]; exact_mod_cast hs₁_le
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 25
              have hR_bound : K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 ≤
                  K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by
                have h1' := mul_le_mul_of_nonneg_left hg3s₁_le (pow_nonneg hK24_pos.le 48)
                have h2' := mul_le_mul_of_nonneg_right h1' (pow_nonneg (Nat.cast_nonneg q₀) 300)
                calc
                  K (1 / 24) ^ 48 * ((1 ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300
                    ≤ K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 := h2'
                  _ = K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by rw [mul_assoc, ← pow_add]
              have hlt := lt_of_lt_of_le (by simpa only [(by decide : 96 * 3 + 48 = 336),
                (by decide : 50 * 3 + 150 = 300)] using h24) hR_bound
              rw [show (336 : ℕ) = 11 + 325 by decide, pow_add] at hlt
              have hq11_K := lt_of_mul_lt_mul_right hlt (pow_nonneg (Nat.cast_nonneg _) _)
              exact lt_trans hq11_K (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0))
            have hrad_pow11 : ((radical P.index : ℕ) : ℝ) ^ 11 < ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
              have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
              have h1' : (radical P.index : ℝ) ^ 11 < ((q₀ : ℝ) ^ 11) ^ 3 := by
                have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 11 ≠ 0)
                rwa [← pow_mul, mul_comm 3 11, pow_mul] at h'
              have h2' : ((q₀ : ℝ) ^ 11) ^ 3 < ((M₀ : ℝ) ^ 48) ^ 3 :=
                pow_lt_pow_left₀ hq₀_11 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
              have h3' : ((M₀ : ℝ) ^ 48) ^ 3 ≤ ((M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
                rw [← pow_mul, Nat.cast_pow, ← pow_mul]
                exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 17 * 11)
              exact lt_trans h1' (lt_of_lt_of_le h2' h3')
            have hrad_lt_17 : radical P.index < M₀ ^ 17 :=
              Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (by positivity) hrad_pow11)
            exact ⟨fun _ ↦ ⟨hrad_lt_17, fun he4 ↦ by omega⟩,
              lt_of_lt_of_le hrad_lt_17 (Nat.le_mul_of_pos_left _ (by positivity))⟩
          · set m₀ := nonGeneratorPart P q₀
            set e₂ := P.m.factorization q₂
            obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _, _, _, _⟩ :=
              alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
            have hd_eq_σ : P.index = σ 1 (m₀ ^ 2) := by
              rw [hd_eq_gσ]
              change g * σ 1 (m₀ ^ 2) = σ 1 (m₀ ^ 2)
              rw [hg1, one_mul]
            have hq₂_mem_m₀ : q₂ ∈ m₀.primeFactors := by
              have hq₂_d : q₂ ∣ P.index := Nat.dvd_of_mem_primeFactors (by rw [hpf_d]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
              have hq₂_m2 : q₂ ∣ P.m ^ 2 := by
                refine dvd_trans hq₂_d ?_
                dsimp only [OddPerfectParams.index, OddPerfectParams.m]
                exact ⟨P.s * P.v ^ 2, by ring⟩
              have hq₂_m : q₂ ∈ P.m.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq₂_p, hq₂_p.dvd_of_dvd_pow hq₂_m2, (m_pos_lc3 P).ne'⟩
              rw [hm₀_pf]
              exact Finset.mem_erase.mpr ⟨by omega, hq₂_m⟩
            have he₂_pos : 1 ≤ e₂ := by
              dsimp only [e₂]
              rw [← hm₀_fact q₂ hq₂_mem_m₀]
              exact (hq₂_p.dvd_iff_one_le_factorization hm₀_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₂_mem_m₀)
            have hσq₂_dvd_d : σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := by
              dsimp only [e₂]
              rw [hd_eq_σ, ← hm₀_fact q₂ hq₂_mem_m₀]
              exact sigma_prime_pow_dvd_sigma_sq_lc3 hm₀_pos hq₂_mem_m₀
            set S₂ := σ 1 (q₂ ^ (2 * e₂))
            have hS₂_pos : 0 < S₂ := sigma_prime_pow_pos_lc3 hq₂_p (2 * e₂)
            have hS₂_gt : q₂ ^ (2 * e₂) < S₂ := prime_pow_lt_sigma_lc3 hq₂_p (by omega)
            have hS₂_pf : S₂.primeFactors = {q₁} := by
              ext r
              constructor
              · intro hr
                have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr
                have hr_S₂ : r ∣ S₂ := Nat.dvd_of_mem_primeFactors hr
                have hr_d : r ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_S₂ hσq₂_dvd_d, hd_pos.ne'⟩
                rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr_d
                rcases hr_d with rfl | rfl | rfl
                · exact Finset.mem_singleton.mpr rfl
                · exfalso
                  exact hr_p.not_dvd_one
                    (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
                        exact Nat.dvd_gcd dvd_rfl hr_S₂)
                · exact absurd hr_S₂ hq0_ndvd
              · intro hr
                rw [Finset.mem_singleton.mp hr]
                have hne1 : S₂ ≠ 1 := by
                  have h1_lt : 1 < q₂ ^ (2 * e₂) :=
                    one_lt_pow₀ hq₂_p.one_lt (by omega)
                  omega
                set p := S₂.minFac
                have hp_p : p.Prime := Nat.minFac_prime hne1
                have hp_mem : p ∈ S₂.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hp_p, Nat.minFac_dvd S₂, hS₂_pos.ne'⟩
                have hp_d : p ∈ P.index.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hp_p, dvd_trans (Nat.minFac_dvd S₂) hσq₂_dvd_d, hd_pos.ne'⟩
                rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp_d
                rcases hp_d with hp1 | hp2 | hp0
                · rwa [← hp1]
                · exfalso
                  exact hp_p.not_dvd_one
                    (by rw [← (coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)).gcd_eq_one]
                        exact Nat.dvd_gcd (hp2 ▸ dvd_refl q₂) (Nat.minFac_dvd S₂))
                · exact absurd (hp0 ▸ Nat.minFac_dvd S₂) hq0_ndvd
            set b : ℕ := S₂.factorization q₁
            have hS₂_eq : S₂ = q₁ ^ b := by
              have hprod := (Nat.prod_factorization_pow_eq_self hS₂_pos.ne').symm
              change S₂ = ∏ r ∈ S₂.factorization.support, r ^ S₂.factorization r at hprod
              rwa [Nat.support_factorization, hS₂_pf, Finset.prod_singleton] at hprod
            have hb_pos : 1 ≤ b :=
              (hq₁_p.dvd_iff_one_le_factorization hS₂_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors (by rw [hS₂_pf]; exact Finset.mem_singleton.mpr rfl))
            have hb_odd : Odd b := by
              by_contra hnot
              obtain ⟨t, ht⟩ : Even b := Nat.not_odd_iff_even.mp hnot
              have hsq : σ 1 (q₂ ^ (2 * e₂)) = (q₁ ^ t) ^ 2 := by
                change S₂ = (q₁ ^ t) ^ 2
                rw [hS₂_eq, ht, ← two_mul, mul_comm 2 t, pow_mul]
              exact no_sq_sigma_prime_pow_even_of_prime_ge_five hq₂_p hq₂_ge5 ⟨e₂, rfl⟩
                (by omega : 3 ≤ 2 * e₂ + 1) (by simpa only [show 2 * e₂ + 1 - 1 = 2 * e₂ by omega] using hsq)
            have hb_ne1 : b ≠ 1 := by
              intro hb1
              rw [hb1, pow_one] at hS₂_eq
              have hq2_le : q₂ ≤ q₂ ^ (2 * e₂) := Nat.le_self_pow (by omega) q₂
              omega
            have hb_ge3 : 3 ≤ b := by have := Nat.odd_iff.mp hb_odd; omega
            have hnl := (hT4.2.2 q₂ q₁ e₂ b hq₂_p hq₂_o hq₁_p he₂_pos hb_ge3 hS₂_eq).2.2
            have hq12_r : ((q₁ * q₂ : ℕ) : ℝ) < K (1 / 24) ^ 9 := by
              rwa [mul_comm q₁ q₂]
            have hs_lt_K9 : (P.s : ℝ) < K (1 / 24) ^ 9 :=
              lt_of_le_of_lt (by exact_mod_cast hs_le_prod) hq12_r
            have h24 := hstep24 P.s 1 (mul_one P.s).symm
              (fun r hr ↦ by simp only [Nat.primeFactors_one, Finset.notMem_empty] at hr)
            rw [he3, hg1] at h24
            have hq₀_36 : (q₀ : ℝ) ^ 36 < K (1 / 24) ^ 273 := by
              have hs_25 : ((1 ^ 3 * P.s : ℕ) : ℝ) ^ 25 < (K (1 / 24) ^ 9) ^ 25 := by
                rw [one_pow, one_mul]
                exact pow_lt_pow_left₀ hs_lt_K9 (Nat.cast_nonneg _) (by decide : 25 ≠ 0)
              have hR_bound : K (1 / 24) ^ 48 * ((1 ^ 3 * P.s : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 <
                  K (1 / 24) ^ 273 * (q₀ : ℝ) ^ 300 := by
                have h1' := mul_lt_mul_of_pos_left hs_25 (pow_pos hK24_pos 48)
                have h2' := mul_lt_mul_of_pos_right h1' (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 300)
                have hK_eq : K (1 / 24) ^ 48 * (K (1 / 24) ^ 9) ^ 25 = K (1 / 24) ^ 273 := by
                  rw [← pow_mul, ← pow_add]
                calc
                  K (1 / 24) ^ 48 * ((1 ^ 3 * P.s : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300
                    < K (1 / 24) ^ 48 * (K (1 / 24) ^ 9) ^ 25 * (q₀ : ℝ) ^ 300 := h2'
                  _ = K (1 / 24) ^ 273 * (q₀ : ℝ) ^ 300 := by rw [hK_eq]
              have hlt := lt_trans (by simpa only [(by decide : 96 * 3 + 48 = 336),
                (by decide : 50 * 3 + 150 = 300)] using h24) hR_bound
              rw [show (336 : ℕ) = 36 + 300 by decide, pow_add] at hlt
              exact lt_of_mul_lt_mul_right hlt (pow_nonneg (Nat.cast_nonneg _) _)
            have hrad_pow36 : ((radical P.index : ℕ) : ℝ) ^ 36 < ((M₀ ^ 17 : ℕ) : ℝ) ^ 36 := by
              have hrad_mul : (radical P.index : ℝ) = ((q₁ * q₂ : ℕ) : ℝ) * (q₀ : ℝ) := by
                rw [hrad_eq, Nat.cast_mul]
              have h1' : ((q₁ * q₂ : ℕ) : ℝ) ^ 36 * (q₀ : ℝ) ^ 36 <
                  (K (1 / 24) ^ 9) ^ 36 * K (1 / 24) ^ 273 :=
                mul_lt_mul'' (pow_lt_pow_left₀ hq12_r (Nat.cast_nonneg _) (by decide : 36 ≠ 0))
                  hq₀_36 (by positivity) (by positivity)
              have hK597 : (K (1 / 24) ^ 9) ^ 36 * K (1 / 24) ^ 273 = K (1 / 24) ^ 597 := by
                rw [← pow_mul, ← pow_add]
              have h2' : K (1 / 24) ^ 597 < ((M₀ ^ 17 : ℕ) : ℝ) ^ 36 := by
                have hM597 := pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 597 ≠ 0)
                have hM_le : (M₀ : ℝ) ^ 597 ≤ ((M₀ ^ 17 : ℕ) : ℝ) ^ 36 := by
                  rw [Nat.cast_pow, ← pow_mul]
                  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 597 ≤ 17 * 36)
                exact lt_of_lt_of_le hM597 hM_le
              rw [hrad_mul, mul_pow]
              rw [← hK597] at h2'
              exact lt_trans h1' h2'
            have hrad_lt_17 : radical P.index < M₀ ^ 17 :=
              Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 36 (by positivity) hrad_pow36)
            exact ⟨fun _ ↦ ⟨hrad_lt_17, fun he4 ↦ by omega⟩,
              lt_of_lt_of_le hrad_lt_17 (Nat.le_mul_of_pos_left _ (by positivity))⟩
        · have hg7 : g = 7 := by omega
          have hq₀_ne7 : q₀ ≠ 7 := fun h7 ↦ by
            change Nat.Coprime g q₀ at hcop_g_q₀
            rw [hg7, h7] at hcop_g_q₀
            exact absurd hcop_g_q₀ (by decide)
          have h7_mem : 7 ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by norm_num, hg7 ▸ hg_dvd_d, hd_pos.ne'⟩
          have h7_pair : 7 = q₁ ∨ 7 = q₂ := by
            rw [hpf_d, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h7_mem
            rcases h7_mem with rfl | rfl | h7
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd h7 hq₀_ne7.symm
          have hq₀_ndvd_8 : ¬ (q₀ ∣ g + 1) := by
            rw [hg7]
            intro hd8
            have hle8 := Nat.le_of_dvd (by decide : 0 < 7 + 1) hd8
            have := Nat.odd_iff.mp hq₀_o
            omega
          have hq₀_ndvd_s : ¬ (q₀ ∣ P.s) := (hndvd_sv hq₀_ndvd_8).1
          set s₂ := Nat.gcd P.s 7
          set s₁ := P.s / s₂
          obtain ⟨hs_eq, hs₂_sub, hs₁_sub, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := 7)
          have hs₁_lt_q0 : s₁ < q₀ := by
            have hs₁_sub' : s₁.primeFactors ⊆ {q₁, q₂} \ {7} := by
              intro r hr
              have hmem := hs₁_sub hr
              rw [Finset.mem_sdiff, hpf_d, (by norm_num : Nat.Prime 7).primeFactors] at hmem
              rcases hmem with ⟨h1, h2⟩
              have hr_s1 : r ∣ s₁ := Nat.dvd_of_mem_primeFactors hr
              have hr_s : r ∣ P.s := dvd_trans hr_s1 ⟨s₂, by rw [hs_eq]⟩
              have hr_ne_q0 : r ≠ q₀ := fun heq ↦ hq₀_ndvd_s (heq ▸ hr_s)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rw [Finset.mem_sdiff, Finset.mem_singleton]
              refine ⟨?_, h2⟩
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases h1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd rfl hr_ne_q0
            rcases h7_pair with h71 | h72
            · have hs₁_sub2 : s₁.primeFactors ⊆ {q₂} := by
                intro r hr
                have hm := hs₁_sub' hr
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton,
                  ← h71] at hm
                rcases hm with ⟨rfl | rfl, hne⟩
                · exact absurd rfl hne
                · exact Finset.mem_singleton.mpr rfl
              have hle : s₁ ≤ q₂ := by
                have hp : ∏ r ∈ s₁.primeFactors, r ≤ ∏ r ∈ ({q₂} : Finset ℕ), r :=
                  Finset.prod_le_prod_of_subset_of_one_le hs₁_sub2 fun r hr _ ↦ by
                    rw [Finset.mem_singleton.mp hr]; exact hq₂_p.one_le
                rwa [← hs₁_eq, Finset.prod_singleton] at hp
              exact lt_of_le_of_lt hle hq₂₀
            · have hs₁_sub1 : s₁.primeFactors ⊆ {q₁} := by
                intro r hr
                have hm := hs₁_sub' hr
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton,
                  ← h72] at hm
                rcases hm with ⟨rfl | rfl, hne⟩
                · exact Finset.mem_singleton.mpr rfl
                · exact absurd rfl hne
              have hle : s₁ ≤ q₁ := by
                have hp : ∏ r ∈ s₁.primeFactors, r ≤ ∏ r ∈ ({q₁} : Finset ℕ), r :=
                  Finset.prod_le_prod_of_subset_of_one_le hs₁_sub1 fun r hr _ ↦ by
                    rw [Finset.mem_singleton.mp hr]; exact hq₁_p.one_le
                rwa [← hs₁_eq, Finset.prod_singleton] at hp
              exact lt_of_le_of_lt hle (lt_trans hq₁₂ hq₂₀)
          have hs₂_dvd : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
            intro r hr
            have hr7 : r ∣ g := hg7.symm ▸ hs₂_sub r hr
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr7 q₀) (q₀ - 1)) P.v
          have h24 := hstep24 s₁ s₂ hs_eq hs₂_dvd
          rw [he3] at h24
          have hq₀_11 : (q₀ : ℝ) ^ 11 < (7 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48 := by
            have hg3s₁_lt : ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 < (7 : ℝ) ^ 75 * (q₀ : ℝ) ^ 25 := by
              have h1' : ((g ^ 3 * s₁ : ℕ) : ℝ) < (7 : ℝ) ^ 3 * (q₀ : ℝ) := by
                rw [hg7]; exact_mod_cast Nat.mul_lt_mul_of_pos_left hs₁_lt_q0 (by decide : 0 < 7 ^ 3)
              have h2' := pow_lt_pow_left₀ h1' (Nat.cast_nonneg _) (by decide : 25 ≠ 0)
              rw [mul_pow, ← pow_mul] at h2'
              simpa only [show (3 : ℕ) * 25 = 75 by decide] using h2'
            have hR_bound : K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300 <
                (7 : ℝ) ^ 75 * K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by
              have h1' := mul_lt_mul_of_pos_left hg3s₁_lt (pow_pos hK24_pos 48)
              have h2' := mul_lt_mul_of_pos_right h1' (pow_pos (Nat.cast_pos.mpr hq₀_p.pos) 300)
              calc
                K (1 / 24) ^ 48 * ((g ^ 3 * s₁ : ℕ) : ℝ) ^ 25 * (q₀ : ℝ) ^ 300
                  < K (1 / 24) ^ 48 * ((7 : ℝ) ^ 75 * (q₀ : ℝ) ^ 25) * (q₀ : ℝ) ^ 300 := h2'
                _ = (7 : ℝ) ^ 75 * K (1 / 24) ^ 48 * ((q₀ : ℝ) ^ 25 * (q₀ : ℝ) ^ 300) := by ring
                _ = (7 : ℝ) ^ 75 * K (1 / 24) ^ 48 * (q₀ : ℝ) ^ 325 := by rw [← pow_add]
            have hlt := lt_trans (by simpa only [(by decide : 96 * 3 + 48 = 336),
              (by decide : 50 * 3 + 150 = 300)] using h24) hR_bound
            rw [show (336 : ℕ) = 11 + 325 by decide, pow_add] at hlt
            have hq11_K := lt_of_mul_lt_mul_right hlt (pow_nonneg (Nat.cast_nonneg _) _)
            have hK48_lt : K (1 / 24) ^ 48 < (M₀ : ℝ) ^ 48 :=
              pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0)
            exact lt_trans hq11_K (mul_lt_mul_of_pos_left hK48_lt (by positivity))
          have hrad_pow11 : ((radical P.index : ℕ) : ℝ) ^ 11 <
              ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
            have hrad_r : (radical P.index : ℝ) < (q₀ : ℝ) ^ 3 := by exact_mod_cast hrad_lt_q03
            have h1' : (radical P.index : ℝ) ^ 11 < ((q₀ : ℝ) ^ 11) ^ 3 := by
              have h' := pow_lt_pow_left₀ hrad_r (Nat.cast_nonneg _) (by decide : 11 ≠ 0)
              rwa [← pow_mul, mul_comm 3 11, pow_mul] at h'
            have h2' : ((q₀ : ℝ) ^ 11) ^ 3 < ((7 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48) ^ 3 :=
              pow_lt_pow_left₀ hq₀_11 (pow_nonneg (Nat.cast_nonneg _) _) (by decide : 3 ≠ 0)
            have h3' : ((7 : ℝ) ^ 75 * (M₀ : ℝ) ^ 48) ^ 3 ≤ ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 11 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
                mul_pow, ← pow_mul, ← pow_mul]
              have h7_le_9 : (7 : ℝ) ^ (75 * 3) ≤ (9 : ℝ) ^ (21 * 11) := by
                have h7_9 : (7 : ℝ) ^ (75 * 3) ≤ (9 : ℝ) ^ (75 * 3) :=
                  pow_le_pow_left₀ (by norm_num) (by norm_num) _
                exact le_trans h7_9 (pow_le_pow_right₀ (by norm_num) (by decide : 75 * 3 ≤ 21 * 11))
              exact mul_le_mul h7_le_9
                (pow_le_pow_right₀ (Nat.one_le_cast.mpr hM₀_ge1) (by decide : 48 * 3 ≤ 17 * 11))
                (by positivity) (by positivity)
            exact lt_trans h1' (lt_of_lt_of_le h2' h3')
          have hrad_gen : radical P.index < 9 ^ 21 * M₀ ^ 17 :=
            Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (by positivity) hrad_pow11)
          exact ⟨fun hg1' ↦ absurd hg1' hg1, hrad_gen⟩
    have hp_lt_m : P.p < P.m :=
      (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mpr (by omega)
    have hrad_le_R : radical P.index ≤ 9 ^ 21 * M₀ ^ 17 := le_of_lt hrad_bounds.2
    have hR_ge1 : 1 ≤ 9 ^ 21 * M₀ ^ 17 := Nat.mul_pos (by positivity) (pow_pos hM₀_ge1 17)
    have hB₀' : K (1 / 6) ^ 6 * (max ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) 1) ^ 7 < (B₀ : ℝ) := by
      have hmax1 : max ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) 1 = ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast hR_ge1)
      rw [hmax1]
      exact hB₀
    have hn_lt_B₀ := n_lt_of_alpha_one_radical_bound_lc3 K hABC hodd hperf P hα1 hp_lt_m
      hrad_le_R hB₀_ge1 hB₀'
    exact ⟨hrad_bounds.2, lt_of_lt_of_le hn_lt_B₀ hB, hrad_bounds.1⟩
  · intro k hk N_k E_k n hodd hperf P hα1 hωk q₀ hq₀ hp_dvd hmax hg_dvd hk4
    set e₀ : ℕ := P.m.factorization q₀
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq₀_p,
        (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1,
        (index_pos_lc3 P).ne'⟩
    set s₂ := Nat.gcd P.s q₀
    set s₁ := P.s / s₂
    obtain ⟨hs_eq, hs₂_sub, hs₁_sub, hs₁_eq⟩ := s_div_gcd_le_prod_erase_lc3 P (M := q₀)
    have hs₁_sub_erase : s₁.primeFactors ⊆ P.index.primeFactors.erase q₀ := by
      intro r hr
      have hmem := hs₁_sub hr
      rw [Finset.mem_sdiff, hq₀_p.primeFactors, Finset.mem_singleton] at hmem
      exact Finset.mem_erase.mpr ⟨hmem.2, hmem.1⟩
    have hs₁_le_pow : s₁ ≤ q₀ ^ (k - 1) := by
      have hcard_erase : (P.index.primeFactors.erase q₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem hq₀_mem_d]
        unfold omega at hωk
        omega
      have hp1 : s₁ ≤ ∏ r ∈ P.index.primeFactors.erase q₀, r := by
        have hp := Finset.prod_le_prod_of_subset_of_one_le hs₁_sub_erase fun r hr _ ↦
          (Nat.prime_of_mem_primeFactors (Finset.erase_subset _ _ hr)).one_le
        rwa [← hs₁_eq] at hp
      have hp2 : ∏ r ∈ P.index.primeFactors.erase q₀, r ≤
          ∏ _r ∈ P.index.primeFactors.erase q₀, q₀ :=
        Finset.prod_le_prod fun r hr ↦ hmax r (Finset.erase_subset _ _ hr)
      rw [Finset.prod_const, hcard_erase] at hp2
      exact le_trans hp1 hp2
    have hs₂_dvd : ∀ r ∈ s₂.primeFactors, r ∣ q₀ * g * (q₀ - 1) * P.v := by
      intro r hr
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hs₂_sub r hr) g)
        (q₀ - 1)) P.v
    have hg_le : g ≤ (2 * e₀ + 1) * q₀ ^ 0 := by
      rw [pow_zero, mul_one]
      exact Nat.le_of_dvd (by omega) hg_dvd
    have hE_le : (3 * 0 + (k - 1) + 6) / 2 ≤ e₀ := by omega
    have hmaster := hT4.2.1 n hodd hperf P hα1 q₀ hq₀ hp_dvd s₁ s₂ 0 (k - 1) hs_eq hs₂_dvd
      hs₁_le_pow hg_le hE_le
    have hm_eq : 3 * 0 + (k - 1) = k - 1 := by ring
    have hN_eq : 2 * (3 * 0 + (k - 1)) + 12 = N_k := by dsimp only [N_k]; omega
    have hE_eq : (3 * 0 + (k - 1) + 6) / 2 = E_k := by dsimp only [E_k]; omega
    rw [hN_eq, hE_eq] at hmaster
    have hq₀_lt := hmaster.1
    have hrad_le_pow : (radical P.index : ℝ) ≤ (q₀ : ℝ) ^ k := by
      have hrad_nat : radical P.index ≤ q₀ ^ k := by
        unfold radical
        have hp : ∏ q ∈ P.index.primeFactors, q ≤ ∏ _q ∈ P.index.primeFactors, q₀ :=
          Finset.prod_le_prod fun q hq ↦ hmax q hq
        rwa [Finset.prod_const, show P.index.primeFactors.card = k from hωk] at hp
      exact_mod_cast hrad_nat
    have hrad_lt : (radical P.index : ℝ) <
        (K (1 / (N_k : ℝ)) ^ (2 * N_k) * ((2 * E_k + 1 : ℕ) : ℝ) ^ (3 * (N_k + 1))) ^ k :=
      lt_of_le_of_lt hrad_le_pow (pow_lt_pow_left₀ hq₀_lt (Nat.cast_nonneg _) (by omega))
    refine ⟨hq₀_lt, hrad_lt, fun hg1 ↦ ?_⟩
    have hq₀_lt1 := hmaster.2 hg1 rfl
    rw [show 2 * (k - 1) + 12 = N_k by dsimp only [N_k]; omega,
      show 4 * (k - 1) + 24 = 2 * N_k by dsimp only [N_k]; omega] at hq₀_lt1
    have hpow := pow_lt_pow_left₀ hq₀_lt1 (Nat.cast_nonneg _) (by omega : k ≠ 0)
    rw [← pow_mul, show 2 * N_k * k = 2 * k * N_k by ring] at hpow
    exact lt_of_le_of_lt hrad_le_pow hpow

/-! ### Pass 2b — 4-variant finiteness (`T6`), anti-`IMP-12` reduction (`T7`) & anti-*spoof* filter (`T8`) -/

private theorem exists_effective_abc_of_abc_lc3 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-- **[Block 3 — Thm 6]** 4-variant finiteness (`EffectiveABC`, `ABC`, `NTermABC`, and
`BakerExplicitABC`) of the entire union `CapturedT9` (captured stratum `IsLockCOmegaThreeCaptured`,
parametric closure `ω(d) = k` whenever `k + 4 ≤ 2 * e₀`, regime `α = 1 ∧ 3 ≤ e₀ ∧ g * P.s ≤ M`,
and regime `5 ≤ P.α ∧ ω(d) ≤ K_d` coupled with Nielsen). -/
theorem lock_c_omega_ge_three_captured_finite_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (K_d S M : ℕ) :
    let CapturedT9 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∃ q₀ : ℕ, IsLockCOmegaThreeCaptured P q₀) ∨
        (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 ∧
            (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
            omega P.index + 4 ≤ 2 * P.m.factorization q₀) ∨
        (P.α = 1 ∧ omega P.index ≤ K_d ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧ eulerGeneratorCofactor P q₀ * P.s ≤ M) ∨
        (5 ≤ P.α ∧ omega P.index ≤ K_d ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
            (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
              ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
               (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                  s₁ ≤ S) ∨
               (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                  (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                  s₂ ≤ S)))))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedT9.Finite) ∧
    (ABCConjectureStmt → CapturedT9.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedT9.Finite) ∧
    (BakerExplicitABCStmt → CapturedT9.Finite) := by
  intro CapturedT9
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedT9.Finite := by
    intro K hABC
    have hT5 := alpha_one_omega_three_and_parametric_k_effective_abc_bounds K hABC
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
    obtain ⟨B₀, hB₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7)
    set B₁ : ℕ := (B₀ ^ B₀) ^ 12
    set f : ℕ → ℕ := fun k ↦
      Nat.ceil ((K (1 / ((2 * k + 10 : ℕ) : ℝ)) ^ (2 * (2 * k + 10)) *
        ((2 * ((k + 5) / 2) + 1 : ℕ) : ℝ) ^ (3 * (2 * k + 10 + 1))) ^ k)
    set R_max : ℕ := (Finset.Icc 2 K_d).sup f
    obtain ⟨B₂, hB₂⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_max
    set V : ℕ := Nat.ceil (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39)
    set B₃ : ℕ := 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))
    set X_s : ℕ := Nat.ceil
      (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b))
    set X_S : ℕ := Nat.ceil ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
    set B₄ : ℕ := max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s))) (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))
    set B : ℕ := max (max B₁ B₂) (max B₃ B₄)
    refine (Set.finite_lt_nat B).subset ?_
    rintro n ⟨hodd, hperf, P, hcases⟩
    rcases hcases with ⟨q₀, hcap⟩ |
      ⟨hα1, hω_ge2, hω_le, q₀, hq₀, hp_dvd, hg_dvd, hmax, hk4⟩ |
      ⟨hα1, hω_le, q₀, hq₀, hp_dvd, he₀_ge3, hgs_le⟩ |
      ⟨hα5, hω_le, h5cases⟩
    · have hn1 : n < B₁ := (hT5.1 M₀ B₀ B₁ hM₀ hB₀ (le_refl B₁) n hodd hperf P q₀ hcap).2.1
      exact lt_of_lt_of_le hn1 (le_trans (le_max_left B₁ B₂) (le_max_left _ _))
    · have hrad_lt := (hT5.2 (omega P.index) hω_ge2 n hodd hperf P hα1 rfl q₀ hq₀ hp_dvd
        hmax hg_dvd hk4).2.1
      have hrad_le_f : radical P.index ≤ f (omega P.index) := by
        have hceil : (radical P.index : ℝ) < (f (omega P.index) : ℝ) := by
          dsimp only [f]
          exact lt_of_lt_of_le hrad_lt (Nat.le_ceil _)
        exact le_of_lt (Nat.cast_lt.mp hceil)
      have hmem : omega P.index ∈ Finset.Icc 2 K_d := Finset.mem_Icc.mpr ⟨hω_ge2, hω_le⟩
      have hrad_le_R : radical P.index ≤ R_max :=
        le_trans hrad_le_f (Finset.le_sup (f := f) hmem)
      have hn2 : n < B₂ := hB₂ n hodd hperf P hrad_le_R
      exact lt_of_lt_of_le hn2 (le_trans (le_max_right B₁ B₂) (le_max_left _ _))
    · have hV_le : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ) := Nat.le_ceil _
      have hn3 : n < B₃ :=
        ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).2.2 K hABC).2.2
          K_d M V hα1 hω_le hV_le q₀ hq₀ hp_dvd he₀_ge3 hgs_le |>.2
      exact lt_of_lt_of_le hn3 (le_trans (le_max_left B₃ B₄) (le_max_right _ _))
    · have hT1 := ((nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).2.2 K hABC)
      rcases h5cases with hs_le | hB_half
      · have hXs_le : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤
            (X_s : ℝ) := Nat.le_ceil _
        have hn4 : n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)) :=
          (hT1.1 a b K_d X_s hα5 hb_pos hab hω_le hXs_le hs_le).2
        exact lt_of_lt_of_le hn4 (le_trans (le_max_left _ _) (le_trans (le_max_right B₃ B₄)
          (le_max_right _ _)))
      · have hXS_le : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) :=
          Nat.le_ceil _
        have hn4 : n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)) :=
          (hT1.2.1 K_d S X_S hα5 hω_le hXS_le hB_half).2
        exact lt_of_lt_of_le hn4 (le_trans (le_max_right _ _) (le_trans (le_max_right B₃ B₄)
          (le_max_right _ _)))
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ ?_, fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_lc3 hABC
    exact heff K hEff
  · exact heff (K 3) (effective_abc_of_nterm_abc K hNT)
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Block 4 — Thm 7 (Effective anti-`IMP-12` reduction)]** Completely reduces both
residual regimes `5 ≤ P.α ∧ P.p ^ P.α < P.m` and `P.α = 1 ∧ 3 ≤ omega P.index` to a **single**
finite bound `GoalNoOddPerfectBelowStmt B` and the three strictly tightened residual locks
`hResC_alpha_ge5_tight`, `hResC_omega_ge3_g1_tight`, and `hResC_omega_ge3_g_gt1_tight`. -/
theorem close_lock_c_residual_strata_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ B₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_w3 : (B₀ ^ B₀) ^ 12 ≤ B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
          (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
            (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
              (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
            (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
              S < s₁) ∧
            (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ((5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) → n < B) ∧
    (GoalNoOddPerfectBelowStmt B →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ((5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) → False) := by
  have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ((5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) → n < B := by
    intro n hodd hperf P hcond
    by_cases hrad : radical P.index ≤ R
    · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact lt_of_le_of_lt hle hB_rad
    · have hrad_gt : R < radical P.index := by omega
      have hn17 : 10 ^ 17 ≤ n := by
        by_contra hlt
        exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
      have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
      have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
      have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
      rcases hcond with ⟨hα5, hp_lt⟩ | ⟨hα1, hω3⟩
      · have hd_ge : 1575289 ≤ P.index := (hT1.2.1 hα5 hp_lt).2
        by_cases hKd : omega P.index ≤ K_d
        · by_cases hs : P.s ^ b ≤ (P.p ^ P.α) ^ a
          · have hn_lt := (hT1.2.2 K hABC |>.1 a b K_d X_s hα5 hb_pos hab hKd hXs hs).2
            exact lt_of_lt_of_le hn_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB_niel))
          · by_cases hhalf :
                (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
                (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                  σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
                (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
                  ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                      (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                   (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                      (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                      s₁ ≤ S) ∨
                   (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                      (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                      s₂ ≤ S)))
            · have hn_lt := (hT1.2.2 K hABC |>.2.1 K_d S X_S hα5 hKd hXS hhalf).2
              exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _)
                (le_trans (le_max_left _ _) hB_niel))
            · exfalso
              refine hResC_alpha_ge5_tight n hodd hperf P hα5 hp_lt hrad_gt hn17 hω6 hm_ge hd_ge
                (Or.inr ⟨by omega, ?_, ?_, ?_⟩)
              · intro sB y hsB hy hB_eq
                by_contra hle
                exact hhalf (Or.inl ⟨sB, y, hsB, hy, hB_eq, by omega⟩)
              · intro hα9 sA x hsA hx hA_eq
                by_contra hle
                exact hhalf (Or.inr (Or.inl ⟨hα9, sA, x, hsA, hx, hA_eq, by omega⟩))
              · intro hα17 hk3
                refine ⟨?_, ?_, ?_⟩
                · intro s₀ y₀ hs₀ hy₀ h0_eq
                  by_contra hle
                  exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inl ⟨s₀, y₀, hs₀, hy₀, h0_eq, by omega⟩⟩))
                · intro s₁ z₁ hs₁ hz₁ h1_eq
                  by_contra hle
                  exact hhalf (Or.inr (Or.inr ⟨hα17, hk3,
                    Or.inr (Or.inl ⟨s₁, z₁, hs₁, hz₁, h1_eq, by omega⟩)⟩))
                · intro s₂ z₂ hs₂ hz₂ h2_eq
                  by_contra hle
                  exact hhalf (Or.inr (Or.inr ⟨hα17, hk3,
                    Or.inr (Or.inr ⟨s₂, z₂, hs₂, hz₂, h2_eq, by omega⟩)⟩))
        · exfalso
          exact hResC_alpha_ge5_tight n hodd hperf P hα5 hp_lt hrad_gt hn17 hω6 hm_ge hd_ge
            (Or.inl (by omega))
      · have hp_lt : P.p < P.m :=
          (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mpr (by omega)
        obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
        have hT2 := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
          n hodd hperf P hα1 q₀ hq₀ hp_dvd
        dsimp only at hT2
        have hT3 := alpha_one_cofactor_lte_decomposition_and_small_rigidity
          n hodd hperf P hα1 q₀ hq₀ hp_dvd
        dsimp only at hT3
        have hT5 := alpha_one_omega_three_and_parametric_k_effective_abc_bounds K hABC
        by_cases hcap : IsLockCOmegaThreeCaptured P q₀
        · exact (hT5.1 M₀ B₀ B hM₀ hB₀ hB_w3 n hodd hperf P q₀ hcap).2.1
        · by_cases hsm : omega P.index ≤ K_d ∧ 3 ≤ P.m.factorization q₀ ∧
              eulerGeneratorCofactor P q₀ * P.s ≤ M
          · have hn_lt := (hT1.2.2 K hABC |>.2.2 K_d M V hα1 hsm.1 hV q₀ hq₀ hp_dvd
              hsm.2.1 hsm.2.2).2
            exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) hB_niel)
          · exfalso
            have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
              (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
            have h345 : 345 ≤ radical P.index := (hT2.2.2.2.2.2.1 hω3).1
            have hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀ := hT2.1.2.2.1
            have hd_univ : 10989227 ≤ P.index := hT2.1.2.2.2.2.1
            have he1_T2 : P.m.factorization q₀ = 1 →
                49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index := fun he1 ↦
              ⟨(hT2.2.2.2.1 he1).1, (hT2.2.2.2.1 he1).2.2.1⟩
            have he2_T2 : P.m.factorization q₀ = 2 →
                9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index := fun he2 ↦
              ⟨(hT2.2.2.2.2.1 he2).1, (hT2.2.2.2.2.1 he2).2.2.1⟩
            by_cases hg1 : eulerGeneratorCofactor P q₀ = 1
            · refine hResC_omega_ge3_g1_tight n hodd hperf P hα1 hp_lt hrad_gt hω3 h345
                hn17 hω6 hm_ge q₀ hq₀ hp_dvd hg1 hm₀_3315 hd_univ he1_T2 he2_T2 hcap ?_
              intro hKd he3
              by_contra hle
              exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩
            · have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
              refine hResC_omega_ge3_g_gt1_tight n hodd hperf P hα1 hp_lt hrad_gt hω3 h345
                hn17 hω6 hm_ge q₀ hq₀ hp_dvd hg_gt1 hm₀_3315 (hT2.2.2.1 hg_gt1).1 ?_ ?_ ?_ ?_ hcap ?_
              · intro he1
                have h1 := hT2.2.2.2.1 he1
                have hobs := hT3.2.1 he1
                exact ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2⟩
              · intro he2
                have h2 := hT2.2.2.2.2.1 he2
                exact ⟨h2.1, h2.2.2.2 hg_gt1⟩
              · intro hg3
                have h3 := hT3.2.2.2.1 hg3
                exact ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
              · intro hg5
                have h5 := hT3.2.2.2.2 hg5
                exact ⟨h5.1, h5.2.1, h5.2.2.2.1⟩
              · intro hKd he3
                by_contra hle
                exact hsm ⟨hKd, he3, by omega⟩
  refine ⟨hbound, fun hBelow n hodd hperf P hcond ↦ ?_⟩
  exact hBelow n (hbound n hodd hperf P hcond) hodd hperf

/-- **[Block 4 — Thm 8 (Anti-*spoof* filter & LTE witnesses, 100% `ℕ`)]** Symbolically certifies
on `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`) the anti-*spoof* separation
(`rad(819) = 273 < 345`, `3003 < 3315`, `819 < 10989227`), the two LTE counterexamples
`(11, 10, 7)` and `(37, 10, 7)`, the rigidity witnesses `g ∈ {3, 5}` vs. `g ∈ {7, 13}`, as well as
the strict condition `5 ≤ x₀` of `cube_linear_le_lc3`. -/
theorem descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ omega 819 = 3 ∧ radical 819 = 273 ∧ 273 < 345 ∧
      3003 < 3315 ∧ 819 < 10989227 ∧
      σ 1 (7 ^ 2) = 3 * 19 ∧ σ 1 (13 ^ 2) = 3 * 61) ∧
    (11 % 7 = 4 ∧ 7 ∣ 21 ∧ (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) ∧ ¬ ((7 ^ 2 : ℕ) ∣ 21) ∧
      37 % 7 = 2 ∧ (7 ^ 2 : ℕ) ∣ σ 1 (37 ^ 20)) ∧
    ((Nat.Prime 13 ∧ Nat.Prime 61 ∧ 13 % 12 = 1 ∧ 61 % 12 = 1 ∧ σ 1 (13 ^ 2) = 3 * 61) ∧
      (Nat.Prime 11 ∧ Nat.Prime 3221 ∧ 11 % 5 = 1 ∧ 3221 % 20 = 1 ∧ σ 1 (11 ^ 4) = 5 * 3221) ∧
      (Nat.Prime 53 ∧ Nat.Prime 409 ∧ 53 % 7 = 4 ∧ 409 % 4 = 1 ∧ σ 1 (53 ^ 2) = 7 * 409) ∧
      (Nat.Prime 757 ∧ 3 % 13 = 3 ∧ σ 1 (3 ^ 8) = 13 * 757) ∧
      3 ^ 3 * 3 ^ 1 < (3 + 2 * 1) ^ 3) := by
  have htight := descartesSpoof_lock_c_strata_tight_filter
  have hnot_perf := descartesSpoof_true_radical_eq_and_not_perfect.2
  have hrad819 : radical 819 = 273 := by
    unfold radical
    have hpf : (819 : ℕ).primeFactors = {3, 7, 13} := by
      rw [show (819 : ℕ) = 3 ^ 2 * (7 * 13) by decide,
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_prime_pow (by decide) (by norm_num),
        Nat.primeFactors_mul (by decide) (by decide),
        (by norm_num : Nat.Prime 7).primeFactors,
        (by norm_num : Nat.Prime 13).primeFactors]
      decide
    rw [hpf]
    decide
  have hσ7 : σ 1 (7 ^ 2) = 3 * 19 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  have hσ13 : σ 1 (13 ^ 2) = 3 * 61 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num [Finset.sum_range_succ]
  have hpow49_11 : (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 11) 20
    have hmod : 11 ^ 21 % 49 = 1 := by
      have hpow : 11 ^ 21 = (11 ^ 3) ^ 7 := by ring
      rw [hpow, Nat.pow_mod]
      norm_num
    have hdvd49 : 49 ∣ 10 * σ 1 (11 ^ 20) := by
      have hsub : 11 ^ 21 - 1 = 10 * σ 1 (11 ^ 20) := by omega
      rw [← hsub]
      omega
    have hcop : Nat.Coprime 49 10 := by norm_num
    simpa only [show (7 ^ 2 : ℕ) = 49 by decide] using hcop.dvd_of_dvd_mul_left hdvd49
  have hpow49_37 : (7 ^ 2 : ℕ) ∣ σ 1 (37 ^ 20) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 37) 20
    have hmod : 37 ^ 21 % 49 = 1 := by
      have hpow : 37 ^ 21 = (37 ^ 3) ^ 7 := by ring
      rw [hpow, Nat.pow_mod]
      norm_num
    have hdvd49 : 49 ∣ 36 * σ 1 (37 ^ 20) := by
      have hsub : 37 ^ 21 - 1 = 36 * σ 1 (37 ^ 20) := by omega
      rw [← hsub]
      omega
    have hcop : Nat.Coprime 49 36 := by norm_num
    simpa only [show (7 ^ 2 : ℕ) = 49 by decide] using hcop.dvd_of_dvd_mul_left hdvd49
  have hσ11 : σ 1 (11 ^ 4) = 5 * 3221 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num [Finset.sum_range_succ]
  have hσ53 : σ 1 (53 ^ 2) = 7 * 409 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num [Finset.sum_range_succ]
  have hσ3_8 : σ 1 (3 ^ 8) = 13 * 757 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  exact ⟨⟨htight.1, htight.2.2.2.2.2.1, hnot_perf, by norm_num⟩,
    ⟨by decide, htight.2.2.2.2.1.1, hrad819, by decide, by decide, by decide, hσ7, hσ13⟩,
    ⟨by decide, by decide, hpow49_11, by decide, by decide, hpow49_37⟩,
    ⟨⟨by norm_num, by norm_num, by decide, by decide, hσ13⟩,
      ⟨by norm_num, by norm_num, by decide, by decide, hσ11⟩,
      ⟨by norm_num, by norm_num, by decide, by decide, hσ53⟩,
      ⟨by norm_num, by decide, hσ3_8⟩,
      by norm_num⟩⟩

end Strategy.Proofs
