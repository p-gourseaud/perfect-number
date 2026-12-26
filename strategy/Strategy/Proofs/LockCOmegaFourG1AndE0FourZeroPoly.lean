module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockCAlphaOneStrata
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaFourZeroPolyHirzebruch
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.LockCZeroPolyDeepClosure
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C (`ω(d) = 4, g = 1`) Master Zero-`Poly` Closure & Shared `191 x₄ ≤ 96(x₁ + x₂ + x₃)` Collapse

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global instances [`IMP-06`], strictly anti-`IMP-12`, zero warnings):

1. **`gb_g1_elim_q0`** (`EffectiveABC` ALONE): universal Granville–Belyi `g = 1` elimination
   proving `¬ (q₀ ∣ P.s)` and `(q₀ : ℝ) ^ (2 * e₀ - 2 - 2 * δ) < 4 * C ^ 2 * P.s` and
   `< 4 * C ^ 2 * (radical P.index / q₀)` for all `e₀ ≥ 2, δ > 0`.
2. **`lock_c_parametric_k_qmax_g1_k_add_two_of_effective_abc`** (`EffectiveABC` ALONE):
   all-`k` (`k ≥ 2`) `g = 1` upgrade **`3k → k + 2`** at `q₀ = q_max` (at `k = 4`, closes ALL
   `q₀ = q₄, e₀ ≥ 3` under `EffectiveABC` ALONE).
3. **`lock_c_omega_four_g1_q3_e3_ge3_closed_of_effective_abc`** &
   **`lock_c_omega_four_g1_q3_e3_two_e2_ge4_closed_of_effective_abc`** (`EffectiveABC` ALONE):
   100% closure of `ω(d) = 4, g = 1, q₀ = q₃` for all `3 ≤ e₃` and for `(e₃ = 2, 4 ≤ e₂)`.
4. **`lock_c_omega_four_g1_qmax_e0_two_collapse_of_effective_abc`** (`EffectiveABC` ALONE) &
   **`lock_c_omega_four_qmax_e0_four_all_g_collapse_zero_poly`** (`EffectiveABC + hTV`):
   shared `191 x₄ ≤ 96(x₁ + x₂ + x₃)` collapse (`N = 96`, 6 LP subcases + Nielsen) forcing
   `e₂ = 1 ∧ e₃ = 1 ∧ 4 ≤ e₁`, plus (for `g = 1, e₀ = 2`) `q₂ ∣ P.s ∧ q₃ ∣ P.s` and exact index
   valuations `v_{q₂}(d) = 1, v_{q₃}(d) = 1, v_{q₄}(d) = 4`.
5. **`lock_c_omega_four_all_g_q1_e3_two_e2_ge3_closed_of_effective_abc`** &
   **`lock_c_omega_four_g1_q2_e3_two_e2_ge3_closed_of_effective_abc`** (`EffectiveABC` ALONE):
   100% closure of `e₃ = 2, 3 ≤ e₂` for `q₀ = q₁` (ALL `g ≥ 1`) and `q₀ = q₂` (`g = 1`).
6. **`lock_c_omega_four_g1_master_synthesis`**: clean capstone bundling all `ω(d) = 4, g = 1`
   closures under `EffectiveABC` ALONE (zero `hTV`, zero `Poly`, zero `JRB`).
7. **`descartes_and_voight_omega4_g1_e0_four_filter`**: anti-spoof (`descartesSpoof`, Voight `-127`)
   and exact pure-`ℕ` margin certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, `g = 1` Structure, `abc` & Ordered 4-Variable LP Helpers (`_lc4g1`) -/

private theorem m_pos_lc4g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc4g1 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_lc4g1 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_ge3_of_mem_m_lc4g1 {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqn : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide : 2 ≠ 0)) _
  have hqo : Odd q := odd_of_dvd_odd_lc4g1 hodd hqn
  have := hqp.two_le
  have := Nat.odd_iff.mp hqo
  omega

private theorem radical_pos_lc4g1 (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc4g1 {a M : ℕ} (hM : 0 < M)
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

private theorem squarefree_le_of_prime_dvd_lc4g1 {s M : ℕ} (hs_pos : 0 < s) (hsq : Squarefree s)
    (hM : 0 < M) (h : ∀ r, r.Prime → r ∣ s → r ∣ M) : s ≤ M := by
  have hrad_eq : s = radical s := by
    refine Nat.dvd_antisymm ?_ (by unfold radical; exact Nat.prod_primeFactors_dvd s)
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_pos.ne']
    refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
    have hle : s.factorization r ≤ 1 := by
      by_contra h2
      exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (hsq r (by
        rw [← sq]
        exact (Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hs_pos.ne' |>.mpr (by omega)))
    simpa only [pow_one] using pow_dvd_pow r hle
  rw [hrad_eq]
  exact radical_le_of_prime_dvd_lc4g1 hM h

private theorem prime_mem_m_of_mem_index_lc4g1 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc4g1 P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc4g1 P).ne').mp hqm⟩

private theorem q0_mem_index_pf_lc4g1 {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    q₀ ∈ P.index.primeFactors := by
  have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, (index_pos_lc4g1 P).ne'⟩

private theorem sigma_prime_pow_dvd_index_of_ne_lc4g1
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_d : q ∈ P.index.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q (prime_mem_m_of_mem_index_lc4g1 P hq_d).1 hne

private theorem sigma_lt_two_pow_sub_one_lc4g1 {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hk : 1 ≤ k) :
    σ 1 (q ^ k) < 2 * q ^ k - 1 := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hqk : 3 ≤ q ^ k := le_trans hq3 (Nat.le_self_pow (by omega) q)
  have hprod_lt : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k - 1) := by
    have hL : (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1 := by omega
    rw [hL, pow_succ]
    zify [(by omega : 1 ≤ q), (by omega : 1 ≤ q ^ k), (by omega : 1 ≤ 2 * q ^ k),
      (by nlinarith : 1 ≤ q ^ k * q)]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

/-- Exact `g = 1` structural properties for ALL `1 ≤ e₀`:
`P.p = σ 1 (q₀ ^ (2 * e₀))`, `2 * P.s * P.v ^ 2 = (∑ i ∈ range (2 * e₀ + 1), q₀ ^ i) + 1`,
`2 * P.s * P.v ^ 2 < 2 * q₀ ^ (2 * e₀)`, `¬ (q₀ ∣ P.s)`, `¬ (q₀ ∣ P.v)`, and
`P.index.factorization q₀ = 2 * P.m.factorization q₀`. -/
private theorem g1_structure_lc4g1
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    2 * P.s * P.v ^ 2 = (∑ i ∈ Finset.range (2 * P.m.factorization q₀ + 1), q₀ ^ i) + 1 ∧
    2 * P.s * P.v ^ 2 < 2 * q₀ ^ (2 * P.m.factorization q₀) ∧
    ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
    P.index.factorization q₀ = 2 * P.m.factorization q₀ := by
  set e₀ : ℕ := P.m.factorization q₀
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_m_lc4g1 hodd P hq₀_m
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_p.dvd_iff_one_le_factorization (m_pos_lc4g1 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hpg : P.p * eulerGeneratorCofactor P q₀ = σ 1 (q₀ ^ (2 * e₀)) := hstruct.2.1
  rw [hg1, mul_one] at hpg
  have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h
    linarith
  have h2sv2 : 2 * P.s * P.v ^ 2 = (∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + 1 := by
    rw [← sigma_one_prime_pow hq₀_p, ← hpg, hp1]
  have h2sv2_lt : 2 * P.s * P.v ^ 2 < 2 * q₀ ^ (2 * e₀) := by
    rw [h2sv2, ← sigma_one_prime_pow hq₀_p]
    have hlt := sigma_lt_two_pow_sub_one_lc4g1 hq₀_p hq₀_ge3 (by omega : 1 ≤ 2 * e₀)
    have hqpow : 1 ≤ 2 * q₀ ^ (2 * e₀) := by
      have := pow_pos hq₀_p.pos (2 * e₀); omega
    omega
  have hq0_ndvd_prod : ¬ (q₀ ∣ 2 * P.s * P.v ^ 2) := by
    intro hd
    have hsum_split : (∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + 1 =
        2 + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', ← Finset.mul_sum]
      omega
    rw [h2sv2, hsum_split] at hd
    have hq0_dvd2 : q₀ ∣ 2 := (Nat.dvd_add_left (dvd_mul_right q₀ _)).mp hd
    have := Nat.le_of_dvd (by decide) hq0_dvd2
    omega
  have hndvd_s : ¬ (q₀ ∣ P.s) := fun hs ↦
    hq0_ndvd_prod (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs 2) (P.v ^ 2))
  have hndvd_v : ¬ (q₀ ∣ P.v) := fun hv ↦
    hq0_ndvd_prod (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) (2 * P.s))
  have hfs0 : P.s.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_s
  have hfv0 : P.v.factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd_v
  have hfm : P.m.factorization q₀ =
      P.s.factorization q₀ + P.u.factorization q₀ + P.v.factorization q₀ := by
    dsimp only [OddPerfectParams.m]
    rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
  have hfd : P.index.factorization q₀ = P.s.factorization q₀ + 2 * P.u.factorization q₀ := by
    dsimp only [OddPerfectParams.index]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_pos P.hu_pos 2).ne', add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  exact ⟨h2sv2, h2sv2_lt, hndvd_s, hndvd_v, by omega⟩

private theorem real_le_pow_lc4g1 {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private def nielBound_lc4g1 (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_lc4g1 {a b : ℕ} (h : a ≤ b) :
    nielBound_lc4g1 a ≤ nielBound_lc4g1 b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem niel_bound_of_sum_le_lc4g1
    {n q₀ E : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hsum : ∑ q ∈ P.index.primeFactors, P.m.factorization q ≤ E) :
    n < nielBound_lc4g1 (2 * E + 2) := by
  obtain ⟨_, hΩ_le, hn_lt⟩ :=
    alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀_m hp_dvd
  have hΩ_bd : bigOmega P.index + 2 ≤ 2 * E + 2 := by omega
  exact lt_of_lt_of_le hn_lt (nielBound_mono_lc4g1 hΩ_bd)

private theorem niel_bound_pf4_lc4g1
    {n q₀ q₁ q₂ q₃ q₄ E : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hsum : P.m.factorization q₁ + P.m.factorization q₂ +
      P.m.factorization q₃ + P.m.factorization q₄ ≤ E) :
    n < nielBound_lc4g1 (2 * E + 2) := by
  have hsum_pf : ∑ q ∈ P.index.primeFactors, P.m.factorization q =
      P.m.factorization q₁ + P.m.factorization q₂ +
      P.m.factorization q₃ + P.m.factorization q₄ := by
    rw [hpf,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.sum_singleton]
    ring
  exact niel_bound_of_sum_le_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd (hsum_pf.symm ▸ hsum)

private theorem rad_div_pf4_all_lc4g1 {n q₁ q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n)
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

private theorem abc_nat_pow_lc4g1 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc4g1 (a * b * c)) hrad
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

private theorem abc_sigma_prime_pow_rad_lc4g1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos : 0 < σ 1 (q ^ (2 * e)) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lc4g1 (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc4g1 K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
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

private theorem abc_nongen_erase_rad_lc4g1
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
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4g1 P.index) hq_dvd_rad) hq_p.pos
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd hq_d hne
  exact abc_sigma_prime_pow_rad_lc4g1 K hABC N hN q (P.m.factorization q) (radical P.index / q)
    hq_p (prime_mem_m_of_mem_index_lc4g1 P hq_d).2 hR_pos fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * P.m.factorization q)
      have hr_ne : r ≠ q := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lc4g1 P).ne'⟩
      have hr_rad : r ∣ q * (radical P.index / q) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrd
      exact ((Nat.coprime_primes hr hq_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad

private theorem elim_g_abc96_lc4g1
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

private theorem elim_two_pow_lc4g1 {x y C₁ C₂ : ℝ} {a b c d m : ℕ}
    (hx : 1 ≤ x) (hy : 0 < y) (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (heq : m + b * d = a * c)
    (h1 : x ^ a < C₁ * y ^ b)
    (h2 : y ^ c < C₂ * x ^ d) :
    x < C₁ ^ c * C₂ ^ b := by
  have hx0 : 0 < x := by linarith
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hx0.le a) (by omega : c ≠ 0)
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hy.le c) (by omega : b ≠ 0)
  have hcomb : x ^ m * x ^ (b * d) < (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by
    calc x ^ m * x ^ (b * d) = (x ^ a) ^ c := by rw [← pow_add, heq, pow_mul]
      _ < (C₁ * y ^ b) ^ c := hp1
      _ = C₁ ^ c * (y ^ c) ^ b := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b c]
      _ < C₁ ^ c * (C₂ * x ^ d) ^ b := mul_lt_mul_of_pos_left hp2 (pow_pos hC₁ c)
      _ = (C₁ ^ c * C₂ ^ b) * x ^ (b * d) := by rw [mul_pow, ← pow_mul, mul_comm d b, mul_assoc]
  have hxm : x ^ m < C₁ ^ c * C₂ ^ b := lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _)
  exact lt_of_le_of_lt (real_le_pow_lc4g1 hx hm) hxm

/-- Universal 4-variable ordered LP dual-weight elimination lemma:
given `1 ≤ x₁ ≤ x₂ ≤ x₃ ≤ x₄`, symmetric multiplicative bounds `x_i ^ A_i ≤ C_i * (∏_{j≠i} x_j) ^ B_i`
(only required for active weights `0 < w_i`), and natural dual weights `(w₁, w₂, w₃, w₄, u₁, u₂, u₃)`
yielding positive margins `m₁, m₂, m₃, m₄ ≥ 1`, concludes `x₁ * x₂ * x₃ * x₄ ≤ C₁^w₁ * C₂^w₂ * C₃^w₃ * C₄^w₄`. -/
private theorem lp_dual4_ordered_bound_lc4g1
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
    have ha := real_le_pow_lc4g1 hx₁ hm₁
    have hb := real_le_pow_lc4g1 hx₂ hm₂
    have hc := real_le_pow_lc4g1 hx₃ hm₃
    have hd := real_le_pow_lc4g1 hx₄ hm₄
    gcongr
  exact le_trans hle hmain

/-! ### Block 1 — Universal Granville–Belyi `g = 1` Elimination & All-`k` (`3k → k + 2`) Upgrade -/

/-- **Theorem 1 (`gb_g1_elim_q0` — `EffectiveABC` ALONE)**:
When `P.α = 1`, `eulerGeneratorCofactor P q₀ = 1` (`g = 1`), and `2 ≤ e₀`, we have
`¬ (q₀ ∣ P.s)`, and for every `δ > 0` there exists `C > 0` (depending only on `K, e₀, δ`) such that
`(q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) < 4 * C ^ 2 * (P.s : ℝ)` and
`(q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) < 4 * C ^ 2 * ((radical P.index / q₀ : ℕ) : ℝ)`. -/
theorem gb_g1_elim_q0
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (e₀ : ℕ) (he₀ : 2 ≤ e₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → eulerGeneratorCofactor P q₀ = 1 →
        ¬ (q₀ ∣ P.s) ∧
        (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) < 4 * C ^ 2 * (P.s : ℝ) ∧
        (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) <
          4 * C ^ 2 * ((radical P.index / q₀ : ℕ) : ℝ) := by
  obtain ⟨C, hC_pos, hGran⟩ :=
    granville_rad_sigma_add_const_of_effective_abc K hABC e₀ 1 (by omega) (by decide) δ hδ
  refine ⟨C, hC_pos, fun n hodd hperf P q₀ hα1 hq₀_m he0_eq hp_dvd hg1 ↦ ?_⟩
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_ge3 : 3 ≤ q₀ := prime_ge3_of_mem_m_lc4g1 hodd P hq₀_m
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_p.pos
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he0_eq]
  obtain ⟨h2sv2, h2sv2_lt, hndvd_s, _, _⟩ :=
    g1_structure_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd' hg1
  rw [he0_eq] at h2sv2 h2sv2_lt
  have hrad_le : radical (2 * P.s * P.v ^ 2) ≤ 2 * P.s * P.v := by
    refine radical_le_of_prime_dvd_lc4g1
      (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos) fun r hr hpd ↦ ?_
    rcases hr.dvd_mul.mp hpd with h1 | hv2
    · exact dvd_mul_of_dvd_left h1 P.v
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have hgb := (hGran q₀ hq₀_ge3).2
  rw [← h2sv2] at hgb
  have hrad_r : (radical (2 * P.s * P.v ^ 2) : ℝ) ≤ 2 * (P.s : ℝ) * (P.v : ℝ) := by
    exact_mod_cast hrad_le
  have hstep1 : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 1 - δ) < 2 * C * (P.s : ℝ) * (P.v : ℝ) := by
    calc (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 1 - δ)
        < C * (radical (2 * P.s * P.v ^ 2) : ℝ) := hgb
      _ ≤ C * (2 * (P.s : ℝ) * (P.v : ℝ)) := mul_le_mul_of_nonneg_left hrad_r hC_pos.le
      _ = 2 * C * (P.s : ℝ) * (P.v : ℝ) := by ring
  have hsq := pow_lt_pow_left₀ hstep1 (Real.rpow_nonneg hq₀_rpos.le _) (by decide : 2 ≠ 0)
  rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq₀_rpos.le] at hsq
  have h2sv2_r : (2 : ℝ) * (P.s : ℝ) * (P.v : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ (2 * e₀) := by
    exact_mod_cast h2sv2_lt
  have hcomb : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) * (q₀ : ℝ) ^ (2 * e₀) <
      (4 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 * e₀) := by
    have hL : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) * (q₀ : ℝ) ^ (2 * e₀) =
        (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) - 1 - δ) * ((2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀), ← Real.rpow_add hq₀_rpos]
      congr 1; push_cast; ring
    rw [hL]
    calc (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) - 1 - δ) * ((2 : ℕ) : ℝ))
        < (2 * C * (P.s : ℝ) * (P.v : ℝ)) ^ 2 := hsq
      _ = (2 * C ^ 2 * (P.s : ℝ)) * (2 * (P.s : ℝ) * (P.v : ℝ) ^ 2) := by ring
      _ < (2 * C ^ 2 * (P.s : ℝ)) * (2 * (q₀ : ℝ) ^ (2 * e₀)) :=
          mul_lt_mul_of_pos_left h2sv2_r
            (mul_pos (mul_pos (by norm_num) (pow_pos hC_pos 2)) (Nat.cast_pos.mpr P.hs_pos))
      _ = (4 * C ^ 2 * (P.s : ℝ)) * (q₀ : ℝ) ^ (2 * e₀) := by ring
  have hs_lt : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) < 4 * C ^ 2 * (P.s : ℝ) :=
    lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq₀_d := q0_mem_index_pf_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd'
  have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
  have hrad_eq : q₀ * (radical P.index / q₀) = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
  have hR'_pos : 0 < radical P.index / q₀ :=
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4g1 P.index) hq₀_dvd_rad) hq₀_p.pos
  have hs_le_R' : P.s ≤ radical P.index / q₀ :=
    squarefree_le_of_prime_dvd_lc4g1 P.hs_pos P.hs_squarefree hR'_pos fun r hr hrs ↦ by
      have hr_ne : r ≠ q₀ := fun h ↦ hndvd_s (h ▸ hrs)
      have hr_d : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_lc4g1 P).ne'⟩
      have hr_rad : r ∣ q₀ * (radical P.index / q₀) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hr_d
      exact ((Nat.coprime_primes hr hq₀_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad
  have hR'_lt : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) <
      4 * C ^ 2 * ((radical P.index / q₀ : ℕ) : ℝ) :=
    lt_of_lt_of_le hs_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs_le_R') (by positivity))
  exact ⟨hndvd_s, hs_lt, hR'_lt⟩

private theorem gb_g1_elim_q0_range_lc4g1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (E : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (e₀ : ℕ), 2 ≤ e₀ → e₀ ≤ E →
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → eulerGeneratorCofactor P q₀ = 1 →
          (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 2 - 2 * δ) <
            4 * C ^ 2 * ((radical P.index / q₀ : ℕ) : ℝ) := by
  induction E with
  | zero => exact ⟨1, one_pos, fun e₀ he2 he0 ↦ by omega⟩
  | succ E ih =>
    obtain ⟨C₁, hC₁, hih⟩ := ih
    by_cases hE1 : E + 1 < 2
    · exact ⟨C₁, hC₁, fun e₀ he2 hle ↦ by omega⟩
    · obtain ⟨C₂, hC₂, hcur⟩ := gb_g1_elim_q0 K hABC (E + 1) (by omega) hδ
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
        fun e₀ he2 hle n hodd hperf P q₀ hα1 hq₀_m he0 hp_dvd hg1 ↦ ?_⟩
      by_cases hlt : e₀ ≤ E
      · have h1 := hih e₀ he2 hlt n hodd hperf P q₀ hα1 hq₀_m he0 hp_dvd hg1
        have hC_le : C₁ ≤ max C₁ C₂ := le_max_left _ _
        exact lt_of_lt_of_le h1 (by gcongr)
      · have heq : e₀ = E + 1 := by omega
        subst heq
        have h2 := (hcur n hodd hperf P q₀ hα1 hq₀_m he0 hp_dvd hg1).2.2
        have hC_le : C₂ ≤ max C₁ C₂ := le_max_right _ _
        exact lt_of_lt_of_le h2 (by gcongr)

private theorem gb_g1_pow_N_range_lc4g1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (E N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (e₀ : ℕ), 2 ≤ e₀ → e₀ ≤ E →
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → eulerGeneratorCofactor P q₀ = 1 →
          (q₀ : ℝ) ^ ((2 * e₀ - 2) * N - 1) ≤
            C * ((radical P.index / q₀ : ℕ) : ℝ) ^ N := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by positivity
  obtain ⟨C₀, hC₀, hrange⟩ := gb_g1_elim_q0_range_lc4g1 K hABC E hδ_pos
  refine ⟨(4 * C₀ ^ 2) ^ N, by positivity,
    fun e₀ he2 hle n hodd hperf P q₀ hα1 hq₀_m he0 hp_dvd hg1 ↦ ?_⟩
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq₀_m).pos
  have h1 := hrange e₀ he2 hle n hodd hperf P q₀ hα1 hq₀_m he0 hp_dvd hg1
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hq₀_rpos.le _) h1.le N
  rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) N, ← Real.rpow_mul hq₀_rpos.le, mul_pow] at hpow
  have hexp : (2 * (e₀ : ℝ) - 2 - 2 * (1 / (2 * (N : ℝ)))) * (N : ℝ) =
      (((2 * e₀ - 2) * N - 1 : ℕ) : ℝ) := by
    have hge1 : 1 ≤ (2 * e₀ - 2) * N := Nat.mul_pos (by omega) hN
    rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * e₀),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hN_rpos.ne']
  rwa [hexp, Real.rpow_natCast] at hpow

/-- **Theorem 2 (All-`k` `g = 1` Upgrade `3k → k + 2` under `EffectiveABC` ALONE)**:
For EVERY fixed `k ≥ 2`, every `P.α = 1` odd perfect number with `omega P.index = k`,
`eulerGeneratorCofactor P q₀ = 1`, `q₀ = max(P.index.primeFactors)`, and `k + 2 ≤ 2 * e₀`
satisfies `n < B`. At `k = 4`, closes ALL `q₀ = q₄, e₀ ≥ 3` under `EffectiveABC` ALONE! -/
theorem lock_c_parametric_k_qmax_g1_k_add_two_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) (hk2 : 2 ≤ k) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → omega P.index = k →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      eulerGeneratorCofactor P q₀ = 1 →
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
      k + 2 ≤ 2 * P.m.factorization q₀ → n < B := by
  let N_k : ℕ := 9 * k + 12
  let E_k : ℕ := (3 * k + 2) / 2
  obtain ⟨C, hC_pos, hGB⟩ :=
    gb_g1_elim_q0_range_lc4g1 K hABC E_k (by norm_num : (0 : ℝ) < 1 / 4)
  let R_real : ℝ := max (K (1 / (N_k : ℝ)) ^ (3 * k * N_k)) (((4 * C ^ 2) ^ 2) ^ k)
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R_real
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨B_rad, fun n hodd hperf P q₀ hα1 hωk hq₀_m hp_dvd hg1 hq₀_max he_ge ↦ ?_⟩
  by_cases he_high : 3 * k + 3 ≤ 2 * P.m.factorization q₀
  · have hrad := (alpha_one_parametric_k_any_g_abc K hABC n k hodd hperf P hα1 hk2 hωk
      q₀ hq₀_m hp_dvd hq₀_max he_high).2
    have hrad_le : radical P.index ≤ R_nat :=
      Nat.cast_le.mp (le_of_lt (lt_trans hrad (lt_of_le_of_lt (le_max_left _ _) hR_nat)))
    exact hB_rad n hodd hperf P hrad_le
  · have he_ge2 : 2 ≤ P.m.factorization q₀ := by omega
    have he_leE : P.m.factorization q₀ ≤ E_k := by dsimp only [E_k]; omega
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_d := q0_mem_index_pf_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd
    have hq₀_dvd_rad : q₀ ∣ radical P.index := Finset.dvd_prod_of_mem (fun x ↦ x) hq₀_d
    set R' : ℕ := radical P.index / q₀
    have hrad_eq : q₀ * R' = radical P.index := Nat.mul_div_cancel' hq₀_dvd_rad
    have hR'_lt : R' < q₀ ^ (k - 1) := by
      have hcard : (P.index.primeFactors.erase q₀).card = k - 1 := by
        rw [Finset.card_erase_of_mem hq₀_d]; exact congrArg (· - 1) hωk
      have hrad_split : radical P.index = q₀ * ∏ q ∈ P.index.primeFactors.erase q₀, q := by
        unfold radical; exact (Finset.mul_prod_erase _ _ hq₀_d).symm
      have hR'_eq : R' = ∏ q ∈ P.index.primeFactors.erase q₀, q :=
        Nat.eq_of_mul_eq_mul_left hq₀_p.pos (by rw [hrad_eq, hrad_split])
      rw [hR'_eq]
      obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < (P.index.primeFactors.erase q₀).card)
      have hq₁_lt : q₁ < q₀ :=
        lt_of_le_of_ne (hq₀_max q₁ (Finset.mem_of_mem_erase hq₁)) (Finset.ne_of_mem_erase hq₁)
      calc ∏ q ∈ P.index.primeFactors.erase q₀, q
          = q₁ * ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
            (Finset.mul_prod_erase _ _ hq₁).symm
        _ < q₀ * ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ := by
            have hle : ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q ≤
                ∏ _q ∈ (P.index.primeFactors.erase q₀).erase q₁, q₀ :=
              Finset.prod_le_prod fun q hq ↦
                hq₀_max q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
            have hpos : 0 < ∏ q ∈ (P.index.primeFactors.erase q₀).erase q₁, q :=
              Finset.prod_pos fun q hq ↦
                (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).pos
            exact Nat.mul_lt_mul_of_lt_of_le' hq₁_lt hle hpos
        _ = q₀ ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hq₁, ← pow_succ', hcard,
              Nat.sub_add_cancel (by omega : 1 ≤ k - 1)]
    have hgb := hGB (P.m.factorization q₀) he_ge2 he_leE n hodd hperf P q₀ hα1 hq₀_m rfl hp_dvd hg1
    have hq0_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < 4 * C ^ 2 := by
      have hexp : ((k - 1 : ℕ) : ℝ) + (1 : ℝ) / 2 ≤
          2 * (P.m.factorization q₀ : ℝ) - 2 - 2 * (1 / 4 : ℝ) := by
        have hk_r : (k : ℝ) + 2 ≤ 2 * (P.m.factorization q₀ : ℝ) := by exact_mod_cast he_ge
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hkm1]; linarith
      have hR'_r : (R' : ℝ) < (q₀ : ℝ) ^ (k - 1) := by exact_mod_cast hR'_lt
      have hcomb : (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ (k - 1) <
          (4 * C ^ 2) * (q₀ : ℝ) ^ (k - 1) := by
        calc (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ (k - 1)
            = (q₀ : ℝ) ^ (((k - 1 : ℕ) : ℝ) + (1 : ℝ) / 2) := by
              rw [Real.rpow_add (Nat.cast_pos.mpr hq₀_p.pos), Real.rpow_natCast, mul_comm]
          _ ≤ (q₀ : ℝ) ^ (2 * (P.m.factorization q₀ : ℝ) - 2 - 2 * (1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₀_p.one_le) hexp
          _ < (4 * C ^ 2) * (R' : ℝ) := hgb
          _ < (4 * C ^ 2) * (q₀ : ℝ) ^ (k - 1) := mul_lt_mul_of_pos_left hR'_r (by positivity)
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq0_lt : (q₀ : ℝ) < (4 * C ^ 2) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hq0_half (Real.rpow_nonneg (Nat.cast_nonneg q₀) _) (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg q₀)] at hsq
      simpa only [show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one] using hsq
    have hrad_lt_qk : radical P.index < q₀ ^ k := by
      rw [← hrad_eq]
      calc q₀ * R' < q₀ * q₀ ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hR'_lt hq₀_p.pos
        _ = q₀ ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hrad_r : (radical P.index : ℝ) < ((4 * C ^ 2) ^ 2) ^ k :=
      lt_trans (by exact_mod_cast hrad_lt_qk)
        (pow_lt_pow_left₀ hq0_lt (Nat.cast_nonneg q₀) (by omega))
    have hrad_le : radical P.index ≤ R_nat :=
      Nat.cast_le.mp (le_of_lt (lt_trans hrad_r (lt_of_le_of_lt (le_max_right _ _) hR_nat)))
    exact hB_rad n hodd hperf P hrad_le

/-! ### Block 2 — `ω(d) = 4, g = 1, q₀ = q₃` Closures (`3 ≤ e₃` & `e₃ = 2, 4 ≤ e₂`) -/

/-- **Theorem 3a (`ω(d) = 4, g = 1, q₀ = q₃, 3 ≤ e₃` — 100% Closed under `EffectiveABC` ALONE)**:
Closes ALL unbounded `3 ≤ e₃` (`11 ≤ e₃` via `elim_g_abc96`, `4 ≤ e₃ ≤ 10` via `gb_g1` at
`δ = 1 / 12`, `e₃ = 3` at `N = 96, δ = 1 / 192` + Nielsen `nielBound 34`). -/
theorem lock_c_omega_four_g1_q3_e3_ge3_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      eulerGeneratorCofactor P q₃ = 1 →
      3 ≤ P.m.factorization q₃ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨C_gb6, _, hGB6⟩ := gb_g1_pow_N_range_lc4g1 K hABC 10 6 (by decide)
  obtain ⟨C_gb96, _, hGB96⟩ := gb_g1_pow_N_range_lc4g1 K hABC 3 96 (by decide)
  let K96 : ℝ := K (1 / 96) ^ 96
  let K288 : ℝ := K (1 / 96) ^ 288
  let R₁ : ℝ := K288 ^ 3 * K96 ^ 10
  let R₂ : ℝ := C_gb6 ^ 12 * K96 ^ 1
  let R₃ : ℝ := K96 ^ 2 * C_gb96 ^ 12 * K96 ^ 15
  let R₄ : ℝ := K96 ^ 1 * C_gb96 ^ 1 * K96 ^ 3
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max (max R₁ R₂) (max R₃ R₄))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_e4 (max B_rad (nielBound_lc4g1 34)),
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 he3_ge3 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_ge2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₃ q₄ hα1 hrad.1 hq₃_m hp_dvd hq₄_d hq4_max h34 he4_ge2)
      (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4g1 P hq₄_d).2; omega
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max (max R₁ R₂) (max R₃ R₄) →
      n < max B_e4 (max B_rad (nielBound_lc4g1 34)) := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq4_94 : (q₄ : ℝ) ^ 94 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.2.2] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  -- Branch 1: `11 ≤ e₃` via `elim_g_abc96`.
  by_cases he3_11 : 11 ≤ P.m.factorization q₃
  · have hq3_1580 : (q₃ : ℝ) ^ 1580 ≤ K288 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 291 := by
      have hraw := elim_g_abc96_lc4g1 K hABC hodd hperf P hα1 hq₃_m hp_dvd (by omega)
      rw [hrad.2.2.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega : 1580 ≤ _)) hraw
      simpa only [K288, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (A₂ := 1) (B₁ := 1) (B₂ := 1)
      (C₁ := 1) (C₂ := 1) (w₁ := 0) (w₂ := 0) (w₃ := 3) (w₄ := 10)
      (u₁ := 1844) (u₂ := 3688) (u₃ := 0) (m₁ := 1) (m₂ := 1) (m₃ := 82) (m₄ := 67)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ hq3_1580) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Branch 2: `4 ≤ e₃ ≤ 10` via `gb_g1` at `δ = 1 / 12` (`N = 6`).
  by_cases he3_4 : 4 ≤ P.m.factorization q₃
  · have hq3_35 : (q₃ : ℝ) ^ 35 ≤ C_gb6 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 6 := by
      have hraw := hGB6 (P.m.factorization q₃) (by omega) (by omega) n hodd hperf P q₃ hα1 hq₃_m rfl hp_dvd hg1
      rw [hrad.2.2.2.2.1] at hraw
      have h1 := le_trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega : 35 ≤ _)) hraw
      simpa only [Nat.cast_mul] using h1
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (A₂ := 1) (B₁ := 1) (B₂ := 1)
      (C₁ := 1) (C₂ := 1) (w₁ := 0) (w₂ := 0) (w₃ := 12) (w₄ := 1)
      (u₁ := 170) (u₂ := 340) (u₃ := 18) (m₁ := 1) (m₂ := 1) (m₃ := 1) (m₄ := 4)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ hq3_35) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_max_right _ _) (le_max_left _ _))
  -- Branch 3: `e₃ = 3` at `N = 96, δ = 1 / 192` + Nielsen.
  have he3_3 : P.m.factorization q₃ = 3 := by omega
  have hq3_383 : (q₃ : ℝ) ^ 383 ≤ C_gb96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 96 := by
    have hraw := hGB96 3 (by decide) (by decide) n hodd hperf P q₃ hα1 hq₃_m he3_3 (he3_3 ▸ hp_dvd) hg1
    rw [show (2 * 3 - 2) * 96 - 1 = 383 by decide, hrad.2.2.2.2.1] at hraw
    simpa only [Nat.cast_mul] using hraw
  by_cases he1_7 : 7 ≤ P.m.factorization q₁
  · have hq1_1246 : (q₁ : ℝ) ^ 1246 ≤ K96 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
      have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₁_d (lt_trans h12 h23).ne
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 1246 ≤ _)) hraw
      simpa only [K96, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₂ := 1) (B₂ := 1) (C₂ := 1)
      (w₁ := 2) (w₂ := 0) (w₃ := 12) (w₄ := 15)
      (u₁ := 116) (u₂ := 2918) (u₃ := 0) (m₁ := 1) (m₂ := 1) (m₃ := 29) (m₄ := 64)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ hq1_1246) (fun h ↦ absurd h (by decide))
      (fun _ ↦ hq3_383) (fun _ ↦ hq4_94)
    simp only [pow_zero, mul_one] at hlp
    exact le_trans hlp (le_trans (le_max_left _ _) (le_max_right _ _))
  by_cases he2_7 : 7 ≤ P.m.factorization q₂
  · have hq2_1246 : (q₂ : ℝ) ^ 1246 ≤ K96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
      have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₂_d h23.ne
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 1246 ≤ _)) hraw
      simpa only [K96, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
      (w₁ := 0) (w₂ := 1) (w₃ := 1) (w₄ := 3)
      (u₁ := 485) (u₂ := 0) (u₃ := 6) (m₁ := 1) (m₂ := 374) (m₃ := 1) (m₄ := 83)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_1246)
      (fun _ ↦ hq3_383) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn34 := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₃_m hp_dvd h12 h23 h34 hpf (E := 16) (by omega)
  rw [show 2 * 16 + 2 = 34 by decide] at hn34
  exact lt_of_lt_of_le hn34 (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **Theorem 3b (`ω(d) = 4, g = 1, q₀ = q₃, e₃ = 2, 4 ≤ e₂` — 100% Closed under `EffectiveABC` ALONE)**:
At `N = 256, δ = 1 / 512`: closes `7 ≤ e₂` directly (`w = [0, 6, 13, 20]`), `4 ≤ e₂ ≤ 6 ∧ 15 ≤ e₁`
directly (`w = [4, 15, 40, 60]`), and `e₂ ≤ 6 ∧ e₁ ≤ 14` via Nielsen (`nielBound 48`). -/
theorem lock_c_omega_four_g1_q3_e3_two_e2_ge4_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      eulerGeneratorCofactor P q₃ = 1 →
      P.m.factorization q₃ = 2 → 4 ≤ P.m.factorization q₂ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨C_gb, _, hGB⟩ := gb_g1_pow_N_range_lc4g1 K hABC 2 256 (by decide)
  let K256 : ℝ := K (1 / 256) ^ 256
  let R₁ : ℝ := K256 ^ 6 * C_gb ^ 13 * K256 ^ 20
  let R₂ : ℝ := K256 ^ 4 * K256 ^ 15 * C_gb ^ 40 * K256 ^ 60
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R₁ R₂)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_e4 (max B_rad (nielBound_lc4g1 48)),
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 he3_2 he2_4 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_ge2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₃ q₄ hα1 hrad.1 hq₃_m hp_dvd hq₄_d hq4_max h34 he4_ge2)
      (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4g1 P hq₄_d).2; omega
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max R₁ R₂ →
      n < max B_e4 (max B_rad (nielBound_lc4g1 48)) := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq3_511 : (q₃ : ℝ) ^ 511 ≤ C_gb * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 256 := by
    have hraw := hGB 2 (by decide) (by decide) n hodd hperf P q₃ hα1 hq₃_m he3_2 (he3_2 ▸ hp_dvd) hg1
    rw [show (2 * 2 - 2) * 256 - 1 = 511 by decide, hrad.2.2.2.2.1] at hraw
    simpa only [Nat.cast_mul] using hraw
  have hq4_254 : (q₄ : ℝ) ^ 254 ≤ K256 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 257 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₄_d h34.ne'
    rw [he4_1, show (2 * 1 - 1) * 256 - 2 = 254 by decide, show ((256 : ℕ) : ℝ) = 256 by norm_num, hrad.2.2.2.2.2] at hraw
    simpa only [K256, Nat.cast_mul] using hraw.le
  have hq2_raw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₂_d h23.ne
  rw [show ((256 : ℕ) : ℝ) = 256 by norm_num, hrad.2.2.2.1] at hq2_raw
  by_cases he2_7 : 7 ≤ P.m.factorization q₂
  · have hq2_3326 : (q₂ : ℝ) ^ 3326 ≤ K256 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 257 := by
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 3326 ≤ _)) hq2_raw
      simpa only [K256, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
      (w₁ := 0) (w₂ := 6) (w₃ := 13) (w₄ := 20)
      (u₁ := 10011) (u₂ := 0) (u₃ := 40) (m₁ := 1) (m₂ := 1477) (m₃ := 1) (m₄ := 170)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_3326)
      (fun _ ↦ hq3_511) (fun _ ↦ hq4_254)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_max_left _ _)
  by_cases he1_15 : 15 ≤ P.m.factorization q₁
  · have hq1_7422 : (q₁ : ℝ) ^ 7422 ≤ K256 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 257 := by
      have hraw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₃_m hp_dvd hq₁_d (lt_trans h12 h23).ne
      rw [show ((256 : ℕ) : ℝ) = 256 by norm_num, hrad.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 7422 ≤ _)) hraw
      simpa only [K256, Nat.cast_mul] using h1.le
    have hq2_1790 : (q₂ : ℝ) ^ 1790 ≤ K256 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 257 := by
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 1790 ≤ _)) hq2_raw
      simpa only [K256, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1
      (w₁ := 4) (w₂ := 15) (w₃ := 40) (w₄ := 60)
      (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 173) (m₂ := 162) (m₃ := 137) (m₄ := 117)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ hq1_7422) (fun _ ↦ hq2_1790) (fun _ ↦ hq3_511) (fun _ ↦ hq4_254)
    exact le_trans hlp (le_max_right _ _)
  have hn48 := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₃_m hp_dvd h12 h23 h34 hpf (E := 23) (by omega)
  rw [show 2 * 23 + 2 = 48 by decide] at hn48
  exact lt_of_lt_of_le hn48 (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Block 3 — Shared `191 x₄ ≤ 96(x₁ + x₂ + x₃)` Collapse for `(g = 1, e₀ = 2)` & `(all g, e₀ = 4)` -/

/-- Shared `191 x₄ ≤ 96(x₁ + x₂ + x₃)` collapse engine (`N = 96`, 6 LP subcases + Nielsen):
given ANY bound `(q₄ : ℝ) ^ 191 ≤ C₄ * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 96` and `e₄ ≤ E₄`,
above an explicit `B` forces `e₂ = 1 ∧ e₃ = 1 ∧ 4 ≤ e₁`! -/
private theorem collapse_qmax_191_96_lc4g1
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (C₄ : ℝ) (_hC₄ : 0 < C₄) (E₄ : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      P.m.factorization q₄ ≤ E₄ →
      (q₄ : ℝ) ^ 191 ≤ C₄ * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 96 →
      B ≤ n →
      P.m.factorization q₂ = 1 ∧ P.m.factorization q₃ = 1 ∧ 4 ≤ P.m.factorization q₁ := by
  let K96 : ℝ := K (1 / 96) ^ 96
  let R₁ : ℝ := K96 ^ 1 * C₄ ^ 1
  let R₂ : ℝ := K96 ^ 1 * K96 ^ 4 * C₄ ^ 3
  let R₃ : ℝ := K96 ^ 3 * K96 ^ 2 * C₄ ^ 3
  let R₄ : ℝ := K96 ^ 1 * C₄ ^ 3
  let R₅ : ℝ := K96 ^ 2 * K96 ^ 3 * C₄ ^ 12
  let R₆ : ℝ := K96 ^ 9 * K96 ^ 30 * C₄ ^ 80
  let R_max : ℝ := max (max (max R₁ R₂) (max R₃ R₄)) (max R₅ R₆)
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R_max
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  set B : ℕ := max B_rad (nielBound_lc4g1 (2 * (9 + E₄) + 2))
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd he4_le hq4_191 hBn ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have he1_pos : 1 ≤ P.m.factorization q₁ := (prime_mem_m_of_mem_index_lc4g1 P hq₁_d).2
  have he2_pos : 1 ≤ P.m.factorization q₂ := (prime_mem_m_of_mem_index_lc4g1 P hq₂_d).2
  have he3_pos : 1 ≤ P.m.factorization q₃ := (prime_mem_m_of_mem_index_lc4g1 P hq₃_d).2
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ R_max → False := fun hle ↦ by
    have hlt := hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat)))
    have hBn' : B_rad ≤ n := le_trans (le_max_left _ _) hBn
    omega
  have hclose_niel : P.m.factorization q₁ + P.m.factorization q₂ +
      P.m.factorization q₃ + P.m.factorization q₄ ≤ 9 + E₄ → False := fun hsum ↦ by
    have hlt := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₄_m hp_dvd h12 h23 h34 hpf hsum
    have hBn' : nielBound_lc4g1 (2 * (9 + E₄) + 2) ≤ n := le_trans (le_max_right _ _) hBn
    omega
  have hq1_abc : ∀ A : ℕ, A ≤ (2 * P.m.factorization q₁ - 1) * 96 - 2 →
      (q₁ : ℝ) ^ A ≤ K96 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := fun A hA ↦ by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
      hq₁_d (lt_trans h12 (lt_trans h23 h34)).ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using
      (lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) hA) hraw).le
  have hq2_abc : ∀ A : ℕ, A ≤ (2 * P.m.factorization q₂ - 1) * 96 - 2 →
      (q₂ : ℝ) ^ A ≤ K96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := fun A hA ↦ by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
      hq₂_d (lt_trans h23 h34).ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using
      (lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) hA) hraw).le
  have hq3_abc : ∀ A : ℕ, A ≤ (2 * P.m.factorization q₃ - 1) * 96 - 2 →
      (q₃ : ℝ) ^ A ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 97 := fun A hA ↦ by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
      hq₃_d h34.ne
    rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using
      (lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₃_p.one_le) hA) hraw).le
  -- Case 1: `3 ≤ e₃` closed (`w = [0, 0, 1, 1]`).
  have he3_lt3 : P.m.factorization q₃ < 3 := by
    by_contra hge3; push Not at hge3
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (A₂ := 1) (B₁ := 1) (B₂ := 1)
      (C₁ := 1) (C₂ := 1) (w₁ := 0) (w₂ := 0) (w₃ := 1) (w₄ := 1)
      (u₁ := 194) (u₂ := 388) (u₃ := 7) (m₁ := 1) (m₂ := 1) (m₃ := 1) (m₄ := 87)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ hq3_abc 478 (by omega)) (fun _ ↦ hq4_191)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  -- Case 2: `e₃ = 2` closed (`e₁ ≥ 4` via `w = [1, 0, 4, 3]`; `e₂ ≥ 3` via `w = [0, 3, 2, 3]`; else Nielsen).
  have he3_1 : P.m.factorization q₃ = 1 := by
    by_contra hne1
    have he3_2 : P.m.factorization q₃ = 2 := by omega
    by_cases he1_4 : 4 ≤ P.m.factorization q₁
    · refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1 (A₂ := 1) (B₂ := 1) (C₂ := 1)
        (w₁ := 1) (w₂ := 0) (w₃ := 4) (w₄ := 3)
        (u₁ := 7) (u₂ := 781) (u₃ := 23) (m₁ := 1) (m₂ := 1) (m₃ := 1) (m₄ := 65)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_abc 670 (by omega)) (fun h ↦ absurd h (by decide))
        (fun _ ↦ hq3_abc 286 (by omega)) (fun _ ↦ hq4_191)
      simp only [pow_zero, mul_one] at hlp
      exact le_trans hlp (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    by_cases he2_3 : 3 ≤ P.m.factorization q₂
    · refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
        (w₁ := 0) (w₂ := 3) (w₃ := 2) (w₄ := 3)
        (u₁ := 774) (u₂ := 0) (u₃ := 8) (m₁ := 1) (m₂ := 178) (m₃ := 1) (m₄ := 80)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_abc 478 (by omega))
        (fun _ ↦ hq3_abc 286 (by omega)) (fun _ ↦ hq4_191)
      simp only [pow_zero, one_mul] at hlp
      exact le_trans hlp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    exact hclose_niel (by omega)
  -- Case 3: `e₃ = 1`: `e₂ ≥ 4` closed (`w = [0, 1, 0, 3]`); `e₂ = 3` (`e₁ ≥ 4` via `w = [2, 3, 0, 12]`);
  -- `e₂ = 2` (`e₁ ≥ 7` via `w = [9, 30, 0, 80]`); else Nielsen.
  have he2_1 : P.m.factorization q₂ = 1 := by
    by_contra hne1
    by_cases he2_4 : 4 ≤ P.m.factorization q₂
    · refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (A₃ := 1) (B₁ := 1) (B₃ := 1)
        (C₁ := 1) (C₃ := 1) (w₁ := 0) (w₂ := 1) (w₃ := 0) (w₄ := 3)
        (u₁ := 386) (u₂ := 5) (u₃ := 391) (m₁ := 1) (m₂ := 1) (m₃ := 1) (m₄ := 85)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_abc 670 (by omega))
        (fun h ↦ absurd h (by decide)) (fun _ ↦ hq4_191)
      simp only [pow_zero, one_mul, mul_one] at hlp
      exact le_trans hlp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    by_cases he2_3 : P.m.factorization q₂ = 3
    · by_cases he1_4 : 4 ≤ P.m.factorization q₁
      · refine hclose_rad ?_; rw [hrad_r]
        have hlp := lp_dual4_ordered_bound_lc4g1 (A₃ := 1) (B₃ := 1) (C₃ := 1)
          (w₁ := 2) (w₂ := 3) (w₃ := 0) (w₄ := 12)
          (u₁ := 104) (u₂ := 17) (u₃ := 1655) (m₁ := 1) (m₂ := 1) (m₃ := 1) (m₄ := 152)
          hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun _ ↦ hq1_abc 670 (by omega)) (fun _ ↦ hq2_abc 478 (by omega))
          (fun h ↦ absurd h (by decide)) (fun _ ↦ hq4_191)
        simp only [pow_zero, mul_one] at hlp
        exact le_trans hlp (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact hclose_niel (by omega)
    have he2_2 : P.m.factorization q₂ = 2 := by omega
    by_cases he1_7 : 7 ≤ P.m.factorization q₁
    · refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1 (A₃ := 1) (B₃ := 1) (C₃ := 1)
        (w₁ := 9) (w₂ := 30) (w₃ := 0) (w₄ := 80)
        (u₁ := 0) (u₂ := 0) (u₃ := 11464) (m₁ := 624) (m₂ := 27) (m₃ := 1) (m₄ := 33)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_abc 1246 (by omega)) (fun _ ↦ hq2_abc 286 (by omega))
        (fun h ↦ absurd h (by decide)) (fun _ ↦ hq4_191)
      simp only [pow_zero, mul_one] at hlp
      exact le_trans hlp (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact hclose_niel (by omega)
  have he1_4 : 4 ≤ P.m.factorization q₁ := by
    by_contra hlt4
    exact hclose_niel (by omega)
  exact ⟨he2_1, he3_1, he1_4⟩

/-- **Theorem 4a (`ω(d) = 4, g = 1, q₀ = q₄, e₀ = 2` — Collapse + Prober Guard #3, `EffectiveABC` ALONE)**:
Above `B`, forces `e₂ = 1 ∧ e₃ = 1 ∧ 4 ≤ e₁` AND (`q₂ ∤ P.s ∨ q₃ ∤ P.s` closed at `N = 96` once
`3 ≤ e₁`, margin `95 * 478 - 96 * 291 = 17474`) forces `q₂ ∣ P.s ∧ q₃ ∣ P.s` and exact index
valuations `P.index.factorization q₂ = 1`, `P.index.factorization q₃ = 1`, `P.index.factorization q₄ = 4`! -/
theorem lock_c_omega_four_g1_qmax_e0_two_collapse_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      eulerGeneratorCofactor P q₄ = 1 →
      P.m.factorization q₄ = 2 → B ≤ n →
      P.m.factorization q₂ = 1 ∧ P.m.factorization q₃ = 1 ∧ 4 ≤ P.m.factorization q₁ ∧
      q₂ ∣ P.s ∧ q₃ ∣ P.s ∧
      P.index.factorization q₂ = 1 ∧ P.index.factorization q₃ = 1 ∧
      P.index.factorization q₄ = 4 := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  obtain ⟨C₂, hC₂_pos, hGB2⟩ := gb_g1_elim_q0 K hABC 2 (by decide) (by norm_num : (0 : ℝ) < 1 / 192)
  let C₄ : ℝ := (4 * C₂ ^ 2) ^ 96
  have hC₄_pos : 0 < C₄ := by positivity
  obtain ⟨B_col, hB_col⟩ := collapse_qmax_191_96_lc4g1 K hABC C₄ hC₄_pos 2
  let M_q4 : ℝ := C₄ ^ 478 * (K (1 / 96) ^ 96) ^ 96
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt M_q4
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (Q_bd ^ 4)
  refine ⟨max B_col B_rad,
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd hg1 he4_2 hBn ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_m
  obtain ⟨hndvd_s4, hs_lt, hR'_lt⟩ := hGB2 n hodd hperf P q₄ hα1 hq₄_m he4_2 (he4_2 ▸ hp_dvd) hg1
  have hq4_191_s : (q₄ : ℝ) ^ 191 < C₄ * (P.s : ℝ) ^ 96 := by
    have hpow := pow_lt_pow_left₀ hs_lt (Real.rpow_nonneg (Nat.cast_nonneg q₄) _) (by decide : 96 ≠ 0)
    rw [← Real.rpow_natCast ((q₄ : ℝ) ^ _) 96, ← Real.rpow_mul (Nat.cast_nonneg q₄), mul_pow] at hpow
    have hexp : (2 * ((2 : ℕ) : ℝ) - 2 - 2 * (1 / 192 : ℝ)) * (96 : ℕ) = ((191 : ℕ) : ℝ) := by norm_num
    rwa [hexp, Real.rpow_natCast] at hpow
  have hq4_191_R : (q₄ : ℝ) ^ 191 ≤ C₄ * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 96 := by
    have hpow := pow_lt_pow_left₀ hR'_lt (Real.rpow_nonneg (Nat.cast_nonneg q₄) _) (by decide : 96 ≠ 0)
    rw [← Real.rpow_natCast ((q₄ : ℝ) ^ _) 96, ← Real.rpow_mul (Nat.cast_nonneg q₄), mul_pow,
      hrad.2.2.2.2.2] at hpow
    have hexp : (2 * ((2 : ℕ) : ℝ) - 2 - 2 * (1 / 192 : ℝ)) * (96 : ℕ) = ((191 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast] at hpow
    simpa only [C₄, Nat.cast_mul] using hpow.le
  obtain ⟨he2_1, he3_1, he1_4⟩ :=
    hB_col n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd (by omega) hq4_191_R
      (le_trans (le_max_left _ _) hBn)
  -- Prober Guard #3: since `4 ≤ e₁` (so `3 ≤ e₁`), neither `q₂ ∤ P.s` nor `q₃ ∤ P.s` is possible!
  have hs_lt_q1q4_contra : P.s < q₁ * q₄ → False := fun hs_lt_prod ↦ by
    have hq4_95 : (q₄ : ℝ) ^ 95 < C₄ * (q₁ : ℝ) ^ 96 := by
      have hs_r : (P.s : ℝ) < (q₁ : ℝ) * (q₄ : ℝ) := by exact_mod_cast hs_lt_prod
      have hcomb : (q₄ : ℝ) ^ 95 * (q₄ : ℝ) ^ 96 < (C₄ * (q₁ : ℝ) ^ 96) * (q₄ : ℝ) ^ 96 := by
        calc (q₄ : ℝ) ^ 95 * (q₄ : ℝ) ^ 96 = (q₄ : ℝ) ^ 191 := by ring
          _ < C₄ * (P.s : ℝ) ^ 96 := hq4_191_s
          _ < C₄ * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 96 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs_r (Nat.cast_nonneg _) (by decide)) hC₄_pos
          _ = (C₄ * (q₁ : ℝ) ^ 96) * (q₄ : ℝ) ^ 96 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq1_478 : (q₁ : ℝ) ^ 478 < K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 291 := by
      have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₄_m hp_dvd
        hq₁_d (lt_trans h12 (lt_trans h23 h34)).ne
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.1] at hraw
      have hR1_lt : q₂ * q₃ * q₄ < q₄ ^ 3 := by
        have h23' : q₂ * q₃ < q₄ * q₄ := Nat.mul_lt_mul'' (lt_trans h23 h34) h34
        calc q₂ * q₃ * q₄ < q₄ * q₄ * q₄ := Nat.mul_lt_mul_of_pos_right h23' hq₄_p.pos
          _ = q₄ ^ 3 := by ring
      have hR1_r : ((q₂ * q₃ * q₄ : ℕ) : ℝ) < (q₄ : ℝ) ^ 3 := by exact_mod_cast hR1_lt
      calc (q₁ : ℝ) ^ 478 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 96 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega)
        _ < K (1 / 96) ^ 96 * ((q₂ * q₃ * q₄ : ℕ) : ℝ) ^ 97 := hraw
        _ < K (1 / 96) ^ 96 * ((q₄ : ℝ) ^ 3) ^ 97 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR1_r (Nat.cast_nonneg _) (by decide))
              (pow_pos hK96_pos 96)
        _ = K (1 / 96) ^ 96 * (q₄ : ℝ) ^ 291 := by rw [← pow_mul]
    have hq4_lt : (q₄ : ℝ) < M_q4 := elim_two_pow_lc4g1 (Nat.one_le_cast.mpr hq₄_p.one_le)
      (Nat.cast_pos.mpr hq₁_p.pos) hC₄_pos (pow_pos hK96_pos 96) (by decide) (by decide) (by decide)
      (by norm_num : 17474 + 96 * 291 = 95 * 478) hq4_95 hq1_478
    have hq4_nat : q₄ < Q_bd := Nat.cast_lt.mp (lt_trans hq4_lt hQ_bd)
    have hrad_le : radical P.index ≤ Q_bd ^ 4 := by
      rw [hrad.2.1]
      calc q₁ * q₂ * q₃ * q₄ ≤ Q_bd * Q_bd * Q_bd * Q_bd :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (le_trans (lt_trans h12 (lt_trans h23 h34)).le hq4_nat.le)
              (le_trans (lt_trans h23 h34).le hq4_nat.le))
              (le_trans h34.le hq4_nat.le)) hq4_nat.le
        _ = Q_bd ^ 4 := by ring
    have hlt_n := hB_rad n hodd hperf P hrad_le
    have hle_n : B_rad ≤ n := le_trans (le_max_right _ _) hBn
    omega
  have hq2_dvd_s : q₂ ∣ P.s := by
    by_contra hndvd2
    refine hs_lt_q1q4_contra (lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left h34 hq₁_p.pos))
    refine squarefree_le_of_prime_dvd_lc4g1 P.hs_pos P.hs_squarefree (Nat.mul_pos hq₁_p.pos hq₃_p.pos)
      fun r hr hrs ↦ ?_
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_lc4g1 P).ne'⟩
    rw [hpf] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact absurd hrs hndvd2
    · exact dvd_mul_left _ _
    · exact absurd hrs hndvd_s4
  have hq3_dvd_s : q₃ ∣ P.s := by
    by_contra hndvd3
    refine hs_lt_q1q4_contra (lt_of_le_of_lt ?_
      (Nat.mul_lt_mul_of_pos_left (lt_trans h23 h34) hq₁_p.pos))
    refine squarefree_le_of_prime_dvd_lc4g1 P.hs_pos P.hs_squarefree (Nat.mul_pos hq₁_p.pos hq₂_p.pos)
      fun r hr hrs ↦ ?_
    have hr_d : r ∈ P.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_lc4g1 P).ne'⟩
    rw [hpf] at hr_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_d
    rcases hr_d with rfl | rfl | rfl | rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact absurd hrs hndvd3
    · exact absurd hrs hndvd_s4
  have hind_one : ∀ q : ℕ, q.Prime → q ∣ P.s → P.m.factorization q = 1 →
      P.index.factorization q = 1 := fun q hqp hqs hmq1 ↦ by
    have hfs1 : 1 ≤ P.s.factorization q :=
      (hqp.dvd_iff_one_le_factorization P.hs_pos.ne').mp hqs
    have hfm : P.m.factorization q =
        P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply]
    have hfd : P.index.factorization q = P.s.factorization q + 2 * P.u.factorization q := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_pos P.hu_pos 2).ne', add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  have hind4 : P.index.factorization q₄ = 4 := by
    have h4 := (g1_structure_lc4g1 hodd hperf P hα1 hq₄_m hp_dvd hg1).2.2.2.2
    omega
  exact ⟨he2_1, he3_1, he1_4, hq2_dvd_s, hq3_dvd_s,
    hind_one q₂ hq₂_p hq2_dvd_s he2_1, hind_one q₃ hq₃_p hq3_dvd_s he3_1, hind4⟩

/-- **Theorem 4b (`ω(d) = 4, ALL g ≥ 1, q₀ = q₄, e₀ = 4` — Zero-`Poly` Collapse via Shared `191/96` Engine)**:
Under `EffectiveABCConjectureStmt K` and `TruncatedVojtaSigmaSurfaceStmt`, `hv_elim_g_general_k`
at `e₀ = 4, ε = 1 / 96` raised to `32` (`574 / 3 > 191`, `3 * 32 = 96`) feeds the exact same
`collapse_qmax_191_96_lc4g1` engine to force `e₂ = 1 ∧ e₃ = 1 ∧ 4 ≤ e₁` above `B` for ALL `g ≥ 1`! -/
theorem lock_c_omega_four_qmax_e0_four_all_g_collapse_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      P.m.factorization q₄ = 4 → B ≤ n →
      P.m.factorization q₂ = 1 ∧ P.m.factorization q₃ = 1 ∧ 4 ≤ P.m.factorization q₁ := by
  obtain ⟨C, hC_pos, hHV⟩ := hv_elim_g_general_k hTV 4 (by decide) (by norm_num : (0 : ℝ) < 1 / 96)
  let C₄ : ℝ := (12 * C ^ 2) ^ 32
  obtain ⟨B_col, hB_col⟩ := collapse_qmax_191_96_lc4g1 K hABC C₄ (by positivity) 4
  refine ⟨B_col, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd he4_4 hBn ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_m
  have hhv := hHV n hodd hperf P q₄ hα1 (by omega) hq₄_m he4_4 (he4_4 ▸ hp_dvd)
  rw [hrad.2.2.2.2.2] at hhv
  have hq4_191 : (q₄ : ℝ) ^ 191 ≤ C₄ * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 96 := by
    have h32 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg q₄) _) hhv 32
    rw [← Real.rpow_natCast ((q₄ : ℝ) ^ _) 32, ← Real.rpow_mul (Nat.cast_nonneg q₄),
      mul_pow, ← pow_mul] at h32
    have hL : (q₄ : ℝ) ^ 191 ≤
        (q₄ : ℝ) ^ (((2 * ((4 : ℕ) : ℝ) - 2 - 2 * (1 / 96 : ℝ)) * (32 : ℕ))) := by
      rw [← Real.rpow_natCast (q₄ : ℝ) 191]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq₄_p.one_le) (by norm_num)
    have hfin := le_trans hL h32
    simpa only [C₄, Nat.cast_mul, show 3 * 32 = 96 by decide] using hfin
  exact hB_col n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd (by omega) hq4_191 hBn

/-! ### Block 4 — `ω(d) = 4, e₃ = 2, 3 ≤ e₂` Closures for `q₀ = q₁` (ALL `g`) & `q₀ = q₂` (`g = 1`) -/

/-- **Theorem 5a (`ω(d) = 4, ALL g ≥ 1, q₀ = q₁, e₃ = 2, 3 ≤ e₂` — 100% Closed, `EffectiveABC` ALONE)**:
At `N = 96`: closes `5 ≤ e₂` directly (`w = [0, 3, 4, 8]`), `e₂ ∈ {3, 4} ∧ 24 ≤ e₁` directly via
`elim_g_abc96` (`w = [9, 66, 100, 200]`), and `e₂ ≤ 4 ∧ e₁ ≤ 23` via Nielsen (`nielBound 62`). -/
theorem lock_c_omega_four_all_g_q1_e3_two_e2_ge3_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₁ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) →
      P.m.factorization q₃ = 2 → 3 ≤ P.m.factorization q₂ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  let K96 : ℝ := K (1 / 96) ^ 96
  let K288 : ℝ := K (1 / 96) ^ 288
  let R₁ : ℝ := K96 ^ 3 * K96 ^ 4 * K96 ^ 8
  let R₂ : ℝ := K288 ^ 9 * K96 ^ 66 * K96 ^ 100 * K96 ^ 200
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R₁ R₂)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_e4 (max B_rad (nielBound_lc4g1 62)),
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₁_m hp_dvd he3_2 he2_3 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_m
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_ge2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₁ q₄ hα1 hrad.1 hq₁_m hp_dvd hq₄_d hq4_max
      (lt_trans h12 (lt_trans h23 h34)) he4_ge2) (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4g1 P hq₄_d).2; omega
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max R₁ R₂ →
      n < max B_e4 (max B_rad (nielBound_lc4g1 62)) := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq3_286 : (q₃ : ℝ) ^ 286 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₁_m hp_dvd
      hq₃_d (lt_trans h12 h23).ne'
    rw [he3_2, show (2 * 2 - 1) * 96 - 2 = 286 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hq4_94 : (q₄ : ℝ) ^ 94 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₁_m hp_dvd
      hq₄_d (lt_trans h12 (lt_trans h23 h34)).ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.2] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hq2_raw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₁_m hp_dvd
    hq₂_d h12.ne'
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, hrad.2.2.2.1] at hq2_raw
  by_cases he2_5 : 5 ≤ P.m.factorization q₂
  · have hq2_862 : (q₂ : ℝ) ^ 862 ≤ K96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 862 ≤ _)) hq2_raw
      simpa only [K96, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
      (w₁ := 0) (w₂ := 3) (w₃ := 4) (w₄ := 8)
      (u₁ := 1456) (u₂ := 35) (u₃ := 0) (m₁ := 1) (m₂ := 1) (m₃ := 42) (m₄ := 73)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_862)
      (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_max_left _ _)
  by_cases he1_24 : 24 ≤ P.m.factorization q₁
  · have hq1_4024 : (q₁ : ℝ) ^ 4024 ≤ K288 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
      have hraw := elim_g_abc96_lc4g1 K hABC hodd hperf P hα1 hq₁_m hp_dvd (by omega)
      rw [hrad.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 4024 ≤ _)) hraw
      simpa only [K288, Nat.cast_mul] using h1.le
    have hq2_478 : (q₂ : ℝ) ^ 478 ≤ K96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 97 := by
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 478 ≤ _)) hq2_raw
      simpa only [K96, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1
      (w₁ := 9) (w₂ := 66) (w₃ := 100) (w₄ := 200)
      (u₁ := 0) (u₂ := 172) (u₃ := 0) (m₁ := 714) (m₂ := 1) (m₃ := 7) (m₄ := 79)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ hq1_4024) (fun _ ↦ hq2_478) (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
    exact le_trans hlp (le_max_right _ _)
  have hn62 := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₁_m hp_dvd h12 h23 h34 hpf (E := 30) (by omega)
  rw [show 2 * 30 + 2 = 62 by decide] at hn62
  exact lt_of_lt_of_le hn62 (le_trans (le_max_right _ _) (le_max_right _ _))

/-- **Theorem 5b (`ω(d) = 4, g = 1, q₀ = q₂, e₃ = 2, 3 ≤ e₂` — 100% Closed, `EffectiveABC` ALONE)**:
Closes `15 ≤ e₂` at all `g` via `elim_g_abc96`, `5 ≤ e₂ ≤ 14` via `gb_g1` at `N = 96, δ = 1 / 192`,
and (Prober Guard #4) splits `e₂ = 4` (`5 ≤ e₁` at `N = 256, δ = 1 / 512` vs `e₁ ≤ 4` Nielsen) and
`e₂ = 3` (`15 ≤ e₁` at `N = 256, δ = 1 / 512` vs `e₁ ≤ 14` Nielsen `nielBound 42`)! -/
theorem lock_c_omega_four_g1_q2_e3_two_e2_ge3_closed_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₂ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) →
      eulerGeneratorCofactor P q₂ = 1 →
      P.m.factorization q₃ = 2 → 3 ≤ P.m.factorization q₂ → n < B := by
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨C_gb96, _, hGB96⟩ := gb_g1_pow_N_range_lc4g1 K hABC 14 96 (by decide)
  obtain ⟨C_gb256, _, hGB256⟩ := gb_g1_pow_N_range_lc4g1 K hABC 4 256 (by decide)
  let K96 : ℝ := K (1 / 96) ^ 96
  let K288 : ℝ := K (1 / 96) ^ 288
  let K256 : ℝ := K (1 / 256) ^ 256
  let R₁ : ℝ := K288 ^ 3 * K96 ^ 10 * K96 ^ 20
  let R₂ : ℝ := C_gb96 ^ 9 * K96 ^ 10 * K96 ^ 20
  let R₃ : ℝ := K256 ^ 12 * C_gb256 ^ 17 * K256 ^ 30 * K256 ^ 60
  let R₄ : ℝ := K256 ^ 2 * C_gb256 ^ 12 * K256 ^ 15 * K256 ^ 30
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max (max R₁ R₂) (max R₃ R₄))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_e4 (max B_rad (nielBound_lc4g1 42)),
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₂_m hp_dvd hg1 he3_2 he2_3 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_m
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  by_cases he4_ge2 : 2 ≤ P.m.factorization q₄
  · exact lt_of_lt_of_le (hB_e4 n hodd hperf P q₂ q₄ hα1 hrad.1 hq₂_m hp_dvd hq₄_d hq4_max
      (lt_trans h23 h34) he4_ge2) (le_max_left _ _)
  have he4_1 : P.m.factorization q₄ = 1 := by
    have := (prime_mem_m_of_mem_index_lc4g1 P hq₄_d).2; omega
  have hx1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_p.one_le
  have h12r : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr h12.le
  have h23r : (q₂ : ℝ) ≤ (q₃ : ℝ) := Nat.cast_le.mpr h23.le
  have h34r : (q₃ : ℝ) ≤ (q₄ : ℝ) := Nat.cast_le.mpr h34.le
  have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ) := by
    rw [hrad.2.1]; push_cast; ring
  have hclose_rad : (radical P.index : ℝ) ≤ max (max R₁ R₂) (max R₃ R₄) →
      n < max B_e4 (max B_rad (nielBound_lc4g1 42)) := fun hle ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_of_le_of_lt hle hR_nat))))
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hq3_286 : (q₃ : ℝ) ^ 286 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₂_m hp_dvd hq₃_d h23.ne'
    rw [he3_2, show (2 * 2 - 1) * 96 - 2 = 286 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.1] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  have hq4_94 : (q₄ : ℝ) ^ 94 ≤ K96 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 97 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 96 (by decide) hodd hperf P hα1 hq₂_m hp_dvd
      hq₄_d (lt_trans h23 h34).ne'
    rw [he4_1, show (2 * 1 - 1) * 96 - 2 = 94 by decide, show ((96 : ℕ) : ℝ) = 96 by norm_num,
      hrad.2.2.2.2.2] at hraw
    simpa only [K96, Nat.cast_mul] using hraw.le
  -- Branch 1: `15 ≤ e₂` (all `g`, via `elim_g_abc96`).
  by_cases he2_15 : 15 ≤ P.m.factorization q₂
  · have hq2_2332 : (q₂ : ℝ) ^ 2332 ≤ K288 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
      have hraw := elim_g_abc96_lc4g1 K hABC hodd hperf P hα1 hq₂_m hp_dvd (by omega)
      rw [hrad.2.2.2.1] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 2332 ≤ _)) hraw
      simpa only [K288, Nat.cast_mul] using h1.le
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
      (w₁ := 0) (w₂ := 3) (w₃ := 10) (w₄ := 20)
      (u₁ := 3784) (u₂ := 0) (u₃ := 0) (m₁ := 1) (m₂ := 302) (m₃ := 47) (m₄ := 37)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_2332) (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_max_left _ _) (le_max_left _ _))
  -- Branch 2: `5 ≤ e₂ ≤ 14` via `gb_g1` at `N = 96, δ = 1 / 192`.
  by_cases he2_5 : 5 ≤ P.m.factorization q₂
  · have hq2_767 : (q₂ : ℝ) ^ 767 ≤ C_gb96 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 96 := by
      have hraw := hGB96 (P.m.factorization q₂) (by omega) (by omega) n hodd hperf P q₂ hα1 hq₂_m rfl hp_dvd hg1
      rw [hrad.2.2.2.1] at hraw
      have h1 := le_trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by omega : 767 ≤ _)) hraw
      simpa only [Nat.cast_mul] using h1
    refine hclose_rad ?_; rw [hrad_r]
    have hlp := lp_dual4_ordered_bound_lc4g1 (A₁ := 1) (B₁ := 1) (C₁ := 1)
      (w₁ := 0) (w₂ := 9) (w₃ := 10) (w₄ := 20)
      (u₁ := 3775) (u₂ := 0) (u₃ := 0) (m₁ := 1) (m₂ := 218) (m₃ := 56) (m₄ := 46)
      hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ hq2_767) (fun _ ↦ hq3_286) (fun _ ↦ hq4_94)
    simp only [pow_zero, one_mul] at hlp
    exact le_trans hlp (le_trans (le_max_right _ _) (le_max_left _ _))
  -- Branches 3 & 4 (Prober Guard #4): `e₂ ∈ {3, 4}` at `N = 256, δ = 1 / 512`.
  have hq3_766 : (q₃ : ℝ) ^ 766 ≤ K256 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₄ : ℝ)) ^ 257 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₂_m hp_dvd hq₃_d h23.ne'
    rw [he3_2, show (2 * 2 - 1) * 256 - 2 = 766 by decide, show ((256 : ℕ) : ℝ) = 256 by norm_num,
      hrad.2.2.2.2.1] at hraw
    simpa only [K256, Nat.cast_mul] using hraw.le
  have hq4_254 : (q₄ : ℝ) ^ 254 ≤ K256 * ((q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ)) ^ 257 := by
    have hraw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₂_m hp_dvd
      hq₄_d (lt_trans h23 h34).ne'
    rw [he4_1, show (2 * 1 - 1) * 256 - 2 = 254 by decide, show ((256 : ℕ) : ℝ) = 256 by norm_num,
      hrad.2.2.2.2.2] at hraw
    simpa only [K256, Nat.cast_mul] using hraw.le
  have hq1_raw := abc_nongen_erase_rad_lc4g1 K hABC 256 (by decide) hodd hperf P hα1 hq₂_m hp_dvd hq₁_d h12.ne
  rw [show ((256 : ℕ) : ℝ) = 256 by norm_num, hrad.2.2.1] at hq1_raw
  by_cases he2_4 : P.m.factorization q₂ = 4
  · by_cases he1_5 : 5 ≤ P.m.factorization q₁
    · have hq1_2302 : (q₁ : ℝ) ^ 2302 ≤ K256 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 257 := by
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 2302 ≤ _)) hq1_raw
        simpa only [K256, Nat.cast_mul] using h1.le
      have hq2_1535 : (q₂ : ℝ) ^ 1535 ≤ C_gb256 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 256 := by
        have hraw := hGB256 4 (by decide) (by decide) n hodd hperf P q₂ hα1 hq₂_m he2_4 (he2_4 ▸ hp_dvd) hg1
        rw [show (2 * 4 - 2) * 256 - 1 = 1535 by decide, hrad.2.2.2.1] at hraw
        simpa only [Nat.cast_mul] using hraw
      refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1
        (w₁ := 12) (w₂ := 17) (w₃ := 30) (w₄ := 60)
        (u₁ := 0) (u₂ := 120) (u₃ := 0) (m₁ := 142) (m₂ := 1) (m₃ := 4) (m₄ := 94)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_2302) (fun _ ↦ hq2_1535) (fun _ ↦ hq3_766) (fun _ ↦ hq4_254)
      exact le_trans hlp (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hn42 := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₂_m hp_dvd h12 h23 h34 hpf (E := 20) (by omega)
      rw [show 2 * 20 + 2 = 42 by decide] at hn42
      exact lt_of_lt_of_le hn42 (le_trans (le_max_right _ _) (le_max_right _ _))
  · have he2_3eq : P.m.factorization q₂ = 3 := by omega
    by_cases he1_15 : 15 ≤ P.m.factorization q₁
    · have hq1_7422 : (q₁ : ℝ) ^ 7422 ≤ K256 * ((q₂ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 257 := by
        have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by omega : 7422 ≤ _)) hq1_raw
        simpa only [K256, Nat.cast_mul] using h1.le
      have hq2_1023 : (q₂ : ℝ) ^ 1023 ≤ C_gb256 * ((q₁ : ℝ) * (q₃ : ℝ) * (q₄ : ℝ)) ^ 256 := by
        have hraw := hGB256 3 (by decide) (by decide) n hodd hperf P q₂ hα1 hq₂_m he2_3eq (he2_3eq ▸ hp_dvd) hg1
        rw [show (2 * 3 - 2) * 256 - 1 = 1023 by decide, hrad.2.2.2.1] at hraw
        simpa only [Nat.cast_mul] using hraw
      refine hclose_rad ?_; rw [hrad_r]
      have hlp := lp_dual4_ordered_bound_lc4g1
        (w₁ := 2) (w₂ := 12) (w₃ := 15) (w₄ := 30)
        (u₁ := 0) (u₂ := 0) (u₃ := 0) (m₁ := 207) (m₂ := 197) (m₃ := 194) (m₄ := 179)
        hx1 h12r h23r h34r (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun _ ↦ hq1_7422) (fun _ ↦ hq2_1023) (fun _ ↦ hq3_766) (fun _ ↦ hq4_254)
      exact le_trans hlp (le_trans (le_max_right _ _) (le_max_right _ _))
    · have hn42 := niel_bound_pf4_lc4g1 hodd hperf P hα1 hq₂_m hp_dvd h12 h23 h34 hpf (E := 20) (by omega)
      rw [show 2 * 20 + 2 = 42 by decide] at hn42
      exact lt_of_lt_of_le hn42 (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Block 5 — `ω(d) = 4, g = 1` Master Synthesis (`EffectiveABC` ALONE) & Anti-Spoof Filter -/

/-- **Theorem 6 (`lock_c_omega_four_g1_master_synthesis` — `EffectiveABC` ALONE)**:
Clean capstone bundling ALL `ω(d) = 4, g = 1` zero-`Poly` closures under `EffectiveABCConjectureStmt K`
ALONE (ZERO `hTV`, ZERO `Poly`, ZERO `JRB`): above an explicit `B`, every `P.α = 1, ω(d) = 4, g = 1`
odd perfect number satisfies `¬ (q₀ ∣ P.s)` and collapses into one of 4 ultra-thin residual walls
across all 4 generator positions `q₀ ∈ {q₁, q₂, q₃, q₄}`. -/
theorem lock_c_omega_four_g1_master_synthesis
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      eulerGeneratorCofactor P q₀ = 1 → B ≤ n →
      ¬ (q₀ ∣ P.s) ∧
      ((q₀ = q₄ ∧
         (P.m.factorization q₄ = 1 ∨
          (P.m.factorization q₄ = 2 ∧ P.m.factorization q₂ = 1 ∧ P.m.factorization q₃ = 1 ∧
           4 ≤ P.m.factorization q₁ ∧ q₂ ∣ P.s ∧ q₃ ∣ P.s ∧
           P.index.factorization q₂ = 1 ∧ P.index.factorization q₃ = 1 ∧
           P.index.factorization q₄ = 4))) ∨
       (q₀ = q₃ ∧ P.m.factorization q₄ = 1 ∧
         (P.m.factorization q₃ = 1 ∨ (P.m.factorization q₃ = 2 ∧ P.m.factorization q₂ ≤ 3))) ∨
       (q₀ = q₂ ∧ P.m.factorization q₄ = 1 ∧
         (P.m.factorization q₃ = 1 ∨ (P.m.factorization q₃ = 2 ∧ P.m.factorization q₂ ≤ 2))) ∨
       (q₀ = q₁ ∧ P.m.factorization q₄ = 1 ∧
         (P.m.factorization q₃ = 1 ∨ (P.m.factorization q₃ = 2 ∧ P.m.factorization q₂ ≤ 2)))) := by
  obtain ⟨B_q4_ge3, hB_q4_ge3⟩ := lock_c_parametric_k_qmax_g1_k_add_two_of_effective_abc K hABC 4 (by decide)
  obtain ⟨B_q4_2, hB_q4_2⟩ := lock_c_omega_four_g1_qmax_e0_two_collapse_of_effective_abc K hABC
  obtain ⟨B_e4, hB_e4⟩ := lock_c_omega_four_nonmax_emax_ge2_closed_of_effective_abc K hABC
  obtain ⟨B_q3_ge3, hB_q3_ge3⟩ := lock_c_omega_four_g1_q3_e3_ge3_closed_of_effective_abc K hABC
  obtain ⟨B_q3_2, hB_q3_2⟩ := lock_c_omega_four_g1_q3_e3_two_e2_ge4_closed_of_effective_abc K hABC
  obtain ⟨B_q12_ge3, hB_q12_ge3⟩ := lock_c_omega_four_q1_q2_e3_ge3_closed_of_effective_abc K hABC
  obtain ⟨B_q1_2, hB_q1_2⟩ := lock_c_omega_four_all_g_q1_e3_two_e2_ge3_closed_of_effective_abc K hABC
  obtain ⟨B_q2_2, hB_q2_2⟩ := lock_c_omega_four_g1_q2_e3_two_e2_ge3_closed_of_effective_abc K hABC
  set B : ℕ := max (max (max B_q4_ge3 B_q4_2) (max B_e4 B_q3_ge3))
    (max (max B_q3_2 B_q12_ge3) (max B_q1_2 B_q2_2))
  refine ⟨B, fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 hBn ↦ ?_⟩
  have hndvd_s := (g1_structure_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd hg1).2.2.1
  refine ⟨hndvd_s, ?_⟩
  have hrad := rad_div_pf4_all_lc4g1 P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have he3_pos : 1 ≤ P.m.factorization q₃ := (prime_mem_m_of_mem_index_lc4g1 P hq₃_d).2
  have he4_pos : 1 ≤ P.m.factorization q₄ := (prime_mem_m_of_mem_index_lc4g1 P hq₄_d).2
  have hq4_max : ∀ q ∈ P.index.primeFactors, q ≤ q₄ := fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> omega
  have hq₀_d := q0_mem_index_pf_lc4g1 hodd hperf P hα1 hq₀_m hp_dvd
  rw [hpf] at hq₀_d; simp only [Finset.mem_insert, Finset.mem_singleton] at hq₀_d
  rcases hq₀_d with hq0_eq | hq0_eq | hq0_eq | hq0_eq
  · -- `q₀ = q₁`
    subst hq0_eq
    right; right; right
    have h12_res := (hB_q12_ge3 n hodd hperf P q₀ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd
      (Or.inl rfl)).2 (by omega)
    refine ⟨rfl, h12_res.1, ?_⟩
    rcases (by omega : P.m.factorization q₃ = 1 ∨ P.m.factorization q₃ = 2) with h1 | h2
    · exact Or.inl h1
    · right; refine ⟨h2, ?_⟩
      by_contra hgt2
      have hlt := hB_q1_2 n hodd hperf P q₀ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd h2 (by omega)
      omega
  · -- `q₀ = q₂`
    subst hq0_eq
    right; right; left
    have h12_res := (hB_q12_ge3 n hodd hperf P q₁ q₀ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd
      (Or.inr rfl)).2 (by omega)
    refine ⟨rfl, h12_res.1, ?_⟩
    rcases (by omega : P.m.factorization q₃ = 1 ∨ P.m.factorization q₃ = 2) with h1 | h2
    · exact Or.inl h1
    · right; refine ⟨h2, ?_⟩
      by_contra hgt2
      have hlt := hB_q2_2 n hodd hperf P q₁ q₀ q₃ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 h2 (by omega)
      omega
  · -- `q₀ = q₃`
    subst hq0_eq
    right; left
    have he4_1 : P.m.factorization q₄ = 1 := by
      by_contra hne1
      have hlt := hB_e4 n hodd hperf P q₀ q₄ hα1 hrad.1 hq₀_m hp_dvd hq₄_d hq4_max h34 (by omega)
      omega
    have he3_le2 : P.m.factorization q₀ ≤ 2 := by
      by_contra hgt2
      have hlt := hB_q3_ge3 n hodd hperf P q₁ q₂ q₀ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 (by omega)
      omega
    refine ⟨rfl, he4_1, ?_⟩
    rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2) with h1 | h2
    · exact Or.inl h1
    · right; refine ⟨h2, ?_⟩
      by_contra hgt3
      have hlt := hB_q3_2 n hodd hperf P q₁ q₂ q₀ q₄ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 h2 (by omega)
      omega
  · -- `q₀ = q₄`
    subst hq0_eq
    left
    have he4_le2 : P.m.factorization q₀ ≤ 2 := by
      by_contra hgt2
      have hlt := hB_q4_ge3 n hodd hperf P q₀ hα1 hrad.1 hq₀_m hp_dvd hg1 hq4_max (by omega)
      omega
    refine ⟨rfl, ?_⟩
    rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2) with h1 | h2
    · exact Or.inl h1
    · right
      have hcol := hB_q4_2 n hodd hperf P q₁ q₂ q₃ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd hg1 h2 (by omega)
      exact ⟨h2, hcol⟩

/-- **Theorem 7 (`descartes_and_voight_omega4_g1_e0_four_filter` — Anti-Spoof & Exact `ℕ` Margins)**:
Certifies Descartes' spoof (`22021 = 19^2 * 61`), Voight's negative spoof (`-127`), Hirzebruch
self-intersections (`8, 12`), Prober Guard #3 (`95 * 478 - 96 * 291 = 17474` vs `e₁ = 2` trap
`95 * 286 < 96 * 291`), Prober Guard #4 (`N = 256` weights for `q₀ = q₂, e₂ ∈ {3, 4}`), shared
`191 / 96` HV margin (`574 > 3 * 191`), and ALL 18 ordered LP margin certificates. -/
theorem descartes_and_voight_omega4_g1_e0_four_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
    hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 ∧
    -- Prober Guard #3 & shared `191/96` HV margin
    (95 * 478 - 96 * 291 = 17474 ∧ 95 * 286 < 96 * 291 ∧ 3 * 191 < 574) ∧
    -- `q₀ = q₃` (`3 ≤ e₃` & `e₃ = 2, 4 ≤ e₂`) LP certificates
    ((82 + 10 * 97 + 3688 = 3 * 1580 ∧ 67 + 3 * 291 = 10 * 94) ∧
     (1 + 1 * 97 + 340 = 12 * 35 + 18 ∧ 4 + 12 * 6 + 18 = 1 * 94) ∧
     (29 + 2 * 97 + 15 * 97 + 2918 = 12 * 383 ∧ 64 + 2 * 97 + 12 * 96 = 15 * 94) ∧
     (374 + 1 * 96 + 3 * 97 + 485 = 1 * 1246 ∧ 83 + 1 * 97 + 1 * 96 + 6 = 3 * 94) ∧
     (1477 + 13 * 256 + 20 * 257 + 10011 = 6 * 3326 ∧ 170 + 6 * 257 + 13 * 256 + 40 = 20 * 254) ∧
     (173 + 15 * 257 + 40 * 256 + 60 * 257 = 4 * 7422 ∧ 117 + 4 * 257 + 15 * 257 + 40 * 256 = 60 * 254)) ∧
    -- Shared `191 x₄ ≤ 96(x₁ + x₂ + x₃)` 6-subcase LP certificates
    ((1 + 1 * 96 + 388 = 1 * 478 + 7 ∧ 87 + 1 * 97 + 7 = 1 * 191) ∧
     (1 + 1 * 97 + 3 * 96 + 781 = 4 * 286 + 23 ∧ 65 + 1 * 97 + 4 * 97 + 23 = 3 * 191) ∧
     (178 + 2 * 97 + 3 * 96 + 774 = 3 * 478 ∧ 80 + 3 * 97 + 2 * 97 + 8 = 3 * 191) ∧
     (1 + 3 * 96 + 386 = 1 * 670 + 5 ∧ 85 + 1 * 97 + 391 = 3 * 191) ∧
     (1 + 2 * 97 + 12 * 96 + 104 = 3 * 478 + 17 ∧ 152 + 2 * 97 + 3 * 97 + 1655 = 12 * 191) ∧
     (624 + 30 * 97 + 80 * 96 = 9 * 1246 ∧ 33 + 9 * 97 + 30 * 97 + 11464 = 80 * 191)) ∧
    -- `q₀ = q₁` (ALL `g`) & `q₀ = q₂` (`g = 1`, Prober Guard #4) LP certificates
    ((42 + 3 * 97 + 8 * 97 + 35 = 4 * 286 ∧ 73 + 3 * 97 + 4 * 97 = 8 * 94) ∧
     (714 + 66 * 97 + 100 * 97 + 200 * 97 = 9 * 4024 ∧ 79 + 9 * 291 + 66 * 97 + 100 * 97 = 200 * 94) ∧
     (302 + 10 * 97 + 20 * 97 + 3784 = 3 * 2332 ∧ 37 + 3 * 291 + 10 * 97 = 20 * 94) ∧
     (218 + 10 * 97 + 20 * 97 + 3775 = 9 * 767 ∧ 46 + 9 * 96 + 10 * 97 = 20 * 94) ∧
     (142 + 17 * 256 + 30 * 257 + 60 * 257 = 12 * 2302 ∧ 94 + 12 * 257 + 17 * 256 + 30 * 257 = 60 * 254) ∧
     (207 + 12 * 256 + 15 * 257 + 30 * 257 = 2 * 7422 ∧ 179 + 2 * 257 + 12 * 256 + 15 * 257 = 30 * 254)) := by
  have h := descartes_and_voight_hirzebruch_filter
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Strategy.Proofs
