module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions
public import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockCAlphaOneStrata
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.LockCOmegaFourNuclearZeroPolyClosure
import Strategy.Proofs.LockCOmegaFourQminAndQ3ZeroPoly
import Strategy.Proofs.LockCOmegaGeThreeTight
import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Lock C (`ω(d) = 4`) — Final Pockets Zero-`Poly`, Zero-`JRB`, Zero-`hTV` Closures

Formalizes in Lean `v4.37.0` + Mathlib `v4.37.0` (100% kernel-checked, zero open placeholders,
zero custom axioms, zero new global typeclass instances [`IMP-06`], strictly anti-`IMP-12`,
zero warnings), using ONLY `EffectiveABCConjectureStmt` and `FourTermABCConjectureStmt`
(ZERO `Poly`, ZERO `JRB`, ZERO `hTV`):

1. **`lock_c_omega_four_all_g_q1_q2_both_hit_and_q2_ndvd_closed_of_abc`** (`EffectiveABC` ALONE,
   ALL `g ≥ 1`): closes `q₀ = q₁` with `q₃ * q₄ ∣ σ(q₂^(2e₂))`, and `q₀ = q₂` with non-reciprocal
   `Φ₃`, `q₃ * q₄ ∣ σ(q₁^(2e₁))`, or `¬(q₂ ∣ σ(q₃²)) ∧ ¬(q₂ ∣ σ(q₄²))` via M1 (`6662646 > 0`,
   `175218 > 0`), M2 (arbitrary-`A` miracle identity at `N = 500`), and M3 (`6708645 > 0`).
2. **`lock_c_omega_four_pocket1_q4_e4_one_two_hit_of_four_term_abc`** (`EffectiveABC + FourTermABC`,
   ALL `g ≥ 1`): closes Pocket (I) `q₀ = q₄, e₄ = 1` when two primes `a, b ∈ {q₁, q₂, q₃}` with
   `14 ≤ e_a, e_b` both satisfy `q₄ ∣ σ(a^(2e_a))` and `q₄ ∣ σ(b^(2e_b))` (margin `188830 > 0`).
3. **`lock_c_omega_four_pocket1_q4_g1_bounded_triple_closed_of_abc`** (`EffectiveABC` ALONE):
   closes Pocket (I) `q₀ = q₄, g = 1, e₄ = 1` for EVERY bounded triple `q₁ * q₂ * q₃ ≤ M₃` via
   a self-contained `g = 1` specialization (`r² ∣ h ⇒ r ≤ 31 ⇒ q₄ ≤ 993`) and `EffectiveABC(1/6)`
   on `(2 * q₄ + 1)^2 + 7 = 8 * P.s * P.v^2`.
4. **`lock_c_omega_four_pocket2c_q3_anatomy_and_two_hit_closed`**:
   - Part 1 (**100% unconditional**, pure `ℕ`): at `q₀ = q₃, g = 1, e₃ = e₄ = 1`, forces
     `q₄ ∣ σ(q₁^(2e₁)) * σ(q₂^(2e₂))` via `15(q₃² + q₃ + 2) < 16(q₃ + 1)²` and
     `3(q₃² + q₃ + 2) < 4(q₃ + 2)²`.
   - Part 2 (`EffectiveABC + FourTermABC`, ALL `g ≥ 1`): closes `¬(q₃ ∣ σ(q₄²))` and the two-hit
     `q₃`-avoiding subcase (`c = 1`, margin `1310 > 0`).
5. **`descartes_and_voight_omega4_final_pockets_filter`**: pure-`ℕ`/`ℤ` anti-spoof (`descartesSpoof`,
   `voightSpoof`) and exact elimination margin certificate.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Arithmetic, Factorization, `abc`, and Elimination Helpers (`_lc4f`) -/

private theorem m_pos_lc4f {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lc4f {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem radical_pos_lc4f (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_lc4f {a M : ℕ} (hM : 0 < M)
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

private theorem odd_of_dvd_odd_lc4f {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_ge3_of_mem_m_lc4f {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hqo : Odd q := odd_of_dvd_odd_lc4f hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_n)
  have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega

private theorem prime_mem_m_of_mem_index_lc4f {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_lc4f P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_lc4f P).ne').mp hqm⟩

private theorem sigma_prime_pow_pos_lc4f {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem sigma_one_prime_sq_lc4f {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one]
  ring

private theorem sigma_lt_two_pow_lc4f {q k : ℕ} (hq : q.Prime) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) := by
    have hL : (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1 := by omega
    rw [hL, pow_succ]
    have hqle : q ≤ 2 * (q - 1) := by omega
    calc q ^ k * q - 1 < q ^ k * q :=
          Nat.sub_lt (Nat.mul_pos (pow_pos hq.pos _) hq.pos) Nat.zero_lt_one
      _ ≤ q ^ k * (2 * (q - 1)) := Nat.mul_le_mul_left _ hqle
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_dvd_index_of_ne_lc4f
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hne : q ≠ q₀) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
  obtain ⟨q₀', _, _, hrest⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have heq : q₀ = q₀' := hrest.1 q₀ hq₀_m hp_dvd
  rw [← heq] at hrest
  exact hrest.2.2.2.1 q hq_m hne

private theorem sigma_prod_dvd_index_lc4f
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (S : Finset ℕ) (hS : S ⊆ P.m.primeFactors.erase q₀) :
    (∏ w ∈ S, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.index := by
  set g : ℕ := eulerGeneratorCofactor P q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  obtain ⟨_, _, _, _, hd_eq_gσ, _⟩ :=
    alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  have hS_m₀ : S ⊆ m₀.primeFactors := by rwa [hm₀_pf]
  have hσm0_prod : σ 1 (m₀ ^ 2) = ∏ w ∈ m₀.primeFactors, σ 1 (w ^ (2 * m₀.factorization w)) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm₀_pos.ne'), Nat.primeFactors_pow m₀ (by decide)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hcongr : ∏ w ∈ S, σ 1 (w ^ (2 * P.m.factorization w)) =
      ∏ w ∈ S, σ 1 (w ^ (2 * m₀.factorization w)) :=
    Finset.prod_congr rfl fun w hw ↦ by rw [hm₀_fact w (hS_m₀ hw)]
  rw [hcongr, hd_eq_gσ]
  exact dvd_mul_of_dvd_right (hσm0_prod ▸ Finset.prod_dvd_prod_of_subset _ _ _ hS_m₀) g

private theorem index_eq_prod_sigma_of_g1_lc4f
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1) :
    P.index = ∏ w ∈ P.m.primeFactors.erase q₀, σ 1 (w ^ (2 * P.m.factorization w)) := by
  set m₀ : ℕ := nonGeneratorPart P q₀
  obtain ⟨_, _, _, _, hd_eq_gσ, _⟩ :=
    alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀_m hp_dvd
  rw [hg1, one_mul] at hd_eq_gσ
  rw [hd_eq_gσ, sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm₀_pos.ne'),
    Nat.primeFactors_pow m₀ (by decide)]
  rw [← hm₀_pf]
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul, hm₀_fact w hw]

private theorem factorization_eq_prod2_lc4f {x a b : ℕ} (hx : 0 < x) (hab : a ≠ b)
    (hsub : ∀ r, r.Prime → r ∣ x → r = a ∨ r = b) :
    x = a ^ x.factorization a * b ^ x.factorization b := by
  have hpf_sub : x.primeFactors ⊆ {a, b} := fun r hr ↦ by
    have := hsub r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hprod : ∏ r ∈ ({a, b} : Finset ℕ), r ^ x.factorization r = x := by
    rw [← Finset.prod_subset hpf_sub (fun r _ hr ↦ by
      have : x.factorization r = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, pow_zero])]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hab),
    Finset.prod_singleton] at hprod
  exact hprod.symm

private theorem factorization_eq_prod3_lc4f {x a b c : ℕ} (hx : 0 < x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : ∀ r, r.Prime → r ∣ x → r = a ∨ r = b ∨ r = c) :
    x = a ^ x.factorization a * b ^ x.factorization b * c ^ x.factorization c := by
  have hpf_sub : x.primeFactors ⊆ {a, b, c} := fun r hr ↦ by
    have := hsub r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hprod : ∏ r ∈ ({a, b, c} : Finset ℕ), r ^ x.factorization r = x := by
    rw [← Finset.prod_subset hpf_sub (fun r _ hr ↦ by
      have : x.factorization r = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, pow_zero])]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
    Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hbc),
    Finset.prod_singleton] at hprod
  linarith [hprod]

private theorem rad_div_pf4_all_lc4f {n q₁ q₂ q₃ q₄ : ℕ} (P : OddPerfectParams n)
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

private theorem two_unb_q1_q2_of_e3_e4_one_lc4f {f : ℕ → ℕ} {q₁ q₂ q₃ q₄ E : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hE1 : 1 ≤ E)
    (he3 : f q₃ = 1) (he4 : f q₄ = 1)
    (h : ∃ a ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ),
      ∃ b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ).erase a, E < f a ∧ E < f b) :
    E < f q₁ ∧ E < f q₂ := by
  obtain ⟨a, ha, b, hb, hfa, hfb⟩ := h
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hb' : b ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ) := Finset.mem_of_mem_erase hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    first | exact ⟨hfa, hfb⟩ | exact ⟨hfb, hfa⟩ | omega

private theorem real_le_pow_lc4f {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private theorem pow_mul_pow_eq_lc4f {x : ℝ} {a b c : ℕ} (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by
  rw [← pow_add, h]

private theorem pow_pow_eq_lc4f {x : ℝ} {a b c : ℕ} (h : a * b = c) :
    (x ^ a) ^ b = x ^ c := by
  rw [← pow_mul, h]

private theorem abc_nat_pow_lc4f (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ)
    {a b c R : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) (hcop : Nat.Coprime a b)
    (hrad : radical (a * b * c) ≤ R) (hN : 0 < N) :
    (c : ℝ) ^ N < K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1) := by
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hN_rpos
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) hε_pos).1
  have habc_r := (hABC (1 / (N : ℝ)) hε_pos).2 a b c ha hb habc hcop
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (radical_pos_lc4f (a * b * c)) hrad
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

private theorem abc_sigma_prime_pow_rad_lc4f
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (N : ℕ) (hN : 2 ≤ N)
    (q e M_rad : ℕ) (hq : q.Prime) (he : 1 ≤ e) (hM : 0 < M_rad)
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (2 * e)) → r ∣ M_rad) :
    (q : ℝ) ^ ((2 * e - 1) * N - 2) < K (1 / (N : ℝ)) ^ N * (M_rad : ℝ) ^ (N + 1) := by
  have hσ_pos := sigma_prime_pow_pos_lc4f hq (2 * e)
  have hqm1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrad_le : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤ q ^ 2 * M_rad := by
    have hstep : radical (1 * ((q - 1) * σ 1 (q ^ (2 * e))) * q ^ (2 * e + 1)) ≤
        (q - 1) * q * M_rad := by
      refine radical_le_of_prime_dvd_lc4f (Nat.mul_pos (Nat.mul_pos hqm1_pos hq.pos) hM)
        fun r hr hpd ↦ ?_
      rw [one_mul] at hpd
      rcases hr.dvd_mul.mp hpd with h1 | hpow
      · rcases hr.dvd_mul.mp h1 with hqm1 | hσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqm1 _) _
        · exact dvd_mul_of_dvd_right (hdiv r hr hσ) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpow) _) _
    refine le_trans hstep (Nat.mul_le_mul_right M_rad ?_)
    rw [sq]; exact Nat.mul_le_mul_right q (Nat.sub_le q 1)
  have habc := abc_nat_pow_lc4f K hABC N Nat.one_pos (Nat.mul_pos hqm1_pos hσ_pos)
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

private theorem abc_nongen_erase_rad_lc4f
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
    Nat.div_pos (Nat.le_of_dvd (radical_pos_lc4f P.index) hq_dvd_rad) hq_p.pos
  have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4f hodd hperf P hα1 hq₀_m hp_dvd
    (prime_mem_m_of_mem_index_lc4f P hq_d).1 hne
  exact abc_sigma_prime_pow_rad_lc4f K hABC N hN q (P.m.factorization q) (radical P.index / q)
    hq_p (prime_mem_m_of_mem_index_lc4f P hq_d).2 hR_pos fun r hr hrσ ↦ by
      have hcop := coprime_prime_sigma_one_prime_pow hq_p (2 * P.m.factorization q)
      have hr_ne : r ≠ q := fun h ↦ by
        subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ_dvd, (index_pos_lc4f P).ne'⟩
      have hr_rad : r ∣ q * (radical P.index / q) :=
        hrad_eq.symm ▸ Finset.dvd_prod_of_mem (fun x ↦ x) hrd
      exact ((Nat.coprime_primes hr hq_p).mpr hr_ne).dvd_of_dvd_mul_left hr_rad

private theorem elim_g_abc96_lc4f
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

private theorem elim_two_pow_lc4f {x y C₁ C₂ : ℝ} {a b c d m : ℕ}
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
  exact lt_of_le_of_lt (real_le_pow_lc4f hx hm) (lt_of_mul_lt_mul_right hcomb (pow_nonneg hx0.le _))

private theorem subst_pow_lc4f {x y z C₁ C₂ : ℝ} {a b c d e f m : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (heq : m + c * e = a * d)
    (h1 : x ^ a < C₁ * y ^ b * z ^ c)
    (h2 : z ^ d < C₂ * x ^ e * y ^ f) :
    x ^ m < C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f) := by
  have hp1 := pow_lt_pow_left₀ h1 (pow_nonneg hx.le a) (by omega : d ≠ 0)
  have hp2 := pow_lt_pow_left₀ h2 (pow_nonneg hz.le d) (by omega : c ≠ 0)
  have hcomb : x ^ m * x ^ (c * e) < (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
    have hL : x ^ m * x ^ (c * e) = (x ^ a) ^ d := by rw [← pow_add, heq, pow_mul]
    have hM : (C₁ * y ^ b * z ^ c) ^ d = C₁ ^ d * y ^ (b * d) * (z ^ d) ^ c := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c d]
    have hR : C₁ ^ d * y ^ (b * d) * (C₂ * x ^ e * y ^ f) ^ c =
        (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc C₁ ^ d * y ^ (b * d) * (C₂ ^ c * x ^ (e * c) * y ^ (f * c))
          = (C₁ ^ d * C₂ ^ c * (y ^ (b * d) * y ^ (f * c))) * x ^ (e * c) := by ring
        _ = (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := by
            rw [← pow_add, mul_comm f c, mul_comm e c]
    calc x ^ m * x ^ (c * e) = (x ^ a) ^ d := hL
      _ < (C₁ * y ^ b * z ^ c) ^ d := hp1
      _ = C₁ ^ d * y ^ (b * d) * (z ^ d) ^ c := hM
      _ < C₁ ^ d * y ^ (b * d) * (C₂ * x ^ e * y ^ f) ^ c :=
          mul_lt_mul_of_pos_left hp2 (mul_pos (pow_pos hC₁ d) (pow_pos hy (b * d)))
      _ = (C₁ ^ d * C₂ ^ c * y ^ (b * d + c * f)) * x ^ (c * e) := hR
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg hx.le _)

/-! ### Block 1 — M1–M3 & Public Theorem 1 (`EffectiveABC` ALONE, ALL `g ≥ 1`) -/

private theorem recip_phi3_delta_bound_lc4f {q₃ q₄ M : ℕ} (hq3 : 3 ≤ q₃) (h34 : q₃ < q₄)
    (hM : M * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1)) :
    q₃ * q₄ < M ∧ M - q₃ * q₄ < 3 * q₄ ∧ M < 2 * (q₃ * q₄) := by
  have hq3_pos : 0 < q₃ := by omega
  have hq4_pos : 0 < q₄ := by omega
  have hgt : q₃ * q₄ * (q₃ * q₄) < M * (q₃ * q₄) := by
    calc q₃ * q₄ * (q₃ * q₄) < (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by nlinarith
      _ = M * q₃ * q₄ := hM.symm
      _ = M * (q₃ * q₄) := by ring
  have hltM : q₃ * q₄ < M := Nat.lt_of_mul_lt_mul_right hgt
  have hΔ_lt : M - q₃ * q₄ < 3 * q₄ := by
    have hmul : (M - q₃ * q₄) * (q₃ * q₄) < (3 * q₄) * (q₃ * q₄) := by
      have hL : (M - q₃ * q₄) * (q₃ * q₄) =
          q₃ ^ 2 * q₄ + q₃ * q₄ ^ 2 + q₃ ^ 2 + q₃ * q₄ + q₄ ^ 2 + q₃ + q₄ + 1 := by
        zify [hltM.le]
        have hMz : (M : ℤ) * (q₃ : ℤ) * (q₄ : ℤ) =
            ((q₃ : ℤ) ^ 2 + q₃ + 1) * ((q₄ : ℤ) ^ 2 + q₄ + 1) := by exact_mod_cast hM
        linarith
      rw [hL]
      have h1 : q₃ ^ 2 * q₄ < q₃ * q₄ ^ 2 := by nlinarith
      have h2 : q₃ ^ 2 + q₃ * q₄ + q₄ ^ 2 + q₃ + q₄ + 1 < q₃ * q₄ ^ 2 := by nlinarith
      nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hM_lt2 : M < 2 * (q₃ * q₄) := by
    have h3q4 : 3 * q₄ ≤ q₃ * q₄ := Nat.mul_le_mul_right q₄ hq3
    omega
  exact ⟨hltM, hΔ_lt, hM_lt2⟩

/-- **M1 (`q2_recip_forced_lc4f`)**: Under `q₂ ^ 5049 < C₂ * (q₃ * q₄) ^ 291` with `e₃ = e₄ = 1`
and `q₀ ∈ {q₁, q₂}`, both non-reciprocal cases `¬ (q₄ ∣ σ(q₃²))` (`10683684 - 4021038 = 6662646 > 0`)
and `¬ (q₃ ∣ σ(q₄²))` (`232254 - 57036 = 175218 > 0`) explicitly bound `radical P.index`. -/
private theorem q2_recip_forced_lc4f
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (C₂ : ℝ) (hC₂_pos : 0 < C₂)
    {n q₁ q₂ q₃ q₄ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq0_12 : q₀ = q₁ ∨ q₀ = q₂)
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1)
    (hq2_bd : (q₂ : ℝ) ^ 5049 < C₂ * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291)
    (hnonrecip : ¬ (q₄ ∣ σ 1 (q₃ ^ 2)) ∨ ¬ (q₃ ∣ σ 1 (q₄ ^ 2))) :
    let K48 := K (1 / 48) ^ 48
    let M_nr1 := C₂ ^ 2116 * (K48 ^ 141) ^ 291
    let R_nr1 := (K48 ^ 95 * M_nr1 ^ 9310) ^ 4
    let M_nr2 := C₂ ^ 46 * (K48 ^ 2) ^ 291
    let R_nr2 := (K48 * M_nr2 ^ 98) ^ 4
    (radical P.index : ℝ) < max R_nr1 R_nr2 := by
  intro K48 M_nr1 R_nr1 M_nr2 R_nr2
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq3_ne0 : q₃ ≠ q₀ := by rcases hq0_12 with rfl | rfl <;> omega
  have hq4_ne0 : q₄ ≠ q₀ := by rcases hq0_12 with rfl | rfl <;> omega
  have hσ3_dvd : σ 1 (q₃ ^ 2) ∣ P.index := by
    have h := sigma_prime_pow_dvd_index_of_ne_lc4f hodd hperf P hα1 hq₀_m hp_dvd
      (prime_mem_m_of_mem_index_lc4f P hq₃_d).1 hq3_ne0
    rwa [he3_1, mul_one] at h
  have hσ4_dvd : σ 1 (q₄ ^ 2) ∣ P.index := by
    have h := sigma_prime_pow_dvd_index_of_ne_lc4f hodd hperf P hα1 hq₀_m hp_dvd
      (prime_mem_m_of_mem_index_lc4f P hq₄_d).1 hq4_ne0
    rwa [he4_1, mul_one] at h
  have h12_sq : ((q₁ * q₂ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 := by
    have : q₁ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
    exact_mod_cast this
  have hrad_lt4 : (radical P.index : ℝ) < (q₄ : ℝ) ^ 4 := by
    have h : radical P.index < q₄ ^ 4 := by
      rw [hrad.2.1]
      have h1 : q₁ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' (lt_trans h12 (lt_trans h23 h34)) (lt_trans h23 h34)
      have h2 : q₁ * q₂ * q₃ < q₄ * q₄ * q₄ := Nat.mul_lt_mul'' h1 h34
      calc q₁ * q₂ * q₃ * q₄ < (q₄ * q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h2 hq₄_p.pos
        _ = q₄ ^ 4 := by ring
    exact_mod_cast h
  rcases hnonrecip with hnd4 | hnd3
  · -- Subcase 1: `¬ (q₄ ∣ σ(q₃²))` (`10683684 - 4021038 = 6662646 > 0`).
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have hq3_46 : (q₃ : ℝ) ^ 46 < K48 * (q₂ : ℝ) ^ 98 := by
      have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₃ 1 (q₁ * q₂) hq₃_p
        (by decide) (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
          rw [mul_one] at hrσ
          have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
          have hr_ne3 : r ≠ q₃ := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hr_ne4 : r ≠ q₄ := fun h ↦ hnd4 (h ▸ hrσ)
          have hrd : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ3_dvd, (index_pos_lc4f P).ne'⟩
          rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
          rcases hrd with rfl | rfl | rfl | rfl
          · exact dvd_mul_right r q₂
          · exact dvd_mul_left r q₁
          · exact absurd rfl hr_ne3
          · exact absurd rfl hr_ne4
      rw [show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
        show 48 + 1 = 49 by decide] at hraw
      calc (q₃ : ℝ) ^ 46 < K48 * ((q₁ * q₂ : ℕ) : ℝ) ^ 49 := hraw
        _ < K48 * ((q₂ : ℝ) ^ 2) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_sq (Nat.cast_nonneg _) (by decide)) hK48_pos
        _ = K48 * (q₂ : ℝ) ^ 98 := by rw [pow_pow_eq_lc4f (by decide : 2 * 49 = 98)]
    have hq4_46 : (q₄ : ℝ) ^ 46 < K48 * (q₂ : ℝ) ^ 98 * (q₃ : ℝ) ^ 49 := by
      have hraw := abc_nongen_erase_rad_lc4f K hABC 48 (by decide) hodd hperf P hα1 hq₀_m hp_dvd
        hq₄_d hq4_ne0
      rw [he4_1, show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
        show 48 + 1 = 49 by decide, hrad.2.2.2.2.2] at hraw
      have h123 : ((q₁ * q₂ * q₃ : ℕ) : ℝ) < (q₂ : ℝ) ^ 2 * (q₃ : ℝ) := by
        have : q₁ * q₂ * q₃ < q₂ ^ 2 * q₃ := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos) hq₃_p.pos
        exact_mod_cast this
      calc (q₄ : ℝ) ^ 46 < K48 * ((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ 49 := hraw
        _ < K48 * ((q₂ : ℝ) ^ 2 * (q₃ : ℝ)) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h123 (Nat.cast_nonneg _) (by decide)) hK48_pos
        _ = K48 * (q₂ : ℝ) ^ 98 * (q₃ : ℝ) ^ 49 := by
            rw [mul_pow, pow_pow_eq_lc4f (by decide : 2 * 49 = 98), mul_assoc]
    have hq4_2116 : (q₄ : ℝ) ^ 2116 < K48 ^ 95 * (q₂ : ℝ) ^ 9310 := by
      have h46 := pow_lt_pow_left₀ hq4_46 (by positivity) (by decide : 46 ≠ 0)
      have h49 := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 49 ≠ 0)
      calc (q₄ : ℝ) ^ 2116 = ((q₄ : ℝ) ^ 46) ^ 46 :=
            (pow_pow_eq_lc4f (by norm_num : 46 * 46 = 2116)).symm
        _ < (K48 * (q₂ : ℝ) ^ 98 * (q₃ : ℝ) ^ 49) ^ 46 := h46
        _ = K48 ^ 46 * (q₂ : ℝ) ^ 4508 * ((q₃ : ℝ) ^ 46) ^ 49 := by
            rw [mul_pow, mul_pow, pow_pow_eq_lc4f (by norm_num : 98 * 46 = 4508),
              pow_pow_eq_lc4f (by norm_num : 49 * 46 = 2254),
              pow_pow_eq_lc4f (by norm_num : 46 * 49 = 2254)]
        _ < K48 ^ 46 * (q₂ : ℝ) ^ 4508 * (K48 * (q₂ : ℝ) ^ 98) ^ 49 :=
            mul_lt_mul_of_pos_left h49 (mul_pos (pow_pos hK48_pos 46)
              (pow_pos (Nat.cast_pos.mpr hq₂_p.pos) 4508))
        _ = K48 ^ 95 * (q₂ : ℝ) ^ 9310 := by
            rw [mul_pow, pow_pow_eq_lc4f (by norm_num : 98 * 49 = 4802)]
            have hre : ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) := fun a b c d ↦ by ring
            rw [hre, pow_mul_pow_eq_lc4f (by norm_num : 46 + 49 = 95),
              pow_mul_pow_eq_lc4f (by norm_num : 4508 + 4802 = 9310)]
    have hq3_2116 : (q₃ : ℝ) ^ 2116 < K48 ^ 46 * (q₂ : ℝ) ^ 4508 := by
      have h46 := pow_lt_pow_left₀ hq3_46 (by positivity) (by decide : 46 ≠ 0)
      calc (q₃ : ℝ) ^ 2116 = ((q₃ : ℝ) ^ 46) ^ 46 :=
            (pow_pow_eq_lc4f (by norm_num : 46 * 46 = 2116)).symm
        _ < (K48 * (q₂ : ℝ) ^ 98) ^ 46 := h46
        _ = K48 ^ 46 * (q₂ : ℝ) ^ 4508 := by
            rw [mul_pow, pow_pow_eq_lc4f (by norm_num : 98 * 46 = 4508)]
    have hq34_2116 : ((q₃ : ℝ) * (q₄ : ℝ)) ^ 2116 < K48 ^ 141 * (q₂ : ℝ) ^ 13818 := by
      rw [mul_pow]
      have hmul := mul_lt_mul'' hq3_2116 hq4_2116 (by positivity) (by positivity)
      have hre : ∀ a b c d : ℝ, a * b * (c * d) = (a * c) * (b * d) := fun a b c d ↦ by ring
      rw [hre, pow_mul_pow_eq_lc4f (by norm_num : 46 + 95 = 141),
        pow_mul_pow_eq_lc4f (by norm_num : 4508 + 9310 = 13818)] at hmul
      exact hmul
    have hq2_lt : (q₂ : ℝ) < M_nr1 := elim_two_pow_lc4f (Nat.one_le_cast.mpr hq₂_p.one_le)
      (mul_pos (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₄_p.pos))
      hC₂_pos (pow_pos hK48_pos 141) (by omega) (by omega) (by omega)
      (by norm_num : 6662646 + 291 * 13818 = 5049 * 2116) hq2_bd hq34_2116
    have hq4_lt : (q₄ : ℝ) < K48 ^ 95 * M_nr1 ^ 9310 :=
      lt_of_le_of_lt (real_le_pow_lc4f (k := 2116) (Nat.one_le_cast.mpr hq₄_p.one_le) (by omega))
        (lt_trans hq4_2116 (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK48_pos 95)))
    exact lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))
  · -- Subcase 2: `¬ (q₃ ∣ σ(q₄²))` (`232254 - 57036 = 175218 > 0`).
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hq4_46 : (q₄ : ℝ) ^ 46 < K48 * (q₂ : ℝ) ^ 98 := by
      have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₄ 1 (q₁ * q₂) hq₄_p
        (by decide) (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
          rw [mul_one] at hrσ
          have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
          have hr_ne4 : r ≠ q₄ := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hr_ne3 : r ≠ q₃ := fun h ↦ hnd3 (h ▸ hrσ)
          have hrd : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ4_dvd, (index_pos_lc4f P).ne'⟩
          rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
          rcases hrd with rfl | rfl | rfl | rfl
          · exact dvd_mul_right r q₂
          · exact dvd_mul_left r q₁
          · exact absurd rfl hr_ne3
          · exact absurd rfl hr_ne4
      rw [show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
        show 48 + 1 = 49 by decide] at hraw
      calc (q₄ : ℝ) ^ 46 < K48 * ((q₁ * q₂ : ℕ) : ℝ) ^ 49 := hraw
        _ < K48 * ((q₂ : ℝ) ^ 2) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_sq (Nat.cast_nonneg _) (by decide)) hK48_pos
        _ = K48 * (q₂ : ℝ) ^ 98 := by rw [pow_pow_eq_lc4f (by decide : 2 * 49 = 98)]
    have hq3_46 : (q₃ : ℝ) ^ 46 < K48 * (q₂ : ℝ) ^ 98 :=
      lt_trans (pow_lt_pow_left₀ (Nat.cast_lt.mpr h34) (Nat.cast_nonneg _) (by decide)) hq4_46
    have hq34_46 : ((q₃ : ℝ) * (q₄ : ℝ)) ^ 46 < K48 ^ 2 * (q₂ : ℝ) ^ 196 := by
      rw [mul_pow]
      have hmul := mul_lt_mul'' hq3_46 hq4_46 (by positivity) (by positivity)
      have hre : ∀ a b : ℝ, a * b * (a * b) = a ^ 2 * b ^ 2 := fun a b ↦ by ring
      rw [hre, pow_pow_eq_lc4f (by decide : 98 * 2 = 196)] at hmul
      exact hmul
    have hq2_lt : (q₂ : ℝ) < M_nr2 := elim_two_pow_lc4f (Nat.one_le_cast.mpr hq₂_p.one_le)
      (mul_pos (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₄_p.pos))
      hC₂_pos (pow_pos hK48_pos 2) (by omega) (by omega) (by omega)
      (by norm_num : 175218 + 291 * 196 = 5049 * 46) hq2_bd hq34_46
    have hq4_lt : (q₄ : ℝ) < K48 * M_nr2 ^ 98 :=
      lt_of_le_of_lt (real_le_pow_lc4f (k := 46) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
        (lt_trans hq4_46 (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by decide)) hK48_pos))
    exact lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))

/-- Pure-`ℕ` core for **M2** (`k ≥ 2` `abc(1/500)` bound for arbitrary `A ≥ 0`):
given `q_g^A * q_o^B = q₃ * q₄ + Δ` (`1 ≤ Δ < 3 * q₄`), `σ(q_o^(2e_o)) = q_g^c * q₃ * q₄`,
`q₄ ∣ q₃^2 + q₃ + 1`, `q₃ ∣ q₄^2 + q₄ + 1`, `31 ≤ e_o`, and `B ≤ 2 * e_o`, proves
`(q_o : ℝ) ^ (994 * e_o - 3511) < 54 ^ 501 * (K (1 / 500) ^ 500) ^ 4 * (q_g : ℝ) ^ 2004`. -/
private theorem general_A_miracle_abc500_lc4f
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q_g q_o q₃ q₄ e_o A B c : ℕ}
    (hqg_p : q_g.Prime) (hqo_p : q_o.Prime) (hq3_p : q₃.Prime) (hq4_p : q₄.Prime)
    (hqg_ge3 : 3 ≤ q_g) (hqo_ge3 : 3 ≤ q_o) (hgo_ne : q_g ≠ q_o)
    (hqo_lt3 : q_o < q₃) (h34 : q₃ < q₄) (heo_31 : 31 ≤ e_o) (hB_le : B ≤ 2 * e_o)
    (hd4 : q₄ ∣ q₃ ^ 2 + q₃ + 1) (hd3 : q₃ ∣ q₄ ^ 2 + q₄ + 1)
    (hprod : q_g ^ A * q_o ^ B * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1))
    (hσo : σ 1 (q_o ^ (2 * e_o)) = q_g ^ c * q₃ * q₄) :
    (q_o : ℝ) ^ (994 * e_o - 3511) <
      (54 : ℝ) ^ 501 * (K (1 / 500) ^ 500) ^ 4 * (q_g : ℝ) ^ 2004 := by
  have hK500_p : 0 < K (1 / 500) := (hABC (1 / 500) (by norm_num)).1
  set K500 : ℝ := K (1 / 500) ^ 500
  have hK500_pos : 0 < K500 := pow_pos hK500_p 500
  have hq3_ge5 : 5 ≤ q₃ := by
    have ho3 : Odd q₃ := hq3_p.odd_of_ne_two (by omega)
    have := Nat.odd_iff.mp ho3; omega
  have hdelta := recip_phi3_delta_bound_lc4f (by omega : 3 ≤ q₃) h34 hprod
  set Δ : ℕ := q_g ^ A * q_o ^ B - q₃ * q₄
  have hΔ_eq : q_g ^ A * q_o ^ B = q₃ * q₄ + Δ := (Nat.add_sub_of_le hdelta.1.le).symm
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔ_lt : Δ < 3 * q₄ := hdelta.2.1
  set k : ℕ := 2 * e_o - B
  have hk_eq : B + k = 2 * e_o := Nat.add_sub_of_le hB_le
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hqo_p (2 * e_o)
  rw [hσo] at hgeom
  have hgeom_eq : 1 + (q_o - 1) * q_g ^ c * (q₃ * q₄) = q_o ^ (B + k + 1) := by
    have hexp : 2 * e_o + 1 = B + k + 1 := by omega
    rw [← hexp]; linarith [hgeom]
  have hadd_id : q_o ^ (B + k + 1) + (q_o - 1) * q_g ^ c * Δ =
      1 + (q_o - 1) * q_g ^ (c + A) * q_o ^ B := by
    have hmul : (q_o - 1) * q_g ^ (c + A) * q_o ^ B =
        (q_o - 1) * q_g ^ c * (q₃ * q₄) + (q_o - 1) * q_g ^ c * Δ := by
      calc (q_o - 1) * q_g ^ (c + A) * q_o ^ B
          = (q_o - 1) * q_g ^ c * (q_g ^ A * q_o ^ B) := by rw [pow_add]; ring
        _ = (q_o - 1) * q_g ^ c * (q₃ * q₄ + Δ) := by rw [hΔ_eq]
        _ = (q_o - 1) * q_g ^ c * (q₃ * q₄) + (q_o - 1) * q_g ^ c * Δ := by rw [mul_add]
    omega
  have hpow_split : q_o ^ (B + k + 1) = q_o ^ B * q_o ^ (k + 1) := by
    rw [← pow_add, add_assoc]
  have hlt_D : q_o ^ (k + 1) < (q_o - 1) * q_g ^ (c + A) := by
    have hbig : 1 < (q_o - 1) * q_g ^ c * Δ := by
      have h1 : 2 ≤ q_o - 1 := by omega
      have h2 : 1 ≤ q_g ^ c := one_le_pow₀ hqg_p.one_le
      calc 1 < 2 * 1 * 1 := by decide
        _ ≤ (q_o - 1) * q_g ^ c * Δ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hΔ_pos
    have hmul : q_o ^ B * q_o ^ (k + 1) < q_o ^ B * ((q_o - 1) * q_g ^ (c + A)) := by
      have hR : q_o ^ B * ((q_o - 1) * q_g ^ (c + A)) = (q_o - 1) * q_g ^ (c + A) * q_o ^ B := by ring
      rw [← hpow_split]; omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  set D : ℕ := (q_o - 1) * q_g ^ (c + A) - q_o ^ (k + 1)
  have hD_pos : 1 ≤ D := by omega
  have hD_sum : q_o ^ (k + 1) + D = (q_o - 1) * q_g ^ (c + A) := Nat.add_sub_of_le hlt_D.le
  have hD_mul : D * q_o ^ B + 1 = (q_o - 1) * q_g ^ c * Δ := by
    dsimp only [D]
    zify [hlt_D.le]
    have ha' : (q_o : ℤ) ^ B * (q_o : ℤ) ^ (k + 1) + ((q_o - 1 : ℕ) : ℤ) * (q_g : ℤ) ^ c * (Δ : ℤ) =
        1 + ((q_o - 1 : ℕ) : ℤ) * (q_g : ℤ) ^ (c + A) * (q_o : ℤ) ^ B := by
      rw [hpow_split] at hadd_id; exact_mod_cast hadd_id
    linarith
  have hDq3_lt : D * q₃ < 3 * q_o ^ (k + 1) := by
    have hmul : (D * q₃) * (q_o ^ B * q₄) < (3 * q_o ^ (k + 1)) * (q_o ^ B * q₄) := by
      have h1 : D * q_o ^ B < (q_o - 1) * q_g ^ c * Δ := by omega
      have h2 : (q_o - 1) * q_g ^ c * (q₃ * q₄) < q_o ^ B * q_o ^ (k + 1) := by
        rw [← hpow_split]; omega
      calc (D * q₃) * (q_o ^ B * q₄) = (D * q_o ^ B) * (q₃ * q₄) := by ring
        _ < ((q_o - 1) * q_g ^ c * Δ) * (q₃ * q₄) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hq3_p.pos hq4_p.pos)
        _ = ((q_o - 1) * q_g ^ c * (q₃ * q₄)) * Δ := by ring
        _ < (q_o ^ B * q_o ^ (k + 1)) * (3 * q₄) := Nat.mul_lt_mul'' h2 hΔ_lt
        _ = (3 * q_o ^ (k + 1)) * (q_o ^ B * q₄) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq4_lt_2q3sq : q₄ < 2 * q₃ ^ 2 := by
    have hle := Nat.le_of_dvd (by positivity) hd4
    have : q₃ + 1 < q₃ ^ 2 := by
      rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
    omega
  -- Case `k = 0`: impossible (at `q_o = 3`, `q₃ ∈ {5, 7}` fails `q₄ ∣ q₃²+q₃+1 ∧ q₃ ∣ q₄²+q₄+1`).
  by_cases hk0 : k = 0
  · exfalso
    rw [hk0, zero_add, pow_one] at hD_sum hDq3_lt
    have hD_le2 : D ≤ 2 := by
      have h1 : D * q_o < 3 * q_o := lt_trans (Nat.mul_lt_mul_of_pos_left hqo_lt3 hD_pos) hDq3_lt
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h1)
    have hdvd_m1 : q_o - 1 ∣ D + 1 := by
      have h1 : q_o - 1 ∣ (q_o - 1) + (D + 1) := by
        rw [show q_o - 1 + (D + 1) = q_o + D by omega, hD_sum]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_right dvd_rfl).mp h1
    have hqo_eq3 : q_o = 3 := by
      have hne4 : q_o ≠ 4 := fun h ↦ by subst h; exact absurd hqo_p (by decide)
      have := Nat.le_of_dvd (by omega) hdvd_m1
      omega
    rw [hqo_eq3] at hDq3_lt
    have hq3_lt9 : q₃ < 9 := by
      have h1 : q₃ ≤ D * q₃ := Nat.le_mul_of_pos_left q₃ hD_pos
      omega
    have hq3_57 : q₃ = 5 ∨ q₃ = 7 := by
      have ho3 : Odd q₃ := hq3_p.odd_of_ne_two (by omega)
      have := Nat.odd_iff.mp ho3; omega
    rcases hq3_57 with h5 | h7
    · rw [h5] at hd4 hd3 h34
      have hq4_eq : q₄ = 31 :=
        ((by norm_num : Nat.Prime 31).eq_one_or_self_of_dvd q₄ hd4).resolve_left hq4_p.ne_one
      rw [hq4_eq] at hd3; norm_num at hd3
    · rw [h7] at hd4 hd3 h34
      have hd57 : q₄ ∣ 3 * 19 := by norm_num at hd4 ⊢; exact hd4
      rcases hq4_p.dvd_mul.mp hd57 with h3d | h19d
      · have := Nat.le_of_dvd (by decide) h3d; omega
      · have hq4_eq : q₄ = 19 :=
          ((by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd q₄ h19d).resolve_left hq4_p.ne_one
        rw [hq4_eq] at hd3; norm_num at hd3
  -- Case `k = 1`: pure-`ℕ` kill (`q₃ < 3 q_o² ⇒ q₄ < 9 q_o⁴ ⇒ q_o^(2e_o - 7) < 54`, contradicting `31 ≤ e_o`).
  by_cases hk1 : k = 1
  · exfalso
    rw [hk1, show 1 + 1 = 2 by decide] at hDq3_lt
    have hq3_lt : q₃ < 3 * q_o ^ 2 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left q₃ hD_pos) hDq3_lt
    have hq4_lt : q₄ < 9 * q_o ^ 4 := by
      have hle : q₄ ≤ q₃ ^ 2 + q₃ + 1 := Nat.le_of_dvd (by positivity) hd4
      have hq3_le : q₃ ≤ 3 * q_o ^ 2 - 1 := by omega
      have hsq : q₃ ^ 2 ≤ (3 * q_o ^ 2 - 1) ^ 2 := Nat.pow_le_pow_left hq3_le 2
      have hid : (3 * q_o ^ 2 - 1) ^ 2 + (3 * q_o ^ 2 - 1) + 1 < 9 * q_o ^ 4 := by
        have h1 : 1 ≤ 3 * q_o ^ 2 := Nat.mul_pos (by decide) (pow_pos hqo_p.pos 2)
        zify [h1]
        have hqo1 : (1 : ℤ) ≤ (q_o : ℤ) ^ 2 := by nlinarith
        nlinarith
      omega
    have hB_eq : B = 2 * e_o - 1 := by omega
    have hqo_pow : q_o ^ (2 * e_o - 1) < 54 * q_o ^ 6 := by
      have h1 : q_o ^ (2 * e_o - 1) ≤ q_g ^ A * q_o ^ B := by
        rw [hB_eq]; exact Nat.le_mul_of_pos_left _ (pow_pos hqg_p.pos A)
      calc q_o ^ (2 * e_o - 1) ≤ q_g ^ A * q_o ^ B := h1
        _ < 2 * (q₃ * q₄) := hdelta.2.2
        _ < 2 * ((3 * q_o ^ 2) * (9 * q_o ^ 4)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hq3_lt hq4_lt) (by decide)
        _ = 54 * q_o ^ 6 := by ring
    have hqo_lt54 : q_o ^ (2 * e_o - 7) < 54 := by
      have hmul : q_o ^ (2 * e_o - 7) * q_o ^ 6 < 54 * q_o ^ 6 := by
        rw [← pow_add, show 2 * e_o - 7 + 6 = 2 * e_o - 1 by omega]; exact hqo_pow
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h3_5 : 243 ≤ q_o ^ (2 * e_o - 7) := by
      calc 243 = 3 ^ 5 := by decide
        _ ≤ q_o ^ 5 := Nat.pow_le_pow_left hqo_ge3 5
        _ ≤ q_o ^ (2 * e_o - 7) := Nat.pow_le_pow_right hqo_p.pos (by omega)
    omega
  -- Case `2 ≤ k`: `abc(1/500)` on `q_o^(k+1) + D = (q_o - 1) * q_g^(c+A)` + `abc(1/500)` on `σ(q_o^(2e_o))`.
  have hcop_D : Nat.Coprime (q_o ^ (k + 1)) D := by
    refine Nat.coprime_of_dvd fun p hp hpq hpD ↦ ?_
    have hp_eq : p = q_o := (hqo_p.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hpq)).resolve_left hp.ne_one
    rw [hp_eq] at hpq hpD
    have hdvd_rhs : q_o ∣ (q_o - 1) * q_g ^ (c + A) := by rw [← hD_sum]; exact dvd_add hpq hpD
    rcases hqo_p.dvd_mul.mp hdvd_rhs with hqm1 | hqg
    · exact absurd (Nat.le_of_dvd (by omega) hqm1) (by omega)
    · have := (hqg_p.eq_one_or_self_of_dvd q_o (hqo_p.dvd_of_dvd_pow hqg)).resolve_left hqo_p.ne_one
      exact hgo_ne this.symm
  have hrad_D : radical (q_o ^ (k + 1) * D * ((q_o - 1) * q_g ^ (c + A))) ≤ q_o ^ 2 * q_g * D := by
    have hstep : radical (q_o ^ (k + 1) * D * ((q_o - 1) * q_g ^ (c + A))) ≤
        (q_o - 1) * q_o * q_g * D := by
      refine radical_le_of_prime_dvd_lc4f
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hqo_p.pos) hqg_p.pos) hD_pos)
        fun r hr hpd ↦ ?_
      rcases hr.dvd_mul.mp hpd with h12 | h34'
      · rcases hr.dvd_mul.mp h12 with hrq | hrD
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrq) _) _) _
        · exact dvd_mul_of_dvd_right hrD _
      · rcases hr.dvd_mul.mp h34' with hrm1 | hrg
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrm1 _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hrg) _) _
    refine le_trans hstep (Nat.mul_le_mul_right D (Nat.mul_le_mul_right q_g ?_))
    rw [sq]; exact Nat.mul_le_mul_right q_o (Nat.sub_le q_o 1)
  have habc_D := abc_nat_pow_lc4f K hABC 500 (pow_pos hqo_p.pos _) hD_pos hD_sum hcop_D hrad_D (by decide)
  rw [show ((500 : ℕ) : ℝ) = 500 by norm_num, show 500 + 1 = 501 by norm_num] at habc_D
  have hq3_501 : (q₃ : ℝ) ^ 501 < (3 : ℝ) ^ 501 * K500 * (q_g : ℝ) ^ 501 * (q_o : ℝ) ^ (k + 1003) := by
    have hDq3_r : (D : ℝ) * (q₃ : ℝ) < 3 * (q_o : ℝ) ^ (k + 1) := by exact_mod_cast hDq3_lt
    have hq_lt_rhs : ((q_o ^ (k + 1) : ℕ) : ℝ) < (((q_o - 1) * q_g ^ (c + A) : ℕ) : ℝ) := by
      exact_mod_cast hlt_D
    have hq_500 : (q_o : ℝ) ^ (500 * (k + 1)) < (((q_o - 1) * q_g ^ (c + A) : ℕ) : ℝ) ^ 500 := by
      rw [mul_comm, pow_mul, ← Nat.cast_pow]
      exact pow_lt_pow_left₀ hq_lt_rhs (Nat.cast_nonneg _) (by decide)
    have hcomb : (q₃ : ℝ) ^ 501 * (q_o : ℝ) ^ (500 * (k + 1)) <
        ((3 : ℝ) ^ 501 * K500 * (q_g : ℝ) ^ 501 * (q_o : ℝ) ^ (k + 1003)) * (q_o : ℝ) ^ (500 * (k + 1)) := by
      have hexp1 : 1002 + (k + 1) * 501 = k + 1003 + 500 * (k + 1) := by ring
      calc (q₃ : ℝ) ^ 501 * (q_o : ℝ) ^ (500 * (k + 1))
          < (q₃ : ℝ) ^ 501 * (((q_o - 1) * q_g ^ (c + A) : ℕ) : ℝ) ^ 500 :=
            mul_lt_mul_of_pos_left hq_500 (pow_pos (Nat.cast_pos.mpr hq3_p.pos) 501)
        _ < (q₃ : ℝ) ^ 501 * (K500 * ((q_o ^ 2 * q_g * D : ℕ) : ℝ) ^ 501) :=
            mul_lt_mul_of_pos_left habc_D (pow_pos (Nat.cast_pos.mpr hq3_p.pos) 501)
        _ = K500 * (q_o : ℝ) ^ 1002 * (q_g : ℝ) ^ 501 * ((D : ℝ) * (q₃ : ℝ)) ^ 501 := by
            push_cast; rw [mul_pow, mul_pow, mul_pow, pow_pow_eq_lc4f (by norm_num : 2 * 501 = 1002)]
            ring
        _ < K500 * (q_o : ℝ) ^ 1002 * (q_g : ℝ) ^ 501 * (3 * (q_o : ℝ) ^ (k + 1)) ^ 501 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDq3_r (by positivity) (by omega))
              (mul_pos (mul_pos hK500_pos (pow_pos (Nat.cast_pos.mpr hqo_p.pos) 1002))
                (pow_pos (Nat.cast_pos.mpr hqg_p.pos) 501))
        _ = ((3 : ℝ) ^ 501 * K500 * (q_g : ℝ) ^ 501 * (q_o : ℝ) ^ (k + 1003)) * (q_o : ℝ) ^ (500 * (k + 1)) := by
            rw [mul_pow, ← pow_mul (q_o : ℝ)]
            have hqo_eq : (q_o : ℝ) ^ 1002 * (q_o : ℝ) ^ ((k + 1) * 501) =
                (q_o : ℝ) ^ (k + 1003) * (q_o : ℝ) ^ (500 * (k + 1)) := by
              rw [← pow_add, ← pow_add, hexp1]
            have hre : ∀ a b c d e f : ℝ, a * b * c * (d * e) = d * a * c * (b * e) :=
              fun _ _ _ _ _ _ ↦ by ring
            rw [hre (f := (0 : ℝ)), hqo_eq]
            have hre2 : ∀ a b c d e : ℝ, a * b * c * (d * e) = (a * b * c * d) * e :=
              fun _ _ _ _ _ ↦ by ring
            exact hre2 _ _ _ _ _
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q_o) _)
  have hq34_501 : ((q₃ : ℝ) * (q₄ : ℝ)) ^ 501 <
      (54 : ℝ) ^ 501 * K500 ^ 3 * (q_g : ℝ) ^ 1503 * (q_o : ℝ) ^ (3 * k + 3009) := by
    have hprod_lt : (q₃ : ℝ) * (q₄ : ℝ) < 2 * (q₃ : ℝ) ^ 3 := by
      have : q₃ * q₄ < 2 * q₃ ^ 3 := by
        calc q₃ * q₄ < q₃ * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hq4_lt_2q3sq hq3_p.pos
          _ = 2 * q₃ ^ 3 := by ring
      exact_mod_cast this
    have h3 := pow_lt_pow_left₀ hq3_501 (by positivity) (by decide : 3 ≠ 0)
    calc ((q₃ : ℝ) * (q₄ : ℝ)) ^ 501 < (2 * (q₃ : ℝ) ^ 3) ^ 501 :=
          pow_lt_pow_left₀ hprod_lt (by positivity) (by omega)
      _ = (2 : ℝ) ^ 501 * ((q₃ : ℝ) ^ 501) ^ 3 := by
          rw [mul_pow, ← pow_mul (q₃ : ℝ), ← pow_mul (q₃ : ℝ), mul_comm 3 501]
      _ < (2 : ℝ) ^ 501 * ((3 : ℝ) ^ 501 * K500 * (q_g : ℝ) ^ 501 * (q_o : ℝ) ^ (k + 1003)) ^ 3 :=
          mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num : (0 : ℝ) < 2) 501)
      _ = (54 : ℝ) ^ 501 * K500 ^ 3 * (q_g : ℝ) ^ 1503 * (q_o : ℝ) ^ (3 * k + 3009) := by
          rw [mul_pow, mul_pow, mul_pow, pow_pow_eq_lc4f (x := (q_g : ℝ)) (by norm_num : 501 * 3 = 1503),
            ← pow_mul (q_o : ℝ), show (k + 1003) * 3 = 3 * k + 3009 by ring]
          have h54 : (2 : ℝ) ^ 501 * ((3 : ℝ) ^ 501) ^ 3 = (54 : ℝ) ^ 501 := by
            rw [← pow_mul, mul_comm 501 3, pow_mul, ← mul_pow]; norm_num
          have hre : ∀ a b c d e : ℝ, a * (b * c * d * e) = (a * b) * c * d * e :=
            fun _ _ _ _ _ ↦ by ring
          rw [hre, h54]
  have habc_σ := abc_sigma_prime_pow_rad_lc4f K hABC 500 (by decide) q_o e_o (q_g * q₃ * q₄)
    hqo_p (by omega) (Nat.mul_pos (Nat.mul_pos hqg_p.pos hq3_p.pos) hq4_p.pos) fun r hr hrσ ↦ by
      rw [hσo] at hrσ
      rcases hr.dvd_mul.mp hrσ with h1 | h4
      · rcases hr.dvd_mul.mp h1 with hgc | h3
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hgc) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
      · exact dvd_mul_of_dvd_right h4 _
  rw [show ((500 : ℕ) : ℝ) = 500 by norm_num, show 500 + 1 = 501 by norm_num] at habc_σ
  have hcomb : (q_o : ℝ) ^ (994 * e_o - 3511) * (q_o : ℝ) ^ (6 * e_o + 3009) <
      ((54 : ℝ) ^ 501 * K500 ^ 4 * (q_g : ℝ) ^ 2004) * (q_o : ℝ) ^ (6 * e_o + 3009) := by
    have hL : (q_o : ℝ) ^ (994 * e_o - 3511) * (q_o : ℝ) ^ (6 * e_o + 3009) =
        (q_o : ℝ) ^ ((2 * e_o - 1) * 500 - 2) := by
      rw [← pow_add]; exact congrArg ((q_o : ℝ) ^ ·) (by clear * - heo_31; omega)
    have hqo_k : (q_o : ℝ) ^ (3 * k + 3009) ≤ (q_o : ℝ) ^ (6 * e_o + 3009) :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hqo_p.one_le) (by clear * - hk_eq; omega)
    rw [hL]
    calc (q_o : ℝ) ^ ((2 * e_o - 1) * 500 - 2)
        < K500 * ((q_g * q₃ * q₄ : ℕ) : ℝ) ^ 501 := habc_σ
      _ = K500 * (q_g : ℝ) ^ 501 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 501 := by
          push_cast; rw [mul_assoc, mul_pow, mul_assoc]
      _ < K500 * (q_g : ℝ) ^ 501 * ((54 : ℝ) ^ 501 * K500 ^ 3 * (q_g : ℝ) ^ 1503 * (q_o : ℝ) ^ (3 * k + 3009)) :=
          mul_lt_mul_of_pos_left hq34_501 (mul_pos hK500_pos (pow_pos (Nat.cast_pos.mpr hqg_p.pos) 501))
      _ ≤ K500 * (q_g : ℝ) ^ 501 * ((54 : ℝ) ^ 501 * K500 ^ 3 * (q_g : ℝ) ^ 1503 * (q_o : ℝ) ^ (6 * e_o + 3009)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqo_k (by positivity)) (by positivity)
      _ = ((54 : ℝ) ^ 501 * K500 ^ 4 * (q_g : ℝ) ^ 2004) * (q_o : ℝ) ^ (6 * e_o + 3009) := by
          have hqg2004 : (q_g : ℝ) ^ 501 * (q_g : ℝ) ^ 1503 = (q_g : ℝ) ^ 2004 :=
            pow_mul_pow_eq_lc4f (by norm_num : 501 + 1503 = 2004)
          have hK4 : K500 * K500 ^ 3 = K500 ^ 4 := by ring
          have hre : ∀ a b c d e f : ℝ, a * b * (c * d * e * f) = (c * (a * d) * (b * e)) * f :=
            fun _ _ _ _ _ _ ↦ by ring
          rw [hre, hK4, hqg2004]
  exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q_o) _)

/-- **M2 (`general_A_both_hit_rad_bound_lc4f`)**: Closes BOTH `q₀ = q₁ ∧ q₃ * q₄ ∣ σ(q₂^(2e₂))`
and `q₀ = q₂ ∧ q₃ * q₄ ∣ σ(q₁^(2e₁))` for arbitrary `A ≥ 0`, `31 ≤ e₁, e₂`, `e₃ = e₄ = 1`,
assuming reciprocal `q₄ ∣ σ(q₃²) ∧ q₃ ∣ σ(q₄²)`. -/
private theorem general_A_both_hit_rad_bound_lc4f
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q₄ q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₀_m : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he1_31 : 31 ≤ P.m.factorization q₁) (he2_31 : 31 ≤ P.m.factorization q₂)
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1)
    (hd4 : q₄ ∣ σ 1 (q₃ ^ 2)) (hd3 : q₃ ∣ σ 1 (q₄ ^ 2))
    (hboth : (q₀ = q₁ ∧ q₃ * q₄ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ∨
             (q₀ = q₂ ∧ q₃ * q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))) :
    let C500 := (54 : ℝ) ^ 501 * (K (1 / 500) ^ 500) ^ 4
    let C96 := (2 : ℝ) ^ 291 * K (1 / 96) ^ 288
    (radical P.index : ℝ) < max (2 * C500) (2 * max 1 C96 * (C500 * C96)) := by
  intro C500 C96
  have hK500_p : 0 < K (1 / 500) := (hABC (1 / 500) (by norm_num)).1
  have hK96_p : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hC500_pos : 0 < C500 := by dsimp only [C500]; positivity
  have hC96_pos : 0 < C96 := by dsimp only [C96]; positivity
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq1_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_m_lc4f hodd P (prime_mem_m_of_mem_index_lc4f P hq₁_d).1
  have hq2_ge3 : 3 ≤ q₂ := by omega
  have hσ3_eq : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := sigma_one_prime_sq_lc4f hq₃_p
  have hσ4_eq : σ 1 (q₄ ^ 2) = q₄ ^ 2 + q₄ + 1 := sigma_one_prime_sq_lc4f hq₄_p
  have hσ3_pos : 0 < σ 1 (q₃ ^ 2) := sigma_prime_pow_pos_lc4f hq₃_p 2
  have hσ4_pos : 0 < σ 1 (q₄ ^ 2) := sigma_prime_pow_pos_lc4f hq₄_p 2
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  -- Shared extraction of `(q_g^A q_o^B, q_g^c q₃ q₄)` for `q_o ≠ q_g ∈ {q₁, q₂}`.
  have hextract : ∀ q_g q_o : ℕ, q_g.Prime → q_o.Prime → 3 ≤ q_g → 3 ≤ q_o →
      q_g ≠ q_o → q_g < q₃ → q_o < q₃ → q₀ = q_g →
      (∀ r ∈ P.index.primeFactors, r = q_g ∨ r = q_o ∨ r = q₃ ∨ r = q₄) →
      q_o ∈ P.m.primeFactors → 31 ≤ P.m.factorization q_o →
      q₃ * q₄ ∣ σ 1 (q_o ^ (2 * P.m.factorization q_o)) →
      (q_o : ℝ) ^ (994 * P.m.factorization q_o - 3511) < C500 * (q_g : ℝ) ^ 2004 ∧
      q₃ * q₄ < 2 * q_o ^ (2 * P.m.factorization q_o) := fun q_g q_o hqg_p hqo_p hqg3 hqo3 hgone
        hg3 ho3 hq0_eq hpf_or hqo_m heo31 h34_dvd ↦ by
    set e_o := P.m.factorization q_o
    have hσo_pos : 0 < σ 1 (q_o ^ (2 * e_o)) := sigma_prime_pow_pos_lc4f hqo_p (2 * e_o)
    have hS_sub : ({q_o, q₃, q₄} : Finset ℕ) ⊆ P.m.primeFactors.erase q₀ := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rcases hr with rfl | rfl | rfl <;> omega
      · rcases hr with rfl | rfl | rfl
        · exact hqo_m
        · exact (prime_mem_m_of_mem_index_lc4f P hq₃_d).1
        · exact (prime_mem_m_of_mem_index_lc4f P hq₄_d).1
    have hprod_dvd : σ 1 (q_o ^ (2 * e_o)) * σ 1 (q₃ ^ 2) * σ 1 (q₄ ^ 2) ∣ P.index := by
      have h := sigma_prod_dvd_index_lc4f hodd hperf P hα1 hq₀_m hp_dvd {q_o, q₃, q₄} hS_sub
      rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.prod_singleton, he3_1, he4_1, mul_one, ← mul_assoc] at h
      exact h
    have hfac_sum : ∀ r, (σ 1 (q_o ^ (2 * e_o))).factorization r +
        (σ 1 (q₃ ^ 2)).factorization r + (σ 1 (q₄ ^ 2)).factorization r ≤ 2 * P.m.factorization r := fun r ↦ by
      have h1 := (Nat.factorization_le_iff_dvd
        (Nat.mul_pos (Nat.mul_pos hσo_pos hσ3_pos) hσ4_pos).ne' (index_pos_lc4f P).ne').mpr hprod_dvd r
      have h2 := (Nat.factorization_le_iff_dvd (index_pos_lc4f P).ne'
        (pow_ne_zero 2 (m_pos_lc4f P).ne')).mpr hd_m2 r
      rw [Nat.factorization_mul (Nat.mul_pos hσo_pos hσ3_pos).ne' hσ4_pos.ne',
        Nat.factorization_mul hσo_pos.ne' hσ3_pos.ne', add_apply, add_apply] at h1
      simpa only [Nat.factorization_pow, smul_apply, smul_eq_mul] using le_trans h1 h2
    have hv3_o : 1 ≤ (σ 1 (q_o ^ (2 * e_o))).factorization q₃ :=
      (hq₃_p.dvd_iff_one_le_factorization hσo_pos.ne').mp (dvd_trans (dvd_mul_right q₃ q₄) h34_dvd)
    have hv4_o : 1 ≤ (σ 1 (q_o ^ (2 * e_o))).factorization q₄ :=
      (hq₄_p.dvd_iff_one_le_factorization hσo_pos.ne').mp (dvd_trans (dvd_mul_left q₄ q₃) h34_dvd)
    have hv4_3 : 1 ≤ (σ 1 (q₃ ^ 2)).factorization q₄ :=
      (hq₄_p.dvd_iff_one_le_factorization hσ3_pos.ne').mp hd4
    have hv3_4 : 1 ≤ (σ 1 (q₄ ^ 2)).factorization q₃ :=
      (hq₃_p.dvd_iff_one_le_factorization hσ4_pos.ne').mp hd3
    have hv3_eq : (σ 1 (q_o ^ (2 * e_o))).factorization q₃ = 1 ∧ (σ 1 (q₄ ^ 2)).factorization q₃ = 1 := by
      have := hfac_sum q₃; omega
    have hv4_eq : (σ 1 (q_o ^ (2 * e_o))).factorization q₄ = 1 ∧ (σ 1 (q₃ ^ 2)).factorization q₄ = 1 := by
      have := hfac_sum q₄; omega
    have hσ3_fac : q₃ ^ 2 + q₃ + 1 =
        q_g ^ (σ 1 (q₃ ^ 2)).factorization q_g * q_o ^ (σ 1 (q₃ ^ 2)).factorization q_o * q₄ := by
      have h := factorization_eq_prod3_lc4f (a := q_g) (b := q_o) (c := q₄) hσ3_pos hgone
        (lt_trans hg3 h34).ne (lt_trans ho3 h34).ne fun r hr hrσ ↦ by
          have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
              (index_pos_lc4f P).ne'⟩
          rcases hpf_or r hrd with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
            exact absurd (Nat.dvd_gcd dvd_rfl hrσ) (by rw [hcop.gcd_eq_one]; exact hq₃_p.not_dvd_one)
          · exact Or.inr (Or.inr rfl)
      rw [hv4_eq.2, pow_one] at h; rwa [← hσ3_eq]
    have hσ4_fac : q₄ ^ 2 + q₄ + 1 =
        q_g ^ (σ 1 (q₄ ^ 2)).factorization q_g * q_o ^ (σ 1 (q₄ ^ 2)).factorization q_o * q₃ := by
      have h := factorization_eq_prod3_lc4f (a := q_g) (b := q_o) (c := q₃) hσ4_pos hgone
        hg3.ne ho3.ne fun r hr hrσ ↦ by
          have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
          rcases hpf_or r hrd with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
            exact absurd (Nat.dvd_gcd dvd_rfl hrσ) (by rw [hcop.gcd_eq_one]; exact hq₄_p.not_dvd_one)
      rw [hv3_eq.2, pow_one] at h; rwa [← hσ4_eq]
    have hσo_fac : σ 1 (q_o ^ (2 * e_o)) =
        q_g ^ (σ 1 (q_o ^ (2 * e_o))).factorization q_g * q₃ * q₄ := by
      have h := factorization_eq_prod3_lc4f (a := q_g) (b := q₃) (c := q₄) hσo_pos hg3.ne
        (lt_trans hg3 h34).ne h34.ne fun r hr hrσ ↦ by
          have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
              (index_pos_lc4f P).ne'⟩
          rcases hpf_or r hrd with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · have hcop := coprime_prime_sigma_one_prime_pow hqo_p (2 * e_o)
            exact absurd (Nat.dvd_gcd dvd_rfl hrσ) (by rw [hcop.gcd_eq_one]; exact hqo_p.not_dvd_one)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      simpa only [hv3_eq.1, hv4_eq.1, pow_one] using h
    have hB_le : (σ 1 (q₃ ^ 2)).factorization q_o + (σ 1 (q₄ ^ 2)).factorization q_o ≤ 2 * e_o := by
      have := hfac_sum q_o; omega
    have hprod_phi3 :
        q_g ^ ((σ 1 (q₃ ^ 2)).factorization q_g + (σ 1 (q₄ ^ 2)).factorization q_g) *
          q_o ^ ((σ 1 (q₃ ^ 2)).factorization q_o + (σ 1 (q₄ ^ 2)).factorization q_o) * q₃ * q₄ =
        (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by
      rw [hσ3_fac, hσ4_fac, pow_add, pow_add]; ring
    have h34_lt : q₃ * q₄ < 2 * q_o ^ (2 * e_o) :=
      lt_of_le_of_lt (Nat.le_of_dvd hσo_pos h34_dvd) (sigma_lt_two_pow_lc4f hqo_p)
    exact ⟨general_A_miracle_abc500_lc4f K hABC hqg_p hqo_p hq₃_p hq₄_p hqg3 hqo3 hgone
      ho3 h34 heo31 hB_le (hσ3_eq ▸ hd4) (hσ4_eq ▸ hd3) hprod_phi3 hσo_fac, h34_lt⟩
  rcases hboth with ⟨rfl, h34_dvd⟩ | ⟨rfl, h34_dvd⟩
  · -- Subcase 1: `q₀ = q₁` (`q_g = q₁ < q₂ = q_o`).
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    obtain ⟨hmir, h34_lt⟩ := hextract q₀ q₂ hq₁_p hq₂_p hq1_ge3 hq2_ge3 h12.ne
      (lt_trans h12 h23) h23 rfl (fun r hr ↦ by
        rw [hpf] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; exact hr)
      (prime_mem_m_of_mem_index_lc4f P hq₂_d).1 he2_31 h34_dvd
    set e₂ := P.m.factorization q₂
    have hq2_bd : (q₂ : ℝ) ^ (2 * e₂ + 2) < C500 := by
      have h12r : (q₀ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr h12
      have hcomb : (q₂ : ℝ) ^ (2 * e₂ + 2) * (q₂ : ℝ) ^ 2004 < C500 * (q₂ : ℝ) ^ 2004 := by
        calc (q₂ : ℝ) ^ (2 * e₂ + 2) * (q₂ : ℝ) ^ 2004
            = (q₂ : ℝ) ^ (2 * e₂ + 2006) := (pow_add _ _ _).symm
          _ ≤ (q₂ : ℝ) ^ (994 * e₂ - 3511) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_31; omega)
          _ < C500 * (q₀ : ℝ) ^ 2004 := hmir
          _ < C500 * (q₂ : ℝ) ^ 2004 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12r (Nat.cast_nonneg _) (by omega)) hC500_pos
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
    have hrad_nat : radical P.index < 2 * q₂ ^ (2 * e₂ + 2) := by
      rw [hrad.2.1]
      have h12_sq : q₀ * q₂ < q₂ ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right h12 hq₂_p.pos
      calc q₀ * q₂ * q₃ * q₄ = (q₀ * q₂) * (q₃ * q₄) := by ring
        _ < q₂ ^ 2 * (2 * q₂ ^ (2 * e₂)) := Nat.mul_lt_mul'' h12_sq h34_lt
        _ = 2 * q₂ ^ (2 * e₂ + 2) := by rw [show 2 * e₂ + 2 = 2 + 2 * e₂ by omega, pow_add]; ring
    have hrad_r : (radical P.index : ℝ) < 2 * (q₂ : ℝ) ^ (2 * e₂ + 2) := by exact_mod_cast hrad_nat
    exact lt_trans hrad_r (mul_lt_mul_of_pos_left hq2_bd (by norm_num))
  · -- Subcase 2: `q₀ = q₂` (`q_g = q₂ > q₁ = q_o`).
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    obtain ⟨hmir, h34_lt⟩ := hextract q₀ q₁ hq₂_p hq₁_p hq2_ge3 hq1_ge3 h12.ne'
      h23 (lt_trans h12 h23) rfl (fun r hr ↦ by
        rw [hpf] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; tauto)
      (prime_mem_m_of_mem_index_lc4f P hq₁_d).1 he1_31 h34_dvd
    set e₁ := P.m.factorization q₁
    have hq2_2004 : (q₀ : ℝ) ^ 2004 < C96 * (q₁ : ℝ) ^ (582 * e₁ + 291) := by
      have hraw := elim_g_abc96_lc4f K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
      rw [hrad.2.2.2.1] at hraw
      have h134 : q₁ * q₃ * q₄ < 2 * q₁ ^ (2 * e₁ + 1) := by
        calc q₁ * q₃ * q₄ = q₁ * (q₃ * q₄) := by ring
          _ < q₁ * (2 * q₁ ^ (2 * e₁)) := Nat.mul_lt_mul_of_pos_left h34_lt hq₁_p.pos
          _ = 2 * q₁ ^ (2 * e₁ + 1) := by rw [pow_succ]; ring
      have h134_r : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < 2 * (q₁ : ℝ) ^ (2 * e₁ + 1) := by exact_mod_cast h134
      calc (q₀ : ℝ) ^ 2004 ≤ (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_31; omega)
        _ < K (1 / 96) ^ 288 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 291 := hraw
        _ < K (1 / 96) ^ 288 * (2 * (q₁ : ℝ) ^ (2 * e₁ + 1)) ^ 291 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h134_r (Nat.cast_nonneg _) (by omega))
              (pow_pos hK96_p 288)
        _ = C96 * (q₁ : ℝ) ^ (582 * e₁ + 291) := by
            dsimp only [C96]
            rw [mul_pow, ← pow_mul, show (2 * e₁ + 1) * 291 = 582 * e₁ + 291 by ring]
            have hre : ∀ a b c : ℝ, a * (b * c) = (b * a) * c := fun _ _ _ ↦ by ring
            exact hre _ _ _
    have hq1_4e1 : (q₁ : ℝ) ^ (4 * e₁ + 1) < C500 * C96 := by
      have hcomb : (q₁ : ℝ) ^ (4 * e₁ + 1) * (q₁ : ℝ) ^ (582 * e₁ + 291) <
          (C500 * C96) * (q₁ : ℝ) ^ (582 * e₁ + 291) := by
        calc (q₁ : ℝ) ^ (4 * e₁ + 1) * (q₁ : ℝ) ^ (582 * e₁ + 291)
            = (q₁ : ℝ) ^ (586 * e₁ + 292) := by
              rw [← pow_add, show 4 * e₁ + 1 + (582 * e₁ + 291) = 586 * e₁ + 292 by omega]
          _ ≤ (q₁ : ℝ) ^ (994 * e₁ - 3511) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by clear * - he1_31; omega)
          _ < C500 * (q₀ : ℝ) ^ 2004 := hmir
          _ < C500 * (C96 * (q₁ : ℝ) ^ (582 * e₁ + 291)) :=
              mul_lt_mul_of_pos_left hq2_2004 hC500_pos
          _ = (C500 * C96) * (q₁ : ℝ) ^ (582 * e₁ + 291) := (mul_assoc _ _ _).symm
      exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₁) _)
    have hq2_lt : (q₀ : ℝ) < max 1 C96 * (q₁ : ℝ) ^ (2 * e₁) := by
      by_contra hge
      push Not at hge
      have hpow := pow_le_pow_left₀ (by positivity) hge 2004
      have hC96_le : C96 ≤ (max 1 C96) ^ 2004 :=
        le_trans (le_max_right 1 C96) (real_le_pow_lc4f (le_max_left 1 C96) (by decide))
      have hq1_le : (q₁ : ℝ) ^ (582 * e₁ + 291) ≤ ((q₁ : ℝ) ^ (2 * e₁)) ^ 2004 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by clear * - he1_31; omega)
      have hcontra : C96 * (q₁ : ℝ) ^ (582 * e₁ + 291) ≤ (q₀ : ℝ) ^ 2004 := by
        calc C96 * (q₁ : ℝ) ^ (582 * e₁ + 291)
            ≤ (max 1 C96) ^ 2004 * ((q₁ : ℝ) ^ (2 * e₁)) ^ 2004 :=
              mul_le_mul hC96_le hq1_le (by positivity) (by positivity)
          _ = (max 1 C96 * (q₁ : ℝ) ^ (2 * e₁)) ^ 2004 := (mul_pow _ _ _).symm
          _ ≤ (q₀ : ℝ) ^ 2004 := hpow
      exact not_le_of_gt hq2_2004 hcontra
    have hrad_r : (radical P.index : ℝ) = (q₁ : ℝ) * (q₀ : ℝ) * ((q₃ : ℝ) * (q₄ : ℝ)) := by
      rw [hrad.2.1]; push_cast; ring
    have h34_r : (q₃ : ℝ) * (q₄ : ℝ) < 2 * (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast h34_lt
    rw [hrad_r]
    calc (q₁ : ℝ) * (q₀ : ℝ) * ((q₃ : ℝ) * (q₄ : ℝ))
        < (q₁ : ℝ) * (max 1 C96 * (q₁ : ℝ) ^ (2 * e₁)) * (2 * (q₁ : ℝ) ^ (2 * e₁)) :=
          mul_lt_mul'' (mul_lt_mul_of_pos_left hq2_lt (Nat.cast_pos.mpr hq₁_p.pos)) h34_r
            (by positivity) (by positivity)
      _ = 2 * max 1 C96 * (q₁ : ℝ) ^ (4 * e₁ + 1) := by
          have : (q₁ : ℝ) * (q₁ : ℝ) ^ (2 * e₁) * (q₁ : ℝ) ^ (2 * e₁) = (q₁ : ℝ) ^ (4 * e₁ + 1) := by
            rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
          calc (q₁ : ℝ) * (max 1 C96 * (q₁ : ℝ) ^ (2 * e₁)) * (2 * (q₁ : ℝ) ^ (2 * e₁))
              = 2 * max 1 C96 * ((q₁ : ℝ) * (q₁ : ℝ) ^ (2 * e₁) * (q₁ : ℝ) ^ (2 * e₁)) := by ring
            _ = 2 * max 1 C96 * (q₁ : ℝ) ^ (4 * e₁ + 1) := by rw [this]
      _ < 2 * max 1 C96 * (C500 * C96) :=
          mul_lt_mul_of_pos_left hq1_4e1 (by positivity)

/-- **M3 (`q2_ndvd_not_both_lc4f`)**: Closes `q₀ = q₂, e₃ = e₄ = 1, 31 ≤ e₁, e₂`, reciprocal `Φ₃`,
`¬ (q₂ ∣ σ(q₃²)) ∧ ¬ (q₂ ∣ σ(q₄²))`, and `¬ (q₃ * q₄ ∣ σ(q₁^(2e₁)))` via `N = 48` + `elim_g_abc96`
with exact elimination margin `10900791 - 4192146 = 6708645 > 0`. -/
private theorem q2_ndvd_not_both_lc4f
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₂_m : q₂ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
    (he1_31 : 31 ≤ P.m.factorization q₁) (he2_31 : 31 ≤ P.m.factorization q₂)
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1)
    (hd4 : q₄ ∣ σ 1 (q₃ ^ 2)) (hd3 : q₃ ∣ σ 1 (q₄ ^ 2))
    (hnd2_3 : ¬ (q₂ ∣ σ 1 (q₃ ^ 2))) (hnd2_4 : ¬ (q₂ ∣ σ 1 (q₄ ^ 2)))
    (hnd_both : ¬ (q₃ * q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)))) :
    let K48 := K (1 / 48) ^ 48
    let C_p := (2 : ℝ) ^ 2159 * K48 ^ 141
    let M2 := (K (1 / 96) ^ 288) ^ 2159 * C_p ^ 291
    (radical P.index : ℝ) < (2 * (K48 ^ 47 * M2 ^ 4603) ^ 2) ^ 4 := by
  intro K48 C_p M2
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK96_p : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hC_p_pos : 0 < C_p := by dsimp only [C_p]; positivity
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₃_d : q₃ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq1_ge3 : 3 ≤ q₁ := prime_ge3_of_mem_m_lc4f hodd P (prime_mem_m_of_mem_index_lc4f P hq₁_d).1
  set e₁ := P.m.factorization q₁
  have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := sigma_prime_pow_pos_lc4f hq₁_p (2 * e₁)
  have hσ3_eq : σ 1 (q₃ ^ 2) = q₃ ^ 2 + q₃ + 1 := sigma_one_prime_sq_lc4f hq₃_p
  have hσ4_eq : σ 1 (q₄ ^ 2) = q₄ ^ 2 + q₄ + 1 := sigma_one_prime_sq_lc4f hq₄_p
  have hσ3_pos : 0 < σ 1 (q₃ ^ 2) := sigma_prime_pow_pos_lc4f hq₃_p 2
  have hσ4_pos : 0 < σ 1 (q₄ ^ 2) := sigma_prime_pow_pos_lc4f hq₄_p 2
  have hS_sub : ({q₁, q₃, q₄} : Finset ℕ) ⊆ P.m.primeFactors.erase q₂ := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    refine Finset.mem_erase.mpr ⟨by rcases hr with rfl | rfl | rfl <;> omega, ?_⟩
    rcases hr with rfl | rfl | rfl
    · exact (prime_mem_m_of_mem_index_lc4f P hq₁_d).1
    · exact (prime_mem_m_of_mem_index_lc4f P hq₃_d).1
    · exact (prime_mem_m_of_mem_index_lc4f P hq₄_d).1
  have hprod_dvd : σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₃ ^ 2) * σ 1 (q₄ ^ 2) ∣ P.index := by
    have h := sigma_prod_dvd_index_lc4f hodd hperf P hα1 hq₂_m hp_dvd {q₁, q₃, q₄} hS_sub
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega),
      Finset.prod_singleton, he3_1, he4_1, mul_one, ← mul_assoc] at h
    exact h
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hfac_sum : ∀ r, (σ 1 (q₁ ^ (2 * e₁))).factorization r +
      (σ 1 (q₃ ^ 2)).factorization r + (σ 1 (q₄ ^ 2)).factorization r ≤ 2 * P.m.factorization r := fun r ↦ by
    have h1 := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.mul_pos hσ1_pos hσ3_pos) hσ4_pos).ne' (index_pos_lc4f P).ne').mpr hprod_dvd r
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_lc4f P).ne'
      (pow_ne_zero 2 (m_pos_lc4f P).ne')).mpr hd_m2 r
    rw [Nat.factorization_mul (Nat.mul_pos hσ1_pos hσ3_pos).ne' hσ4_pos.ne',
      Nat.factorization_mul hσ1_pos.ne' hσ3_pos.ne', add_apply, add_apply] at h1
    simpa only [Nat.factorization_pow, smul_apply, smul_eq_mul] using le_trans h1 h2
  have hv4_3 : (σ 1 (q₃ ^ 2)).factorization q₄ = 1 := by
    have hge1 := (hq₄_p.dvd_iff_one_le_factorization hσ3_pos.ne').mp hd4
    have hlt2 : ¬ 2 ≤ (σ 1 (q₃ ^ 2)).factorization q₄ := fun h2 ↦ by
      have hsq : q₄ ^ 2 ∣ q₃ ^ 2 + q₃ + 1 :=
        hσ3_eq ▸ (hq₄_p.pow_dvd_iff_le_factorization hσ3_pos.ne').mpr h2
      have hle := Nat.le_of_dvd (by positivity) hsq
      have ho3 := Nat.odd_iff.mp (hq₃_p.odd_of_ne_two (by omega))
      have ho4 := Nat.odd_iff.mp (hq₄_p.odd_of_ne_two (by omega))
      have hq4_ge : q₃ + 2 ≤ q₄ := by omega
      nlinarith
    omega
  have hv3_4 : (σ 1 (q₄ ^ 2)).factorization q₃ = 1 := by
    have hge1 := (hq₃_p.dvd_iff_one_le_factorization hσ4_pos.ne').mp hd3
    have hle2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≤ 2 := by have := hfac_sum q₃; omega
    have hne2 : (σ 1 (q₄ ^ 2)).factorization q₃ ≠ 2 := fun h2 ↦
      phi3_reciprocal_no_sq_dvd_pure_nat q₃ q₄ hq₃_p hq₄_p h34
        ⟨hσ3_eq ▸ hd4, hσ4_eq ▸ (hq₃_p.pow_dvd_iff_le_factorization hσ4_pos.ne').mpr (by omega)⟩
    omega
  set r := (σ 1 (q₃ ^ 2)).factorization q₁
  set s := (σ 1 (q₄ ^ 2)).factorization q₁
  have hrs_le : r + s ≤ 2 * e₁ := by have := hfac_sum q₁; omega
  have hσ3_fac : q₃ ^ 2 + q₃ + 1 = q₁ ^ r * q₄ := by
    have h := factorization_eq_prod2_lc4f hσ3_pos (lt_trans h12 (lt_trans h23 h34)).ne fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
          (index_pos_lc4f P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hpσ hnd2_3
      · have hcop := coprime_prime_sigma_one_prime_pow hq₃_p 2
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₃_p.not_dvd_one)
      · exact Or.inr rfl
    rw [hv4_3, pow_one] at h
    change σ 1 (q₃ ^ 2) = q₁ ^ r * q₄ at h
    rwa [hσ3_eq] at h
  have hσ4_fac : q₄ ^ 2 + q₄ + 1 = q₁ ^ s * q₃ := by
    have h := factorization_eq_prod2_lc4f hσ4_pos (lt_trans h12 h23).ne fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hpσ hnd2_4
      · exact Or.inr rfl
      · have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₄_p.not_dvd_one)
    rw [hv3_4, pow_one] at h
    change σ 1 (q₄ ^ 2) = q₁ ^ s * q₃ at h
    rwa [hσ4_eq] at h
  have hq3q4_lt : q₃ * q₄ < q₁ ^ (2 * e₁) := by
    have hprod_phi3 : q₁ ^ (r + s) * q₃ * q₄ = (q₃ ^ 2 + q₃ + 1) * (q₄ ^ 2 + q₄ + 1) := by
      rw [hσ3_fac, hσ4_fac, pow_add]; ring
    exact lt_of_lt_of_le (recip_phi3_delta_bound_lc4f (by omega : 3 ≤ q₃) h34 hprod_phi3).1
      (Nat.pow_le_pow_right hq₁_p.pos hrs_le)
  have hq1_abc48 : (q₁ : ℝ) ^ ((2 * e₁ - 1) * 48 - 2) < K48 * ((q₂ : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hdiv1 : ∀ p, p.Prime → p ∣ σ 1 (q₁ ^ (2 * e₁)) → p ∣ q₂ * q₃ * q₄ := fun p hp hpσ ↦ by
      have hpd : p ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp, dvd_trans hpσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
          (index_pos_lc4f P).ne'⟩
      rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
      rcases hpd with rfl | rfl | rfl | rfl
      · have hcop := coprime_prime_sigma_one_prime_pow hq₁_p (2 * e₁)
        exact absurd (Nat.dvd_gcd dvd_rfl hpσ) (by rw [hcop.gcd_eq_one]; exact hq₁_p.not_dvd_one)
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    have hor : ¬ (q₃ ∣ σ 1 (q₁ ^ (2 * e₁))) ∨ ¬ (q₄ ∣ σ 1 (q₁ ^ (2 * e₁))) := by
      by_contra hboth; push Not at hboth
      exact hnd_both (((Nat.coprime_primes hq₃_p hq₄_p).mpr h34.ne).mul_dvd_of_dvd_of_dvd hboth.1 hboth.2)
    rcases hor with hnd3' | hnd4'
    · have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₁ e₁ (q₂ * q₄) hq₁_p
        (by omega) (Nat.mul_pos hq₂_p.pos hq₄_p.pos) fun p hp hpσ ↦ by
          rcases hp.dvd_mul.mp (hdiv1 p hp hpσ) with h23' | h4'
          · rcases hp.dvd_mul.mp h23' with h2' | h3'
            · exact dvd_mul_of_dvd_left h2' q₄
            · have hp_eq := (hq₃_p.eq_one_or_self_of_dvd p h3').resolve_left hp.ne_one
              exact absurd (hp_eq ▸ hpσ) hnd3'
          · exact dvd_mul_of_dvd_right h4' q₂
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
      simpa only [Nat.cast_mul] using hraw
    · have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₁ e₁ (q₂ * q₃) hq₁_p
        (by omega) (Nat.mul_pos hq₂_p.pos hq₃_p.pos) fun p hp hpσ ↦ by
          rcases hp.dvd_mul.mp (hdiv1 p hp hpσ) with h23' | h4'
          · exact h23'
          · have hp_eq := (hq₄_p.eq_one_or_self_of_dvd p h4').resolve_left hp.ne_one
            exact absurd (hp_eq ▸ hpσ) hnd4'
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
      have h23_lt : ((q₂ * q₃ : ℕ) : ℝ) < (q₂ : ℝ) * (q₄ : ℝ) := by
        have : q₂ * q₃ < q₂ * q₄ := Nat.mul_lt_mul_of_pos_left h34 hq₂_p.pos
        exact_mod_cast this
      exact lt_trans hraw (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h23_lt (Nat.cast_nonneg _) (by decide)) hK48_pos)
  have hq3_48 : (q₃ : ℝ) ^ 48 < K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1 := by
    have h34_r : (q₃ : ℝ) * (q₄ : ℝ) < (q₁ : ℝ) ^ (2 * e₁) := by exact_mod_cast hq3q4_lt
    have h12_r : (q₁ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr h12
    have hcomb : (q₃ : ℝ) ^ 48 * (q₄ : ℝ) ^ 48 < (K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1) * (q₄ : ℝ) ^ 48 := by
      have hexp : (2 * e₁ - 1) * 48 - 2 + 50 = 2 * e₁ * 48 := by clear * - he1_31; omega
      calc (q₃ : ℝ) ^ 48 * (q₄ : ℝ) ^ 48 = ((q₃ : ℝ) * (q₄ : ℝ)) ^ 48 := (mul_pow _ _ _).symm
        _ < ((q₁ : ℝ) ^ (2 * e₁)) ^ 48 := pow_lt_pow_left₀ h34_r (by positivity) (by decide)
        _ = (q₁ : ℝ) ^ ((2 * e₁ - 1) * 48 - 2) * (q₁ : ℝ) ^ 50 := by rw [← pow_mul, ← pow_add, hexp]
        _ < (K48 * ((q₂ : ℝ) * (q₄ : ℝ)) ^ 49) * (q₁ : ℝ) ^ 50 :=
            mul_lt_mul_of_pos_right hq1_abc48 (pow_pos (Nat.cast_pos.mpr hq₁_p.pos) 50)
        _ < (K48 * ((q₂ : ℝ) * (q₄ : ℝ)) ^ 49) * (q₂ : ℝ) ^ 50 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12_r (Nat.cast_nonneg _) (by decide))
              (mul_pos hK48_pos (pow_pos (mul_pos (Nat.cast_pos.mpr hq₂_p.pos)
                (Nat.cast_pos.mpr hq₄_p.pos)) 49))
        _ = (K48 * (q₂ : ℝ) ^ 99 * (q₄ : ℝ) ^ 1) * (q₄ : ℝ) ^ 48 := by rw [mul_pow]; ring
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₄) _)
  have hq4_46 : (q₄ : ℝ) ^ 46 < K48 * (q₃ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 := by
    have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₄ 1 (q₁ * q₃) hq₄_p
      (by decide) (Nat.mul_pos hq₁_p.pos hq₃_p.pos) fun p hp hpσ ↦ by
        rw [mul_one, hσ4_eq, hσ4_fac] at hpσ
        rcases hp.dvd_mul.mp hpσ with hps | hp3
        · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hps) q₃
        · exact dvd_mul_of_dvd_right hp3 q₁
    rw [show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
      show 48 + 1 = 49 by decide] at hraw
    have h13_lt : ((q₁ * q₃ : ℕ) : ℝ) < (q₃ : ℝ) * (q₂ : ℝ) := by
      have : q₁ * q₃ < q₃ * q₂ := by rw [mul_comm q₃ q₂]; exact Nat.mul_lt_mul_of_pos_right h12 hq₃_p.pos
      exact_mod_cast this
    calc (q₄ : ℝ) ^ 46 < K48 * ((q₁ * q₃ : ℕ) : ℝ) ^ 49 := hraw
      _ < K48 * ((q₃ : ℝ) * (q₂ : ℝ)) ^ 49 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h13_lt (Nat.cast_nonneg _) (by decide)) hK48_pos
      _ = K48 * (q₃ : ℝ) ^ 49 * (q₂ : ℝ) ^ 49 := by rw [mul_pow, mul_assoc]
  have hq3_2159 : (q₃ : ℝ) ^ 2159 < K48 ^ 47 * (q₂ : ℝ) ^ 4603 := by
    have hsub := subst_pow_lc4f (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₂_p.pos)
      (Nat.cast_pos.mpr hq₄_p.pos) hK48_pos hK48_pos (by decide) (by decide)
      (by norm_num : 2159 + 1 * 49 = 48 * 46) hq3_48 hq4_46
    rw [show 99 * 46 + 1 * 49 = 4603 by norm_num, pow_mul_pow_eq_lc4f (by decide : 46 + 1 = 47)] at hsub
    exact hsub
  have hq4_lt_2q3sq : q₄ < 2 * q₃ ^ 2 := by
    have hle := Nat.le_of_dvd (by positivity) (hσ3_eq ▸ hd4)
    have : q₃ + 1 < q₃ ^ 2 := by
      rw [sq]; exact lt_of_lt_of_le (by omega : q₃ + 1 < q₃ * 2) (Nat.mul_le_mul_left q₃ (by omega))
    omega
  have hq34_2159 : ((q₃ : ℝ) * (q₄ : ℝ)) ^ 2159 < C_p * (q₂ : ℝ) ^ 14406 := by
    have hprod_lt : (q₃ : ℝ) * (q₄ : ℝ) < 2 * (q₃ : ℝ) ^ 3 := by
      have : q₃ * q₄ < 2 * q₃ ^ 3 := by
        calc q₃ * q₄ < q₃ * (2 * q₃ ^ 2) := Nat.mul_lt_mul_of_pos_left hq4_lt_2q3sq hq₃_p.pos
          _ = 2 * q₃ ^ 3 := by ring
      exact_mod_cast this
    have h3 := pow_lt_pow_left₀ hq3_2159 (by positivity) (by decide : 3 ≠ 0)
    have hq2_mono : (q₂ : ℝ) ^ 13809 ≤ (q₂ : ℝ) ^ 14406 :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by decide)
    calc ((q₃ : ℝ) * (q₄ : ℝ)) ^ 2159 < (2 * (q₃ : ℝ) ^ 3) ^ 2159 :=
          pow_lt_pow_left₀ hprod_lt (by positivity) (by omega)
      _ = (2 : ℝ) ^ 2159 * ((q₃ : ℝ) ^ 2159) ^ 3 := by
          rw [mul_pow, ← pow_mul (q₃ : ℝ), ← pow_mul (q₃ : ℝ), mul_comm 3 2159]
      _ < (2 : ℝ) ^ 2159 * (K48 ^ 47 * (q₂ : ℝ) ^ 4603) ^ 3 :=
          mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num : (0 : ℝ) < 2) 2159)
      _ = C_p * (q₂ : ℝ) ^ 13809 := by
          dsimp only [C_p]
          rw [mul_pow, pow_pow_eq_lc4f (by norm_num : 47 * 3 = 141),
            pow_pow_eq_lc4f (by norm_num : 4603 * 3 = 13809), mul_assoc]
      _ ≤ C_p * (q₂ : ℝ) ^ 14406 := mul_le_mul_of_nonneg_left hq2_mono hC_p_pos.le
  have hq2_5049 : (q₂ : ℝ) ^ 5049 < K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
    have hraw := elim_g_abc96_lc4f K hABC hodd hperf P hα1 hq₂_m hp_dvd (by omega)
    rw [hrad.2.2.2.1] at hraw
    have h12r : (q₁ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr h12
    have hcomb : (q₂ : ℝ) ^ 5049 * (q₂ : ℝ) ^ 291 <
        (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₂ : ℝ) ^ 291 := by
      calc (q₂ : ℝ) ^ 5049 * (q₂ : ℝ) ^ 291 = (q₂ : ℝ) ^ 5340 :=
            pow_mul_pow_eq_lc4f (by norm_num : 5049 + 291 = 5340)
        _ ≤ (q₂ : ℝ) ^ (188 * P.m.factorization q₂ - 488) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_31; omega)
        _ < K (1 / 96) ^ 288 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 291 := hraw
        _ = (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₁ : ℝ) ^ 291 := by
            push_cast; rw [mul_assoc, mul_pow]; ring
        _ < (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₂ : ℝ) ^ 291 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12r (Nat.cast_nonneg _) (by omega))
              (mul_pos (pow_pos hK96_p 288)
                (pow_pos (mul_pos (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₄_p.pos)) 291))
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
  have hq2_lt : (q₂ : ℝ) < M2 := elim_two_pow_lc4f (Nat.one_le_cast.mpr hq₂_p.one_le)
    (mul_pos (Nat.cast_pos.mpr hq₃_p.pos) (Nat.cast_pos.mpr hq₄_p.pos))
    (pow_pos hK96_p 288) hC_p_pos (by omega) (by omega) (by omega)
    (by norm_num : 6708645 + 291 * 14406 = 5049 * 2159) hq2_5049 hq34_2159
  have hq3_lt : (q₃ : ℝ) < K48 ^ 47 * M2 ^ 4603 :=
    lt_of_le_of_lt (real_le_pow_lc4f (k := 2159) (Nat.one_le_cast.mpr hq₃_p.one_le) (by omega))
      (lt_trans hq3_2159 (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hq2_lt (Nat.cast_nonneg _) (by omega)) (pow_pos hK48_pos 47)))
  have hq4_lt : (q₄ : ℝ) < 2 * (K48 ^ 47 * M2 ^ 4603) ^ 2 := by
    have h4r : (q₄ : ℝ) < 2 * (q₃ : ℝ) ^ 2 := by exact_mod_cast hq4_lt_2q3sq
    exact lt_trans h4r (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq3_lt (Nat.cast_nonneg _) (by decide))
      (by norm_num))
  have hrad_lt4 : (radical P.index : ℝ) < (q₄ : ℝ) ^ 4 := by
    have h : radical P.index < q₄ ^ 4 := by
      rw [hrad.2.1]
      have h1 : q₁ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' (lt_trans h12 (lt_trans h23 h34)) (lt_trans h23 h34)
      have h2 : q₁ * q₂ * q₃ < q₄ * q₄ * q₄ := Nat.mul_lt_mul'' h1 h34
      calc q₁ * q₂ * q₃ * q₄ < (q₄ * q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h2 hq₄_p.pos
        _ = q₄ ^ 4 := by ring
    exact_mod_cast h
  exact lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))

/-- **Public Theorem 1 (`EffectiveABC` ALONE, ALL `g ≥ 1`, Zero `Poly`, Zero `JRB`, Zero `hTV`)**:
Closes `ω(d) = 4, e₃ = e₄ = 1` across ALL `g ≥ 1` whenever:
- `q₀ = q₁` and `q₃ * q₄ ∣ σ 1 (q₂ ^ (2 * e₂))`, OR
- `q₀ = q₂` and any of: `¬ (q₄ ∣ σ(q₃²))`, `¬ (q₃ ∣ σ(q₄²))`, `q₃ * q₄ ∣ σ 1 (q₁ ^ (2 * e₁))`, or
  `¬ (q₂ ∣ σ(q₃²)) ∧ ¬ (q₂ ∣ σ(q₄²))`. -/
theorem lock_c_omega_four_all_g_q1_q2_both_hit_and_q2_ndvd_closed_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ q₀ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      P.m.factorization q₃ = 1 → P.m.factorization q₄ = 1 →
      ((q₀ = q₁ ∧ q₃ * q₄ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ∨
       (q₀ = q₂ ∧ (¬ (q₄ ∣ σ 1 (q₃ ^ 2)) ∨ ¬ (q₃ ∣ σ 1 (q₄ ^ 2)) ∨
                   q₃ * q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∨
                   (¬ (q₂ ∣ σ 1 (q₃ ^ 2)) ∧ ¬ (q₂ ∣ σ 1 (q₄ ^ 2)))))) →
      n < B := by
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_two_unbounded_exps_forced_of_abc K hABC 4 30 (by decide)
  let K48 : ℝ := K (1 / 48) ^ 48
  let C₂ : ℝ := (max 1 (K (1 / 96))) ^ 288
  let R_nr1 : ℝ := (K48 ^ 95 * (C₂ ^ 2116 * (K48 ^ 141) ^ 291) ^ 9310) ^ 4
  let R_nr2 : ℝ := (K48 * (C₂ ^ 46 * (K48 ^ 2) ^ 291) ^ 98) ^ 4
  let C500 : ℝ := (54 : ℝ) ^ 501 * (K (1 / 500) ^ 500) ^ 4
  let C96 : ℝ := (2 : ℝ) ^ 291 * K (1 / 96) ^ 288
  let R_m2 : ℝ := max (2 * C500) (2 * max 1 C96 * (C500 * C96))
  let C_p : ℝ := (2 : ℝ) ^ 2159 * K48 ^ 141
  let M2 : ℝ := (K (1 / 96) ^ 288) ^ 2159 * C_p ^ 291
  let R_m3 : ℝ := (2 * (K48 ^ 47 * M2 ^ 4603) ^ 2) ^ 4
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max (max R_nr1 R_nr2) (max R_m2 R_m3))
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_nuc B_rad,
    fun n hodd hperf P q₁ q₂ q₃ q₄ q₀ hα1 h12 h23 h34 hpf hq₀_m hp_dvd he3_1 he4_1 hcase ↦ ?_⟩
  by_cases hlt_nuc : n < B_nuc
  · exact lt_of_lt_of_le hlt_nuc (le_max_left _ _)
  have hBn : B_nuc ≤ n := by omega
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have h2u := hB_nuc n hodd hperf P hα1 hrad.1 hBn
  rw [hpf] at h2u
  obtain ⟨he1_gt, he2_gt⟩ := two_unb_q1_q2_of_e3_e4_one_lc4f h12 h23 h34 (by decide) he3_1 he4_1 h2u
  have he1_31 : 31 ≤ P.m.factorization q₁ := by omega
  have he2_31 : 31 ≤ P.m.factorization q₂ := by omega
  have hq0_12 : q₀ = q₁ ∨ q₀ = q₂ := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hclose_rad : (radical P.index : ℝ) < max (max R_nr1 R_nr2) (max R_m2 R_m3) →
      n < max B_nuc B_rad := fun hlt ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_trans hlt hR_nat))))
      (le_max_right _ _)
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  have hq2_5049 : (q₂ : ℝ) ^ 5049 < C₂ * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291 := by
    have h12r : (q₁ : ℝ) < (q₂ : ℝ) := Nat.cast_lt.mpr h12
    have hK96_le : K (1 / 96) ≤ max 1 (K (1 / 96)) := le_max_right _ _
    have hK96_p : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
    have h34_ge1 : (1 : ℝ) ≤ (q₃ : ℝ) * (q₄ : ℝ) := by
      have : 1 ≤ q₃ * q₄ := Nat.mul_pos hq₃_p.pos hq₄_p.pos; exact_mod_cast this
    rcases hq0_12 with rfl | rfl
    · have hraw := abc_nongen_erase_rad_lc4f K hABC 96 (by decide) hodd hperf P hα1 hq₀_m hp_dvd
        hq₂_d h12.ne'
      rw [show ((96 : ℕ) : ℝ) = 96 by norm_num, show 96 + 1 = 97 by decide, hrad.2.2.2.1] at hraw
      have hcomb : (q₂ : ℝ) ^ 5049 * (q₂ : ℝ) ^ 97 <
          (K (1 / 96) ^ 96 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 97) * (q₂ : ℝ) ^ 97 := by
        calc (q₂ : ℝ) ^ 5049 * (q₂ : ℝ) ^ 97 = (q₂ : ℝ) ^ 5146 :=
              pow_mul_pow_eq_lc4f (by norm_num : 5049 + 97 = 5146)
          _ ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 96 - 2) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_31; omega)
          _ < K (1 / 96) ^ 96 * ((q₀ * q₃ * q₄ : ℕ) : ℝ) ^ 97 := hraw
          _ = (K (1 / 96) ^ 96 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 97) * (q₀ : ℝ) ^ 97 := by
              push_cast; rw [mul_assoc, mul_pow]; ring
          _ < (K (1 / 96) ^ 96 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 97) * (q₂ : ℝ) ^ 97 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12r (Nat.cast_nonneg _) (by decide)) (by positivity)
      have hq2_97 := lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₂) _)
      have hK_le : K (1 / 96) ^ 96 ≤ C₂ :=
        le_trans (pow_le_pow_left₀ hK96_p.le hK96_le 96)
          (pow_le_pow_right₀ (le_max_left _ _) (by decide))
      have h34_le : ((q₃ : ℝ) * (q₄ : ℝ)) ^ 97 ≤ ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291 :=
        pow_le_pow_right₀ h34_ge1 (by decide)
      exact lt_of_lt_of_le hq2_97 (mul_le_mul hK_le h34_le (by positivity) hC₂_pos.le)
    · have hraw := elim_g_abc96_lc4f K hABC hodd hperf P hα1 hq₀_m hp_dvd (by omega)
      rw [hrad.2.2.2.1] at hraw
      have hcomb : (q₀ : ℝ) ^ 5049 * (q₀ : ℝ) ^ 291 <
          (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₀ : ℝ) ^ 291 := by
        calc (q₀ : ℝ) ^ 5049 * (q₀ : ℝ) ^ 291 = (q₀ : ℝ) ^ 5340 :=
              pow_mul_pow_eq_lc4f (by norm_num : 5049 + 291 = 5340)
          _ ≤ (q₀ : ℝ) ^ (188 * P.m.factorization q₀ - 488) :=
              pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_31; omega)
          _ < K (1 / 96) ^ 288 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 291 := hraw
          _ = (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₁ : ℝ) ^ 291 := by
              push_cast; rw [mul_assoc, mul_pow]; ring
          _ < (K (1 / 96) ^ 288 * ((q₃ : ℝ) * (q₄ : ℝ)) ^ 291) * (q₀ : ℝ) ^ 291 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h12r (Nat.cast_nonneg _) (by omega)) (by positivity)
      have hq2_291 := lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg q₀) _)
      have hK_le : K (1 / 96) ^ 288 ≤ C₂ := pow_le_pow_left₀ hK96_p.le hK96_le 288
      exact lt_of_lt_of_le hq2_291 (mul_le_mul_of_nonneg_right hK_le (by positivity))
  -- First eliminate non-reciprocal `Φ₃` via M1 for BOTH `q₀ = q₁` and `q₀ = q₂`.
  by_cases hrecip : q₄ ∣ σ 1 (q₃ ^ 2) ∧ q₃ ∣ σ 1 (q₄ ^ 2)
  · obtain ⟨hd4, hd3⟩ := hrecip
    rcases hcase with ⟨rfl, h34_dvd⟩ | ⟨rfl, hbr⟩
    · exact hclose_rad (lt_of_lt_of_le
        (general_A_both_hit_rad_bound_lc4f K hABC hodd hperf P hα1 h12 h23 h34 hpf hq₀_m hp_dvd
          he1_31 he2_31 he3_1 he4_1 hd4 hd3 (Or.inl ⟨rfl, h34_dvd⟩))
        (le_trans (le_max_left _ _) (le_max_right _ _)))
    · rcases hbr with hnd4 | hnd3 | h34_dvd | ⟨hnd2_3, hnd2_4⟩
      · exact absurd hd4 hnd4
      · exact absurd hd3 hnd3
      · exact hclose_rad (lt_of_lt_of_le
          (general_A_both_hit_rad_bound_lc4f K hABC hodd hperf P hα1 h12 h23 h34 hpf hq₀_m hp_dvd
            he1_31 he2_31 he3_1 he4_1 hd4 hd3 (Or.inr ⟨rfl, h34_dvd⟩))
          (le_trans (le_max_left _ _) (le_max_right _ _)))
      · by_cases h34_dvd : q₃ * q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁))
        · exact hclose_rad (lt_of_lt_of_le
            (general_A_both_hit_rad_bound_lc4f K hABC hodd hperf P hα1 h12 h23 h34 hpf hq₀_m hp_dvd
              he1_31 he2_31 he3_1 he4_1 hd4 hd3 (Or.inr ⟨rfl, h34_dvd⟩))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        · exact hclose_rad (lt_of_lt_of_le
            (q2_ndvd_not_both_lc4f K hABC hodd hperf P hα1 h12 h23 h34 hpf hq₀_m hp_dvd
              he1_31 he2_31 he3_1 he4_1 hd4 hd3 hnd2_3 hnd2_4 h34_dvd)
            (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have hnonrecip : ¬ (q₄ ∣ σ 1 (q₃ ^ 2)) ∨ ¬ (q₃ ∣ σ 1 (q₄ ^ 2)) := by
      by_cases h1 : q₄ ∣ σ 1 (q₃ ^ 2)
      · exact Or.inr fun h2 ↦ hrecip ⟨h1, h2⟩
      · exact Or.inl h1
    exact hclose_rad (lt_of_lt_of_le
      (q2_recip_forced_lc4f K hABC C₂ hC₂_pos hodd hperf P hα1 h12 h23 h34 hpf hq₀_m hp_dvd
        hq0_12 he3_1 he4_1 hq2_5049 hnonrecip)
      (le_max_left _ _))

/-! ### Block 2 — M4: Reusable `FourTermABC(1/2)` Shared-Prime Elimination Engine -/

private theorem sublist_cons_lc4f {α : Type*} {a : α} {l S : List α} (h : S.Sublist (a :: l)) :
    S.Sublist l ∨ ∃ S', S = a :: S' ∧ S'.Sublist l := by
  cases h with
  | cons _ h' => exact Or.inl h'
  | cons_cons _ h' => exact Or.inr ⟨_, rfl, h'⟩

/-- **M4 (`four_term_eliminate_shared_prime_lc4f`)**: Reusable `FourTermABC(1/2)` engine.
Eliminates a shared prime `q₄` from `q₄ * u_a = σ 1 (a ^ (2 * e_a))` and
`q₄ * u_b = σ 1 (b ^ (2 * e_b))` using `A₁ := (a - 1) * u_a`, `B₁ := (b - 1) * u_b`,
`G := Nat.gcd A₁ B₁`, yielding `(q₄ : ℝ) ^ 2 < K4 (1 / 2) ^ 2 * ((a : ℝ) * (b : ℝ)) ^ 14 * (c : ℝ) ^ 7`
(allowing `c = 1` cleanly). -/
private theorem four_term_eliminate_shared_prime_lc4f
    (K4 : ℝ → ℝ) (h4ABC : FourTermABCConjectureStmt K4)
    {a b q₄ c e_a e_b : ℕ}
    (ha_p : a.Prime) (hb_p : b.Prime) (hq4_p : q₄.Prime)
    (hab : a ≠ b) (hc : 0 < c) (hea : 1 ≤ e_a) (heb : 1 ≤ e_b)
    (hq4_a : q₄ ∣ σ 1 (a ^ (2 * e_a))) (hq4_b : q₄ ∣ σ 1 (b ^ (2 * e_b)))
    (hdiv_ua : ∀ r, r.Prime → r ∣ σ 1 (a ^ (2 * e_a)) / q₄ → r ∣ a * b * c)
    (hdiv_ub : ∀ r, r.Prime → r ∣ σ 1 (b ^ (2 * e_b)) / q₄ → r ∣ a * b * c) :
    (q₄ : ℝ) ^ 2 < K4 (1 / 2) ^ 2 * ((a : ℝ) * (b : ℝ)) ^ 14 * (c : ℝ) ^ 7 := by
  obtain ⟨hK4_pos, hNT4⟩ := h4ABC (1 / 2) (by norm_num)
  have hσa_pos : 0 < σ 1 (a ^ (2 * e_a)) := sigma_prime_pow_pos_lc4f ha_p (2 * e_a)
  have hσb_pos : 0 < σ 1 (b ^ (2 * e_b)) := sigma_prime_pow_pos_lc4f hb_p (2 * e_b)
  set u_a : ℕ := σ 1 (a ^ (2 * e_a)) / q₄
  set u_b : ℕ := σ 1 (b ^ (2 * e_b)) / q₄
  have hua_eq : q₄ * u_a = σ 1 (a ^ (2 * e_a)) := Nat.mul_div_cancel' hq4_a
  have hub_eq : q₄ * u_b = σ 1 (b ^ (2 * e_b)) := Nat.mul_div_cancel' hq4_b
  have hua_pos : 0 < u_a := Nat.div_pos (Nat.le_of_dvd hσa_pos hq4_a) hq4_p.pos
  have hub_pos : 0 < u_b := Nat.div_pos (Nat.le_of_dvd hσb_pos hq4_b) hq4_p.pos
  have ham1_pos : 0 < a - 1 := by have := ha_p.two_le; omega
  have hbm1_pos : 0 < b - 1 := by have := hb_p.two_le; omega
  -- Include `(a - 1)` and `(b - 1)` inside `A₁, B₁` so `G := Nat.gcd A₁ B₁` is the global 4-term gcd.
  set A₁ : ℕ := (a - 1) * u_a
  set B₁ : ℕ := (b - 1) * u_b
  have hA1_pos : 0 < A₁ := Nat.mul_pos ham1_pos hua_pos
  have hB1_pos : 0 < B₁ := Nat.mul_pos hbm1_pos hub_pos
  have hgeom_a : 1 + A₁ * q₄ = a ^ (2 * e_a + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow ha_p (2 * e_a)
    rw [← hua_eq] at h; dsimp only [A₁]; linarith
  have hgeom_b : 1 + B₁ * q₄ = b ^ (2 * e_b + 1) := by
    have h := one_add_pred_mul_sigma_one_prime_pow hb_p (2 * e_b)
    rw [← hub_eq] at h; dsimp only [B₁]; linarith
  set G : ℕ := Nat.gcd A₁ B₁
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B₁ hA1_pos
  set A' : ℕ := A₁ / G
  set B' : ℕ := B₁ / G
  have hGA : G * A' = A₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left A₁ B₁)
  have hGB : G * B' = B₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right A₁ B₁)
  have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA1_pos (Nat.gcd_dvd_left A₁ B₁)) hG_pos
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB1_pos (Nat.gcd_dvd_right A₁ B₁)) hG_pos
  have hcop' : Nat.Coprime A' B' := Nat.coprime_div_gcd_div_gcd hG_pos
  have hpow_a_gt1 : 1 < a ^ (2 * e_a + 1) := by
    have h := Nat.pow_le_pow_right ha_p.pos (show 1 ≤ 2 * e_a + 1 by omega)
    rw [pow_one] at h; have := ha_p.two_le; omega
  have hpow_b_gt1 : 1 < b ^ (2 * e_b + 1) := by
    have h := Nat.pow_le_pow_right hb_p.pos (show 1 ≤ 2 * e_b + 1 by omega)
    rw [pow_one] at h; have := hb_p.two_le; omega
  have hA'_ne_B' : A' ≠ B' := by
    intro hAB
    have hA1_eq_B1 : A₁ = B₁ := by rw [← hGA, ← hGB, hAB]
    have hpow_eq : a ^ (2 * e_a + 1) = b ^ (2 * e_b + 1) := by rw [← hgeom_a, ← hgeom_b, hA1_eq_B1]
    have ha_dvd_b : a ∣ b :=
      ha_p.dvd_of_dvd_pow (hpow_eq ▸ dvd_pow_self a (by omega : 2 * e_a + 1 ≠ 0))
    exact hab ((hb_p.eq_one_or_self_of_dvd a ha_dvd_b).resolve_left ha_p.ne_one)
  let y₀ : ℤ := (B' * a ^ (2 * e_a + 1) : ℕ)
  let y₁ : ℤ := -((A' * b ^ (2 * e_b + 1) : ℕ) : ℤ)
  let y₂ : ℤ := (A' : ℤ)
  let y₃ : ℤ := -(B' : ℤ)
  let L : List ℤ := [y₀, y₁, y₂, y₃]
  have hy0_pos : 0 < y₀ := by
    dsimp only [y₀]; exact_mod_cast Nat.mul_pos hB'_pos (pow_pos ha_p.pos _)
  have hy1_neg : y₁ < 0 := by
    dsimp only [y₁]
    have hpos : (0 : ℤ) < ((A' * b ^ (2 * e_b + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hA'_pos (pow_pos hb_p.pos _)
    omega
  have hy2_pos : 0 < y₂ := by dsimp only [y₂]; exact_mod_cast hA'_pos
  have hy3_neg : y₃ < 0 := by
    dsimp only [y₃]
    have : (0 : ℤ) < (B' : ℤ) := by exact_mod_cast hB'_pos
    omega
  have hsum0 : y₀ + y₁ + y₂ + y₃ = 0 := by
    have hG_zpos : (0 : ℤ) < (G : ℤ) := by exact_mod_cast hG_pos
    have hmul0 : (G : ℤ) * (y₀ + y₁ + y₂ + y₃) = 0 := by
      have h1 : (G : ℤ) * (A' : ℤ) = (A₁ : ℤ) := by exact_mod_cast hGA
      have h2 : (G : ℤ) * (B' : ℤ) = (B₁ : ℤ) := by exact_mod_cast hGB
      have h3 : (1 : ℤ) + (A₁ : ℤ) * (q₄ : ℤ) = (a : ℤ) ^ (2 * e_a + 1) := by exact_mod_cast hgeom_a
      have h4 : (1 : ℤ) + (B₁ : ℤ) * (q₄ : ℤ) = (b : ℤ) ^ (2 * e_b + 1) := by exact_mod_cast hgeom_b
      dsimp only [y₀, y₁, y₂, y₃]; push_cast
      calc (G : ℤ) * ((B' : ℤ) * (a : ℤ) ^ (2 * e_a + 1) +
              -((A' : ℤ) * (b : ℤ) ^ (2 * e_b + 1)) + (A' : ℤ) + -(B' : ℤ))
          = ((G : ℤ) * (B' : ℤ)) * ((a : ℤ) ^ (2 * e_a + 1) - 1) -
              ((G : ℤ) * (A' : ℤ)) * ((b : ℤ) ^ (2 * e_b + 1) - 1) := by ring
        _ = (B₁ : ℤ) * ((A₁ : ℤ) * (q₄ : ℤ)) - (A₁ : ℤ) * ((B₁ : ℤ) * (q₄ : ℤ)) := by
            rw [h1, h2, ← h3, ← h4]; ring
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul0).resolve_left hG_zpos.ne'
  have hL_sum : L.sum = 0 := by
    dsimp only [L]; simp only [List.sum_cons, List.sum_nil, add_zero]; linarith
  have hL_ne0 : ∀ x ∈ L, x ≠ 0 := fun x hx ↦ by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hL_gcd : L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 := by
    dsimp only [L, y₀, y₁, y₂, y₃]
    simp only [List.foldr_cons, List.foldr_nil, Int.natAbs_natCast, Int.natAbs_neg,
      Nat.gcd_zero_right]
    rw [hcop'.gcd_eq_one, Nat.gcd_one_right, Nat.gcd_one_right]
  have hy03_pos : 0 < y₀ + y₃ := by
    dsimp only [y₀, y₃]; push_cast
    have hlt : B' < B' * a ^ (2 * e_a + 1) := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow_a_gt1 hB'_pos
    have : (B' : ℤ) < (B' : ℤ) * (a : ℤ) ^ (2 * e_a + 1) := by exact_mod_cast hlt
    linarith
  have hy12_neg : y₁ + y₂ < 0 := by
    dsimp only [y₁, y₂]; push_cast
    have hlt : A' < A' * b ^ (2 * e_b + 1) := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow_b_gt1 hA'_pos
    have : (A' : ℤ) < (A' : ℤ) * (b : ℤ) ^ (2 * e_b + 1) := by exact_mod_cast hlt
    linarith
  have hy23_ne : y₂ + y₃ ≠ 0 := by
    intro h0; dsimp only [y₂, y₃] at h0; exact hA'_ne_B' (by omega)
  have hL_nosub : ∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0 := by
    intro S hsub hne hlen
    dsimp only [L] at hsub hlen
    rcases sublist_cons_lc4f hsub with h1 | ⟨S1, rfl, h1⟩ <;>
    rcases sublist_cons_lc4f h1 with h2 | ⟨S2, rfl, h2⟩ <;>
    rcases sublist_cons_lc4f h2 with h3 | ⟨S3, rfl, h3⟩ <;>
    rcases sublist_cons_lc4f h3 with h4 | ⟨S4, rfl, h4⟩ <;>
    rw [List.sublist_nil.mp h4] at hne hlen ⊢
    · exact absurd rfl hne
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; exact hy23_ne
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; intro hs; linarith
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero]; intro hs; linarith
    · simp only [List.sum_cons, List.sum_nil, add_zero]; intro hs; exact hy23_ne (by linarith)
    · simp only [List.sum_cons, List.sum_nil, add_zero]; intro hs; linarith
    · simp only [List.sum_cons, List.sum_nil, add_zero]; intro hs; linarith
    · simp only [List.length_cons, List.length_nil] at hlen; omega
  have hbound := hNT4 L rfl hL_ne0 hL_gcd hL_sum hL_nosub y₀
    (by simp only [L, List.mem_cons, true_or])
  have hrad_le : radical (L.map Int.natAbs).prod ≤ (a * b) ^ 2 * c := by
    have hstep : radical (L.map Int.natAbs).prod ≤ a * b * c * (a - 1) * (b - 1) := by
      refine radical_le_of_prime_dvd_lc4f
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha_p.pos hb_p.pos) hc) ham1_pos) hbm1_pos)
        fun r hr hpd ↦ ?_
      dsimp only [L, y₀, y₁, y₂, y₃] at hpd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Int.natAbs_natCast, Int.natAbs_neg, mul_one] at hpd
      have hrA' : r ∣ A' → r ∣ a * b * c * (a - 1) * (b - 1) := fun h ↦ by
        have h1 : r ∣ (a - 1) * u_a := dvd_trans h ⟨G, by rw [mul_comm A' G]; exact hGA.symm⟩
        rcases hr.dvd_mul.mp h1 with hm1 | hua
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm1 _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdiv_ua r hr hua) _) _
      have hrB' : r ∣ B' → r ∣ a * b * c * (a - 1) * (b - 1) := fun h ↦ by
        have h1 : r ∣ (b - 1) * u_b := dvd_trans h ⟨G, by rw [mul_comm B' G]; exact hGB.symm⟩
        rcases hr.dvd_mul.mp h1 with hm1 | hub
        · exact dvd_mul_of_dvd_right hm1 _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdiv_ub r hr hub) _) _
      rcases hr.dvd_mul.mp hpd with h0 | h123
      · rcases hr.dvd_mul.mp h0 with hB | hpa
        · exact hrB' hB
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hpa) _) _) _) _
      · rcases hr.dvd_mul.mp h123 with h1 | h23
        · rcases hr.dvd_mul.mp h1 with hA | hpb
          · exact hrA' hA
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hpb) _) _) _) _
        · rcases hr.dvd_mul.mp h23 with hA | hB
          · exact hrA' hA
          · exact hrB' hB
    refine le_trans hstep ?_
    have hle1 : (a - 1) * (b - 1) ≤ a * b := Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)
    calc a * b * c * (a - 1) * (b - 1) = (a * b) * ((a - 1) * (b - 1)) * c := by ring
      _ ≤ (a * b) * (a * b) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left (a * b) hle1)
      _ = (a * b) ^ 2 * c := by ring
  have hq4_lt_y0 : q₄ < y₀.natAbs := by
    dsimp only [y₀]; rw [Int.natAbs_natCast]
    have h1 : q₄ < a ^ (2 * e_a + 1) := by
      have : q₄ ≤ A₁ * q₄ := Nat.le_mul_of_pos_left q₄ hA1_pos
      omega
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ hB'_pos)
  have hq4_r : (q₄ : ℝ) < K4 (1 / 2) * (((a * b) ^ 2 * c : ℕ) : ℝ) ^ ((3 : ℝ) + 1 / 2) :=
    lt_of_lt_of_le (lt_trans (Nat.cast_lt.mpr hq4_lt_y0) hbound)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by norm_num)) hK4_pos.le)
  have hsq := pow_lt_pow_left₀ hq4_r (Nat.cast_nonneg q₄) (by decide : 2 ≠ 0)
  have hrpow : ((((a * b) ^ 2 * c : ℕ) : ℝ) ^ ((3 : ℝ) + 1 / 2)) ^ 2 =
      ((a : ℝ) * (b : ℝ)) ^ 14 * (c : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((3 : ℝ) + 1 / 2) * (2 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast; rw [mul_pow, ← pow_mul]
  rw [mul_pow, hrpow, ← mul_assoc] at hsq
  exact hsq

/-! ### Block 3 — M5: Pocket (I) `q₀ = q₄, e₄ = 1` (Public Theorems 2 & 3) -/

/-- **Public Theorem 2 (Pocket (I) `q₀ = q₄, e₄ = 1` Two-Hit Closure — `EffectiveABC + FourTermABC`,
ALL `g ≥ 1`, Zero `Poly`, Zero `JRB`, Zero `hTV`)**:
Closes `ω(d) = 4, q₀ = q₄, e₄ = 1` whenever two distinct primes `a, b ∈ {q₁, q₂, q₃}` with
`14 ≤ e_a, e_b` both satisfy `q₄ ∣ σ(a^(2e_a))` and `q₄ ∣ σ(b^(2e_b))` (margin `188830 > 0`). -/
theorem lock_c_omega_four_pocket1_q4_e4_one_two_hit_of_four_term_abc
    (K K4 : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (h4ABC : FourTermABCConjectureStmt K4) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ a b : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      P.m.factorization q₄ = 1 →
      a ∈ ({q₁, q₂, q₃} : Finset ℕ) → b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a →
      14 ≤ P.m.factorization a → 14 ≤ P.m.factorization b →
      q₄ ∣ σ 1 (a ^ (2 * P.m.factorization a)) →
      q₄ ∣ σ 1 (b ^ (2 * P.m.factorization b)) →
      n < B := by
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK4_p : 0 < K4 (1 / 2) := (h4ABC (1 / 2) (by norm_num)).1
  let K48 : ℝ := K (1 / 48) ^ 48
  let C₁ : ℝ := K4 (1 / 2) ^ 92 * K48 ^ 7
  let C₂ : ℝ := K48 ^ 95
  let M_ab : ℝ := C₂ ^ 92 * C₁ ^ 2254
  let R_bd : ℝ := (C₁ * M_ab ^ 987) ^ 4
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt R_bd
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨B_rad, fun n hodd hperf P q₁ q₂ q₃ q₄ a b hα1 h12 h23 h34 hpf hq₄_m hp_dvd he4_1
    ha_mem hb_er hea_14 heb_14 hq4_a hq4_b ↦ ?_⟩
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; positivity
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_m
  have hb_ne_a : b ≠ a := Finset.ne_of_mem_erase hb_er
  have hb_mem : b ∈ ({q₁, q₂, q₃} : Finset ℕ) := Finset.mem_of_mem_erase hb_er
  -- Extract the unique third prime `c ∈ {q₁, q₂, q₃} \ {a, b}`.
  have hex_c : ∃ c : ℕ, c ∈ ({q₁, q₂, q₃} : Finset ℕ) ∧ c ≠ a ∧ c ≠ b ∧
      ({q₁, q₂, q₃} : Finset ℕ) = {a, b, c} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl
    · exact absurd rfl hb_ne_a
    · exact ⟨q₃, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
        (lt_trans h12 h23).ne', h23.ne', rfl⟩
    · exact ⟨q₂, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
        h12.ne', h23.ne, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨q₃, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true],
        h23.ne', (lt_trans h12 h23).ne', by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact absurd rfl hb_ne_a
    · exact ⟨q₁, by simp only [Finset.mem_insert, true_or],
        h12.ne, (lt_trans h12 h23).ne, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨q₂, by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
        h23.ne, h12.ne', by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨q₁, by simp only [Finset.mem_insert, true_or],
        (lt_trans h12 h23).ne, h12.ne, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact absurd rfl hb_ne_a
  obtain ⟨c, hc_mem, hca, hcb, h123_eq⟩ := hex_c
  have hmem_lt4 : ∀ x ∈ ({q₁, q₂, q₃} : Finset ℕ), x ∈ P.index.primeFactors ∧ x < q₄ := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by rw [hpf]; simp only [Finset.mem_insert, true_or], lt_trans h12 (lt_trans h23 h34)⟩
    · exact ⟨by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true], lt_trans h23 h34⟩
    · exact ⟨by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true], h34⟩
  obtain ⟨ha_d, ha_lt4⟩ := hmem_lt4 a ha_mem
  obtain ⟨hb_d, hb_lt4⟩ := hmem_lt4 b hb_mem
  obtain ⟨hc_d, hc_lt4⟩ := hmem_lt4 c hc_mem
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_d
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_d
  have hc_p : c.Prime := Nat.prime_of_mem_primeFactors hc_d
  have hpf_abc : P.index.primeFactors = {a, b, c, q₄} := by
    rw [hpf]; ext x
    have hx : x ∈ ({q₁, q₂, q₃} : Finset ℕ) ↔ x ∈ ({a, b, c} : Finset ℕ) := by rw [h123_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    clear * - hx; tauto
  have hec_pos : 1 ≤ P.m.factorization c := (prime_mem_m_of_mem_index_lc4f P hc_d).2
  set e_a := P.m.factorization a
  set e_b := P.m.factorization b
  set e_c := P.m.factorization c
  have hσa_pos : 0 < σ 1 (a ^ (2 * e_a)) := sigma_prime_pow_pos_lc4f ha_p (2 * e_a)
  have hσb_pos : 0 < σ 1 (b ^ (2 * e_b)) := sigma_prime_pow_pos_lc4f hb_p (2 * e_b)
  have hσc_pos : 0 < σ 1 (c ^ (2 * e_c)) := sigma_prime_pow_pos_lc4f hc_p (2 * e_c)
  have hS_sub : ({a, b, c} : Finset ℕ) ⊆ P.m.primeFactors.erase q₄ := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rcases hr with rfl | rfl | rfl
      · exact ha_lt4.ne
      · exact hb_lt4.ne
      · exact hc_lt4.ne
    · rcases hr with rfl | rfl | rfl
      · exact (prime_mem_m_of_mem_index_lc4f P ha_d).1
      · exact (prime_mem_m_of_mem_index_lc4f P hb_d).1
      · exact (prime_mem_m_of_mem_index_lc4f P hc_d).1
  have hprod_dvd : σ 1 (a ^ (2 * e_a)) * σ 1 (b ^ (2 * e_b)) * σ 1 (c ^ (2 * e_c)) ∣ P.index := by
    have h := sigma_prod_dvd_index_lc4f hodd hperf P hα1 hq₄_m hp_dvd {a, b, c} hS_sub
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; exact hcb.symm),
      Finset.prod_singleton, ← mul_assoc] at h
    exact h
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hfac_q4 : (σ 1 (a ^ (2 * e_a))).factorization q₄ + (σ 1 (b ^ (2 * e_b))).factorization q₄ +
      (σ 1 (c ^ (2 * e_c))).factorization q₄ ≤ 2 := by
    have h1 := (Nat.factorization_le_iff_dvd
      (Nat.mul_pos (Nat.mul_pos hσa_pos hσb_pos) hσc_pos).ne' (index_pos_lc4f P).ne').mpr hprod_dvd q₄
    have h2 := (Nat.factorization_le_iff_dvd (index_pos_lc4f P).ne'
      (pow_ne_zero 2 (m_pos_lc4f P).ne')).mpr hd_m2 q₄
    rw [Nat.factorization_mul (Nat.mul_pos hσa_pos hσb_pos).ne' hσc_pos.ne',
      Nat.factorization_mul hσa_pos.ne' hσb_pos.ne', add_apply, add_apply] at h1
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he4_1, mul_one] at h2
    exact le_trans h1 h2
  have hv4_a : (σ 1 (a ^ (2 * e_a))).factorization q₄ = 1 := by
    have h1 := (hq₄_p.dvd_iff_one_le_factorization hσa_pos.ne').mp hq4_a
    have h2 := (hq₄_p.dvd_iff_one_le_factorization hσb_pos.ne').mp hq4_b
    clear * - hfac_q4 h1 h2; omega
  have hv4_b : (σ 1 (b ^ (2 * e_b))).factorization q₄ = 1 := by
    have h1 := (hq₄_p.dvd_iff_one_le_factorization hσa_pos.ne').mp hq4_a
    have h2 := (hq₄_p.dvd_iff_one_le_factorization hσb_pos.ne').mp hq4_b
    clear * - hfac_q4 h1 h2; omega
  have hv4_c : (σ 1 (c ^ (2 * e_c))).factorization q₄ = 0 := by
    clear * - hfac_q4 hv4_a hv4_b; omega
  have hnd4_c : ¬ (q₄ ∣ σ 1 (c ^ (2 * e_c))) := fun hd ↦ by
    have h1 := (hq₄_p.dvd_iff_one_le_factorization hσc_pos.ne').mp hd
    clear * - hv4_c h1; omega
  have hdiv_ua : ∀ r, r.Prime → r ∣ σ 1 (a ^ (2 * e_a)) / q₄ → r ∣ a * b * c := fun r hr hru ↦ by
    have hrσ : r ∣ σ 1 (a ^ (2 * e_a)) :=
      dvd_trans hru ⟨q₄, by rw [mul_comm _ q₄]; exact (Nat.mul_div_cancel' hq4_a).symm⟩
    have hr_ne4 : r ≠ q₄ := fun h ↦ by
      subst r
      have hsq : q₄ ^ 2 ∣ σ 1 (a ^ (2 * e_a)) := by
        rw [sq, ← Nat.mul_div_cancel' hq4_a]; exact Nat.mul_dvd_mul_left q₄ hru
      have h2 := (hq₄_p.pow_dvd_iff_le_factorization hσa_pos.ne').mp hsq
      clear * - hv4_a h2; omega
    have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
        (index_pos_lc4f P).ne'⟩
    rw [hpf_abc] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
    · exact absurd rfl hr_ne4
  have hdiv_ub : ∀ r, r.Prime → r ∣ σ 1 (b ^ (2 * e_b)) / q₄ → r ∣ a * b * c := fun r hr hru ↦ by
    have hrσ : r ∣ σ 1 (b ^ (2 * e_b)) :=
      dvd_trans hru ⟨q₄, by rw [mul_comm _ q₄]; exact (Nat.mul_div_cancel' hq4_b).symm⟩
    have hr_ne4 : r ≠ q₄ := fun h ↦ by
      subst r
      have hsq : q₄ ^ 2 ∣ σ 1 (b ^ (2 * e_b)) := by
        rw [sq, ← Nat.mul_div_cancel' hq4_b]; exact Nat.mul_dvd_mul_left q₄ hru
      have h2 := (hq₄_p.pow_dvd_iff_le_factorization hσb_pos.ne').mp hsq
      clear * - hv4_b h2; omega
    have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
        (index_pos_lc4f P).ne'⟩
    rw [hpf_abc] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
    rcases hrd with rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
    · exact absurd rfl hr_ne4
  -- Step 1: M4 gives `q₄ ^ 2 < K4(1/2)^2 * (a * b)^14 * c^7`.
  have h4t := four_term_eliminate_shared_prime_lc4f K4 h4ABC ha_p hb_p hq₄_p hb_ne_a.symm
    hc_p.pos (by clear * - hea_14; omega) (by clear * - heb_14; omega) hq4_a hq4_b hdiv_ua hdiv_ub
  -- Step 2: `¬(q₄ ∣ σ(c^(2e_c)))` ⇒ `c ^ 46 < K48 * (a * b) ^ 49`.
  have hc_46 : (c : ℝ) ^ 46 < K48 * ((a : ℝ) * (b : ℝ)) ^ 49 := by
    have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) c e_c (a * b) hc_p hec_pos
      (Nat.mul_pos ha_p.pos hb_p.pos) fun r hr hrσ ↦ by
        have hcop := coprime_prime_sigma_one_prime_pow hc_p (2 * e_c)
        have hr_nec : r ≠ c := fun h ↦ by
          subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
        have hr_ne4 : r ≠ q₄ := fun h ↦ hnd4_c (h ▸ hrσ)
        have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
        rw [hpf_abc] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
        rcases hrd with rfl | rfl | rfl | rfl
        · exact dvd_mul_right _ _
        · exact dvd_mul_left _ _
        · exact absurd rfl hr_nec
        · exact absurd rfl hr_ne4
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc_p.one_le)
      (by clear * - hec_pos; omega : 46 ≤ (2 * e_c - 1) * 48 - 2)) hraw
    simpa only [K48, Nat.cast_mul] using h1
  -- Step 3: Substitute `c ^ 46` into M4 ⇒ `q₄ ^ 92 < C₁ * (a * b) ^ 987`.
  have hq4_92 : (q₄ : ℝ) ^ 92 < C₁ * ((a : ℝ) * (b : ℝ)) ^ 987 := by
    have h46 := pow_lt_pow_left₀ h4t (by positivity) (by decide : 46 ≠ 0)
    have h7 := pow_lt_pow_left₀ hc_46 (by positivity) (by decide : 7 ≠ 0)
    calc (q₄ : ℝ) ^ 92 = ((q₄ : ℝ) ^ 2) ^ 46 := (pow_pow_eq_lc4f (by decide : 2 * 46 = 92)).symm
      _ < (K4 (1 / 2) ^ 2 * ((a : ℝ) * (b : ℝ)) ^ 14 * (c : ℝ) ^ 7) ^ 46 := h46
      _ = K4 (1 / 2) ^ 92 * ((a : ℝ) * (b : ℝ)) ^ 644 * ((c : ℝ) ^ 46) ^ 7 := by
          rw [mul_pow, mul_pow, pow_pow_eq_lc4f (by decide : 2 * 46 = 92),
            pow_pow_eq_lc4f (by norm_num : 14 * 46 = 644),
            pow_pow_eq_lc4f (by norm_num : 7 * 46 = 322),
            pow_pow_eq_lc4f (by norm_num : 46 * 7 = 322)]
      _ < K4 (1 / 2) ^ 92 * ((a : ℝ) * (b : ℝ)) ^ 644 * (K48 * ((a : ℝ) * (b : ℝ)) ^ 49) ^ 7 :=
          mul_lt_mul_of_pos_left h7 (mul_pos (pow_pos hK4_p 92)
            (pow_pos (mul_pos (Nat.cast_pos.mpr ha_p.pos) (Nat.cast_pos.mpr hb_p.pos)) 644))
      _ = C₁ * ((a : ℝ) * (b : ℝ)) ^ 987 := by
          dsimp only [C₁]
          rw [mul_pow K48, pow_pow_eq_lc4f (by norm_num : 49 * 7 = 343)]
          have hre : ∀ x y z w : ℝ, x * y * (z * w) = (x * z) * (y * w) := fun _ _ _ _ ↦ by ring
          rw [hre, pow_mul_pow_eq_lc4f (by norm_num : 644 + 343 = 987)]
  -- Step 4: `abc(1/48)` on `a` and `b` (`14 ≤ e_a, e_b`) + `c ^ 46` ⇒ `(a * b) ^ 26234 < C₂ * q₄ ^ 2254`.
  have ha_1294 : (a : ℝ) ^ 1294 < K48 * ((b : ℝ) * (c : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) a e_a (b * c * q₄) ha_p
      (by omega) (Nat.mul_pos (Nat.mul_pos hb_p.pos hc_p.pos) hq₄_p.pos) fun r hr hrσ ↦ by
        have hcop := coprime_prime_sigma_one_prime_pow ha_p (2 * e_a)
        have hr_nea : r ≠ a := fun h ↦ by
          subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
        have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
            (index_pos_lc4f P).ne'⟩
        rw [hpf_abc] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
        rcases hrd with rfl | rfl | rfl | rfl
        · exact absurd rfl hr_nea
        · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr ha_p.one_le)
      (by clear * - hea_14; omega : 1294 ≤ (2 * e_a - 1) * 48 - 2)) hraw
    simpa only [K48, Nat.cast_mul] using h1
  have hb_1294 : (b : ℝ) ^ 1294 < K48 * ((a : ℝ) * (c : ℝ) * (q₄ : ℝ)) ^ 49 := by
    have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) b e_b (a * c * q₄) hb_p
      (by omega) (Nat.mul_pos (Nat.mul_pos ha_p.pos hc_p.pos) hq₄_p.pos) fun r hr hrσ ↦ by
        have hcop := coprime_prime_sigma_one_prime_pow hb_p (2 * e_b)
        have hr_neb : r ≠ b := fun h ↦ by
          subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
        have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_right _ _) hprod_dvd)),
            (index_pos_lc4f P).ne'⟩
        rw [hpf_abc] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
        rcases hrd with rfl | rfl | rfl | rfl
        · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        · exact absurd rfl hr_neb
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
    rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
    have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hb_p.one_le)
      (by clear * - heb_14; omega : 1294 ≤ (2 * e_b - 1) * 48 - 2)) hraw
    simpa only [K48, Nat.cast_mul] using h1
  have hab_1245 : ((a : ℝ) * (b : ℝ)) ^ 1245 < K48 ^ 2 * (c : ℝ) ^ 98 * (q₄ : ℝ) ^ 98 := by
    have hcomb : ((a : ℝ) * (b : ℝ)) ^ 1245 * ((a : ℝ) * (b : ℝ)) ^ 49 <
        (K48 ^ 2 * (c : ℝ) ^ 98 * (q₄ : ℝ) ^ 98) * ((a : ℝ) * (b : ℝ)) ^ 49 := by
      have hL : ((a : ℝ) * (b : ℝ)) ^ 1245 * ((a : ℝ) * (b : ℝ)) ^ 49 =
          (a : ℝ) ^ 1294 * (b : ℝ) ^ 1294 := by
        rw [pow_mul_pow_eq_lc4f (by norm_num : 1245 + 49 = 1294), mul_pow]
      have hR : (K48 * ((b : ℝ) * (c : ℝ) * (q₄ : ℝ)) ^ 49) *
          (K48 * ((a : ℝ) * (c : ℝ) * (q₄ : ℝ)) ^ 49) =
          (K48 ^ 2 * (c : ℝ) ^ 98 * (q₄ : ℝ) ^ 98) * ((a : ℝ) * (b : ℝ)) ^ 49 := by
        simp only [mul_pow]
        have hre : ∀ k x y z w : ℝ, (k * (y * z * w)) * (k * (x * z * w)) =
            (k ^ 2 * (z * z) * (w * w)) * (x * y) := fun _ _ _ _ _ ↦ by ring
        rw [hre, pow_mul_pow_eq_lc4f (by decide : 49 + 49 = 98),
          pow_mul_pow_eq_lc4f (by decide : 49 + 49 = 98)]
      rw [hL, ← hR]
      exact mul_lt_mul'' ha_1294 hb_1294 (by positivity) (by positivity)
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hab_26234 : ((a : ℝ) * (b : ℝ)) ^ 26234 < C₂ * (q₄ : ℝ) ^ 2254 := by
    have h23 := pow_lt_pow_left₀ hab_1245 (by positivity) (by decide : 23 ≠ 0)
    have h49 := pow_lt_pow_left₀ hc_46 (by positivity) (by decide : 49 ≠ 0)
    have hcomb : ((a : ℝ) * (b : ℝ)) ^ 26234 * ((a : ℝ) * (b : ℝ)) ^ 2401 <
        (C₂ * (q₄ : ℝ) ^ 2254) * ((a : ℝ) * (b : ℝ)) ^ 2401 := by
      calc ((a : ℝ) * (b : ℝ)) ^ 26234 * ((a : ℝ) * (b : ℝ)) ^ 2401
          = (((a : ℝ) * (b : ℝ)) ^ 1245) ^ 23 := by
            rw [pow_mul_pow_eq_lc4f (by norm_num : 26234 + 2401 = 28635),
              pow_pow_eq_lc4f (by norm_num : 1245 * 23 = 28635)]
        _ < (K48 ^ 2 * (c : ℝ) ^ 98 * (q₄ : ℝ) ^ 98) ^ 23 := h23
        _ = (K48 ^ 46 * (q₄ : ℝ) ^ 2254) * ((c : ℝ) ^ 46) ^ 49 := by
            rw [mul_pow, mul_pow, pow_pow_eq_lc4f (by decide : 2 * 23 = 46),
              pow_pow_eq_lc4f (by norm_num : 98 * 23 = 2254),
              pow_pow_eq_lc4f (by norm_num : 98 * 23 = 2254),
              pow_pow_eq_lc4f (by norm_num : 46 * 49 = 2254)]
            have hre : ∀ x y z : ℝ, x * y * z = (x * z) * y := fun _ _ _ ↦ by ring
            exact hre _ _ _
        _ < (K48 ^ 46 * (q₄ : ℝ) ^ 2254) * (K48 * ((a : ℝ) * (b : ℝ)) ^ 49) ^ 49 :=
            mul_lt_mul_of_pos_left h49 (mul_pos (pow_pos hK48_pos 46)
              (pow_pos (Nat.cast_pos.mpr hq₄_p.pos) 2254))
        _ = (C₂ * (q₄ : ℝ) ^ 2254) * ((a : ℝ) * (b : ℝ)) ^ 2401 := by
            dsimp only [C₂]
            rw [mul_pow, pow_pow_eq_lc4f (by norm_num : 49 * 49 = 2401)]
            have hre : ∀ x y z w : ℝ, (x * y) * (z * w) = ((x * z) * y) * w := fun _ _ _ _ ↦ by ring
            rw [hre, pow_mul_pow_eq_lc4f (by norm_num : 46 + 49 = 95)]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Step 5: Eliminate `q₄` (`92 * 26234 - 987 * 2254 = 188830 > 0`).
  have hab_ge1 : (1 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    have : 1 ≤ a * b := Nat.mul_pos ha_p.pos hb_p.pos; exact_mod_cast this
  have hab_lt : (a : ℝ) * (b : ℝ) < M_ab := elim_two_pow_lc4f hab_ge1
    (Nat.cast_pos.mpr hq₄_p.pos) hC₂_pos hC₁_pos (by decide) (by decide) (by decide)
    (by norm_num : 188830 + 2254 * 987 = 26234 * 92) hab_26234 hq4_92
  have hq4_lt : (q₄ : ℝ) < C₁ * M_ab ^ 987 :=
    lt_of_le_of_lt (real_le_pow_lc4f (k := 92) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
      (lt_trans hq4_92 (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hab_lt (by positivity) (by decide)) hC₁_pos))
  have hrad_lt4 : (radical P.index : ℝ) < (q₄ : ℝ) ^ 4 := by
    have h : radical P.index < q₄ ^ 4 := by
      rw [hrad.2.1]
      have h1 : q₁ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' (lt_trans h12 (lt_trans h23 h34)) (lt_trans h23 h34)
      have h2 : q₁ * q₂ * q₃ < q₄ * q₄ * q₄ := Nat.mul_lt_mul'' h1 h34
      calc q₁ * q₂ * q₃ * q₄ < (q₄ * q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h2 hq₄_p.pos
        _ = q₄ ^ 4 := by ring
    exact_mod_cast h
  have hrad_lt_R : (radical P.index : ℝ) < R_bd :=
    lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))
  exact hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_trans hrad_lt_R hR_nat)))

/-- Self-contained `g = 1` specialization (`r² ∣ h ⇒ r ≤ 31 ⇒ q₄ ≤ 993`, 100% pure `ℕ`):
for odd primes `r, q₄` and odd `b ≥ 1`, if `q₄ ∣ r ^ 2 + r + 1` and
`2 * b * r ^ 2 = q₄ ^ 2 + q₄ + 2`, then `r ≤ 31 ∧ q₄ ≤ 993`. -/
private theorem g1_recip_sq_dvd_bound_lc4f {r q₄ b : ℕ}
    (_hr_p : r.Prime) (_hq4_p : q₄.Prime) (hb_odd : Odd b)
    (hd4 : q₄ ∣ r ^ 2 + r + 1) (heq : 2 * b * r ^ 2 = q₄ ^ 2 + q₄ + 2) :
    r ≤ 31 ∧ q₄ ≤ 993 := by
  by_cases hr31 : r ≤ 31
  · refine ⟨hr31, ?_⟩
    have hle : q₄ ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by positivity) hd4
    have hsq : r ^ 2 ≤ 31 ^ 2 := Nat.pow_le_pow_left hr31 2
    omega
  · exfalso
    have hr32 : 32 ≤ r := by omega
    obtain ⟨a, ha_eq⟩ := hd4
    have haq : a * q₄ = r ^ 2 + r + 1 := by linarith
    have ha_pos : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · simp only [zero_mul] at haq; omega
      · exact hpos
    set M : ℕ := 2 * a ^ 2 + (r + 1) * a + 2 * r + 1
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hid : a ^ 2 * (q₄ ^ 2 + q₄ + 2) = r ^ 2 * (r ^ 2 + 2 * r + 3 + a) + M := by
      dsimp only [M]
      calc a ^ 2 * (q₄ ^ 2 + q₄ + 2) = (a * q₄) ^ 2 + a * (a * q₄) + 2 * a ^ 2 := by ring
        _ = (r ^ 2 + r + 1) ^ 2 + a * (r ^ 2 + r + 1) + 2 * a ^ 2 := by rw [haq]
        _ = r ^ 2 * (r ^ 2 + 2 * r + 3 + a) + (2 * a ^ 2 + (r + 1) * a + 2 * r + 1) := by ring
    have hr2_dvd_M : r ^ 2 ∣ M := by
      have hL : r ^ 2 ∣ a ^ 2 * (q₄ ^ 2 + q₄ + 2) := by
        rw [← heq]; exact ⟨a ^ 2 * (2 * b), by ring⟩
      rw [hid] at hL
      exact (Nat.dvd_add_right ⟨r ^ 2 + 2 * r + 3 + a, rfl⟩).mp hL
    have hb_ge1 : 1 ≤ b := by rcases hb_odd with ⟨k, rfl⟩; omega
    by_cases hb1 : b = 1
    · -- `(g = 1, b = 1)`: `r ^ 2 < M < 2 * r ^ 2`, contradicting `r ^ 2 ∣ M`.
      rw [hb1, mul_one] at heq
      have hM_gt : r ^ 2 < M := by
        have h1 : r ^ 2 * r ^ 2 < r ^ 2 * (2 * a ^ 2) := by
          have : r ^ 4 < (r ^ 2 + r + 1) ^ 2 + a * (r ^ 2 + r + 1) + 2 * a ^ 2 := by nlinarith
          have h2 : a ^ 2 * (2 * r ^ 2) = (r ^ 2 + r + 1) ^ 2 + a * (r ^ 2 + r + 1) + 2 * a ^ 2 := by
            rw [heq, hid]; dsimp only [M]; ring
          linarith
        have h2a : r ^ 2 < 2 * a ^ 2 := Nat.lt_of_mul_lt_mul_left h1
        dsimp only [M]; omega
      have hq4_lt2r : q₄ < 2 * r := by nlinarith
      have h4a_le : 4 * a ≤ 3 * r := by
        by_contra hgt
        have h1 : 3 * r * q₄ < 4 * (r ^ 2 + r + 1) := by
          have : (3 * r) * q₄ < (4 * a) * q₄ := Nat.mul_lt_mul_of_pos_right (by omega) _hq4_p.pos
          linarith
        have hsq := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
        have hq4_sq : 2 * r ^ 2 < q₄ ^ 2 + 2 * r + 2 := by omega
        obtain ⟨t, rfl⟩ : ∃ t, r = 32 + t := ⟨r - 32, by omega⟩
        nlinarith
      have hM_lt2 : M < 2 * r ^ 2 := by
        have h16 : 16 * M < 32 * r ^ 2 := by
          have hsqA : (4 * a) ^ 2 ≤ (3 * r) ^ 2 := Nat.pow_le_pow_left h4a_le 2
          have hlinA : 4 * (r + 1) * (4 * a) ≤ 4 * (r + 1) * (3 * r) := Nat.mul_le_mul_left _ h4a_le
          have hgap : 30 * r ^ 2 + 44 * r + 16 < 32 * r ^ 2 := by
            obtain ⟨t, rfl⟩ : ∃ t, r = 32 + t := ⟨r - 32, by omega⟩
            nlinarith
          calc 16 * M = 2 * (4 * a) ^ 2 + 4 * (r + 1) * (4 * a) + 16 * (2 * r + 1) := by dsimp only [M]; ring
            _ ≤ 2 * (3 * r) ^ 2 + 4 * (r + 1) * (3 * r) + 16 * (2 * r + 1) := by omega
            _ = 30 * r ^ 2 + 44 * r + 16 := by ring
            _ < 32 * r ^ 2 := hgap
        omega
      obtain ⟨k, hk⟩ := hr2_dvd_M
      have hk_gt1 : 1 < k := by
        by_contra hle1
        have : r ^ 2 * k ≤ r ^ 2 * 1 := Nat.mul_le_mul_left (r ^ 2) (by omega)
        omega
      have hk_ge2 : 2 * r ^ 2 ≤ r ^ 2 * k := by
        calc 2 * r ^ 2 = r ^ 2 * 2 := by ring
          _ ≤ r ^ 2 * k := Nat.mul_le_mul_left (r ^ 2) hk_gt1
      omega
    · -- `(g = 1, 3 ≤ b)`: `0 < M < r ^ 2`, contradicting `r ^ 2 ∣ M`.
      have hb_ge3 : 3 ≤ b := by rcases hb_odd with ⟨k, rfl⟩; omega
      have h6r2 : 6 * r ^ 2 ≤ q₄ ^ 2 + q₄ + 2 := by
        calc 6 * r ^ 2 = 2 * 3 * r ^ 2 := by ring
          _ ≤ 2 * b * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) (Nat.mul_le_mul_left 2 hb_ge3)
          _ = q₄ ^ 2 + q₄ + 2 := heq
      have h11a_le : 11 * a ≤ 5 * r := by
        by_contra hgt
        have h1 : 5 * r * q₄ < 11 * (r ^ 2 + r + 1) := by
          have : (5 * r) * q₄ < (11 * a) * q₄ := Nat.mul_lt_mul_of_pos_right (by omega) _hq4_p.pos
          linarith
        have h5q4 : 5 * q₄ ≤ 11 * r + 11 := by nlinarith
        have h25 : 25 * (q₄ ^ 2 + q₄ + 2) ≤ (11 * r + 11) ^ 2 + 5 * (11 * r + 11) + 50 := by
          have hsq5 := Nat.pow_le_pow_left h5q4 2
          calc 25 * (q₄ ^ 2 + q₄ + 2) = (5 * q₄) ^ 2 + 5 * (5 * q₄) + 50 := by ring
            _ ≤ (11 * r + 11) ^ 2 + 5 * (11 * r + 11) + 50 := by omega
        obtain ⟨t, rfl⟩ : ∃ t, r = 32 + t := ⟨r - 32, by omega⟩
        nlinarith
      have hM_lt : M < r ^ 2 := by
        have h121 : 121 * M < 121 * r ^ 2 := by
          have hsqA : (11 * a) ^ 2 ≤ (5 * r) ^ 2 := Nat.pow_le_pow_left h11a_le 2
          have hlinA : 11 * (r + 1) * (11 * a) ≤ 11 * (r + 1) * (5 * r) := Nat.mul_le_mul_left _ h11a_le
          have hgap : 105 * r ^ 2 + 297 * r + 121 < 121 * r ^ 2 := by
            obtain ⟨t, rfl⟩ : ∃ t, r = 32 + t := ⟨r - 32, by omega⟩
            nlinarith
          calc 121 * M = 2 * (11 * a) ^ 2 + 11 * (r + 1) * (11 * a) + 121 * (2 * r + 1) := by dsimp only [M]; ring
            _ ≤ 2 * (5 * r) ^ 2 + 11 * (r + 1) * (5 * r) + 121 * (2 * r + 1) := by omega
            _ = 105 * r ^ 2 + 297 * r + 121 := by ring
            _ < 121 * r ^ 2 := hgap
        omega
      exact absurd (Nat.le_of_dvd hM_pos hr2_dvd_M) (by omega)

/-- **Public Theorem 3 (Pocket (I) `q₀ = q₄, g = 1, e₄ = 1` Bounded-Triple Closure — `EffectiveABC` ALONE)**:
For EVERY `M₃ : ℕ`, closes `ω(d) = 4, q₀ = q₄, g = 1, e₄ = 1, q₁ * q₂ * q₃ ≤ M₃` via the
self-contained `g = 1` specialization (`r² ∣ h ⇒ r ≤ 31 ⇒ q₄ ≤ 993`) and `EffectiveABC(1/6)`
on `(2 * q₄ + 1) ^ 2 + 7 = 8 * P.s * P.v ^ 2` (splitting on `7 ∣ 2 * q₄ + 1`). -/
theorem lock_c_omega_four_pocket1_q4_g1_bounded_triple_closed_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₃ : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n)
      (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) →
      eulerGeneratorCofactor P q₄ = 1 → P.m.factorization q₄ = 1 →
      q₁ * q₂ * q₃ ≤ M₃ → n < B := by
  classical
  have hK6_p : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  let M : ℕ := max M₃ 1
  obtain ⟨R₀_raw, hR₀_raw⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (M : ℝ) ^ 7)
  let R₀ : ℕ := max R₀_raw 1
  let C_v : ℕ := M * R₀ ^ R₀
  let C_rad : ℝ := ((14 * M * C_v : ℕ) : ℝ) ^ 2 * 9
  let Q_rhs : ℝ := (7 : ℝ) ^ 12 * K (1 / 6) ^ 12 * C_rad ^ 7
  obtain ⟨Q_bd, hQ_bd⟩ := exists_nat_gt Q_rhs
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC (M * max 993 Q_bd)
  refine ⟨B_rad, fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₄_m hp_dvd hg1 he4_1 hM3 ↦ ?_⟩
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_m
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have h123_le_M : q₁ * q₂ * q₃ ≤ M := le_trans hM3 (le_max_left _ _)
  have h123_pos : 0 < q₁ * q₂ * q₃ :=
    Nat.mul_pos (Nat.mul_pos
      (Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, true_or])).pos
      (Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).pos)
      (Nat.prime_of_mem_primeFactors (by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])).pos
  by_cases hq4_le993 : q₄ ≤ 993
  · have hrad_le : radical P.index ≤ M * max 993 Q_bd := by
      rw [hrad.2.1]
      exact Nat.mul_le_mul h123_le_M (le_trans hq4_le993 (le_max_left _ _))
    exact hB_rad n hodd hperf P hrad_le
  have hq4_gt993 : 993 < q₄ := by omega
  obtain ⟨hnd_s, hnd_v, _, h2sv2, hsv2_lt⟩ :=
    alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₄_m hp_dvd he4_1
  rw [hg1, mul_one] at h2sv2
  rw [hg1, one_mul] at hsv2_lt
  -- Step 1: `P.s ∣ q₁ * q₂ * q₃ ≤ M` (squarefree divisor of `P.index` avoiding `q₄`).
  have hs_dvd_123 : P.s ∣ q₁ * q₂ * q₃ := by
    have hs_rad : P.s = radical P.s := by
      refine Nat.dvd_antisymm ?_ (by unfold radical; exact Nat.prod_primeFactors_dvd P.s)
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self P.hs_pos.ne']
      refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
      have hle : P.s.factorization r ≤ 1 := by
        by_contra h2
        exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (P.hs_squarefree r (by
          rw [← sq]
          exact (Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization P.hs_pos.ne' |>.mpr (by omega)))
      simpa only [pow_one] using pow_dvd_pow r hle
    rw [hs_rad]
    have hs_sub : P.s.primeFactors ⊆ (q₁ * q₂ * q₃).primeFactors := fun r hr ↦ by
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hrs : r ∣ P.s := Nat.dvd_of_mem_primeFactors hr
      have hrd : r ∈ P.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrs ⟨P.u ^ 2, rfl⟩, (index_pos_lc4f P).ne'⟩
      rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
      refine Nat.mem_primeFactors.mpr ⟨hrp, ?_, h123_pos.ne'⟩
      rcases hrd with rfl | rfl | rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
      · exact absurd hrs hnd_s
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs_sub) (Nat.prod_primeFactors_dvd _)
  -- Step 2: Partition `P.v.primeFactors` into `S₁, S₂, S₃` and bound `radical P.v ≤ C_v * P₃` with `P₃ ^ 2 < q₄`.
  let S₁ : Finset ℕ := P.v.primeFactors.filter (fun r ↦ r ∣ q₁ * q₂ * q₃)
  let S₂ : Finset ℕ := P.v.primeFactors.filter (fun r ↦ ¬ (r ∣ q₁ * q₂ * q₃) ∧ ¬ (q₄ ∣ σ 1 (r ^ (2 * P.m.factorization r))))
  let S₃ : Finset ℕ := P.v.primeFactors.filter (fun r ↦ ¬ (r ∣ q₁ * q₂ * q₃) ∧ q₄ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  have hpart : P.v.primeFactors = S₁ ∪ (S₂ ∪ S₃) := by
    ext r; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj1 : Disjoint S₁ (S₂ ∪ S₃) :=
    Finset.disjoint_left.mpr fun r h1 h23 ↦ by
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h1 h23; tauto
  have hdisj2 : Disjoint S₂ S₃ :=
    Finset.disjoint_left.mpr fun r h2 h3 ↦ by
      simp only [S₂, S₃, Finset.mem_filter] at h2 h3; tauto
  have hprod_S1 : (∏ r ∈ S₁, r) ≤ M := by
    have hsub : S₁ ⊆ (q₁ * q₂ * q₃).primeFactors := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrv, hrd⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hrv, hrd, h123_pos.ne'⟩
    exact le_trans (Nat.le_of_dvd h123_pos
      (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))) h123_le_M
  have hprod_S2 : (∏ r ∈ S₂, r) ≤ R₀ ^ R₀ := by
    have hS2_sub : S₂ ⊆ Finset.range R₀ := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrv, _, hnd4⟩
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrv
      have hrv_dvd : r ∣ P.v := Nat.dvd_of_mem_primeFactors hrv
      have hr_ne4 : r ≠ q₄ := fun h ↦ hnd_v (h ▸ hrv_dvd)
      have hrm : r ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, dvd_mul_of_dvd_right hrv_dvd _, (m_pos_lc4f P).ne'⟩
      have her_pos : 1 ≤ P.m.factorization r :=
        (hrp.dvd_iff_one_le_factorization (m_pos_lc4f P).ne').mp (Nat.dvd_of_mem_primeFactors hrm)
      have hσ_dvd := sigma_prime_pow_dvd_index_of_ne_lc4f hodd hperf P hα1 hq₄_m hp_dvd hrm hr_ne4
      have habc := abc_sigma_prime_pow_rad_lc4f K hABC 6 (by decide) r (P.m.factorization r)
        (q₁ * q₂ * q₃) hrp her_pos h123_pos fun p hp hpσ ↦ by
          have hpd : p ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpσ hσ_dvd, (index_pos_lc4f P).ne'⟩
          rw [hpf] at hpd; simp only [Finset.mem_insert, Finset.mem_singleton] at hpd
          rcases hpd with rfl | rfl | rfl | rfl
          · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          · exact dvd_mul_left _ _
          · exact absurd hpσ hnd4
      rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, show 6 + 1 = 7 by decide] at habc
      have hr_lt : (r : ℝ) < (R₀ : ℝ) :=
        calc (r : ℝ) ≤ (r : ℝ) ^ ((2 * P.m.factorization r - 1) * 6 - 2) :=
              real_le_pow_lc4f (Nat.one_le_cast.mpr hrp.one_le) (by clear * - her_pos; omega)
          _ < K (1 / 6) ^ 6 * ((q₁ * q₂ * q₃ : ℕ) : ℝ) ^ 7 := habc
          _ ≤ K (1 / 6) ^ 6 * (M : ℝ) ^ 7 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (Nat.cast_le.mpr h123_le_M) 7) (pow_nonneg hK6_p.le 6)
          _ < (R₀_raw : ℝ) := hR₀_raw
          _ ≤ (R₀ : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      exact Finset.mem_range.mpr (Nat.cast_lt.mp hr_lt)
    have hcard : S₂.card ≤ R₀ := by
      simpa only [Finset.card_range] using Finset.card_le_card hS2_sub
    calc ∏ r ∈ S₂, r ≤ ∏ _r ∈ S₂, R₀ := Finset.prod_le_prod fun r hr ↦ (Finset.mem_range.mp (hS2_sub hr)).le
      _ = R₀ ^ S₂.card := Finset.prod_const R₀
      _ ≤ R₀ ^ R₀ := Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_right _ _)) hcard
  set P₃ : ℕ := ∏ r ∈ S₃, r
  have hP3_pos : 0 < P₃ := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hP3_sq_lt : P₃ ^ 2 < q₄ := by
    have hge2 : ∀ r ∈ S₃, 2 ≤ P.v.factorization r := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrv, hnd123, hq4_r⟩
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrv
      have hrv_dvd : r ∣ P.v := Nat.dvd_of_mem_primeFactors hrv
      have hr_ne4 : r ≠ q₄ := fun h ↦ hnd_v (h ▸ hrv_dvd)
      have hr_notd : ¬ (r ∣ P.index) := fun hrd ↦ by
        have hmem : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrd, (index_pos_lc4f P).ne'⟩
        rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hnd123 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        · exact hnd123 (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        · exact hnd123 (dvd_mul_left _ _)
        · exact hr_ne4 rfl
      have hfs0 : P.s.factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦ hr_notd (dvd_trans h ⟨P.u ^ 2, rfl⟩)
      have hfu0 : P.u.factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦
          hr_notd (dvd_trans (dvd_pow h (by decide : 2 ≠ 0)) ⟨P.s, mul_comm _ _⟩)
      have hfm_eq : P.m.factorization r = P.v.factorization r := by
        dsimp only [OddPerfectParams.m]
        rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply, hfs0, hfu0]
        omega
      have hfv_ge1 : 1 ≤ P.v.factorization r := (hrp.dvd_iff_one_le_factorization P.hv_pos.ne').mp hrv_dvd
      by_contra hlt2
      have hfv1 : P.v.factorization r = 1 := by omega
      rw [hfm_eq, hfv1, mul_one, sigma_one_prime_sq_lc4f hrp] at hq4_r
      set w := P.v / r
      have hrw : r * w = P.v := Nat.mul_div_cancel' hrv_dvd
      have hodd_b : Odd (P.s * w ^ 2) := by
        have hvn : P.v ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v _) (by decide)) _
        have hsn : P.s ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right P.s _) _) (by decide)) _
        have hodd_s : Odd P.s := odd_of_dvd_odd_lc4f hodd hsn
        have hodd_w : Odd w := odd_of_dvd_odd_lc4f (odd_of_dvd_odd_lc4f hodd hvn) ⟨r, by rw [mul_comm]; exact hrw.symm⟩
        exact hodd_s.mul (hodd_w.pow)
      have heq_r : 2 * (P.s * w ^ 2) * r ^ 2 = q₄ ^ 2 + q₄ + 2 := by
        calc 2 * (P.s * w ^ 2) * r ^ 2 = 2 * P.s * (r * w) ^ 2 := by ring
          _ = 2 * P.s * P.v ^ 2 := by rw [hrw]
          _ = q₄ ^ 2 + q₄ + 2 := h2sv2
      have hbd := (g1_recip_sq_dvd_bound_lc4f hrp hq₄_p hodd_b hq4_r heq_r).2
      omega
    have hP3_sq_dvd : P₃ ^ 2 ∣ P.v := by
      dsimp only [P₃]
      rw [← Finset.prod_pow]
      have h1 : (∏ r ∈ S₃, r ^ 2) ∣ ∏ r ∈ S₃, r ^ P.v.factorization r :=
        Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ pow_dvd_pow r (hge2 r hr)
      have h2 : (∏ r ∈ S₃, r ^ P.v.factorization r) ∣ ∏ r ∈ P.v.primeFactors, r ^ P.v.factorization r :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have hself : ∏ r ∈ P.v.primeFactors, r ^ P.v.factorization r = P.v := by
        rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self P.hv_pos.ne'
      rw [hself] at h2
      exact dvd_trans h1 h2
    have hv_lt_q4 : P.v < q₄ := by
      have h1 : P.v ^ 2 < q₄ ^ 2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left (P.v ^ 2) P.hs_pos) hsv2_lt
      nlinarith
    exact lt_of_le_of_lt (Nat.le_of_dvd P.hv_pos hP3_sq_dvd) hv_lt_q4
  have hrad_v_le : radical P.v ≤ C_v * P₃ := by
    have heq_v : radical P.v = (∏ r ∈ S₁, r) * ((∏ r ∈ S₂, r) * P₃) := by
      unfold radical
      rw [hpart, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
    rw [heq_v, ← mul_assoc]
    exact Nat.mul_le_mul_right P₃ (Nat.mul_le_mul hprod_S1 hprod_S2)
  -- Step 3: `EffectiveABC(1/6)` on `(2 * q₄ + 1) ^ 2 + 7 = 8 * P.s * P.v ^ 2`, splitting on `7 ∣ 2 * q₄ + 1`.
  have heq8 : (2 * q₄ + 1) ^ 2 + 7 = 8 * P.s * P.v ^ 2 := by linarith [h2sv2]
  have hq4_3 : (q₄ : ℝ) ^ 3 < Q_rhs := by
    have h2q1_lt : 2 * q₄ + 1 < 3 * q₄ := by omega
    have hrad_sq : ((14 * M * C_v * (2 * q₄ + 1) * P₃ : ℕ) : ℝ) ^ 2 < C_rad * (q₄ : ℝ) ^ 3 := by
      have h1 : (2 * q₄ + 1) ^ 2 * P₃ ^ 2 < 9 * q₄ ^ 3 := by
        calc (2 * q₄ + 1) ^ 2 * P₃ ^ 2 < (3 * q₄) ^ 2 * q₄ :=
              Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h2q1_lt (by decide)) hP3_sq_lt
          _ = 9 * q₄ ^ 3 := by ring
      have h2 : (14 * M * C_v * (2 * q₄ + 1) * P₃) ^ 2 < (14 * M * C_v) ^ 2 * 9 * q₄ ^ 3 := by
        have hpos : 0 < (14 * M * C_v) ^ 2 := by
          dsimp only [C_v]; exact pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hM_pos)
            (Nat.mul_pos hM_pos (pow_pos (lt_of_lt_of_le Nat.one_pos (le_max_right _ _)) _))) 2
        calc (14 * M * C_v * (2 * q₄ + 1) * P₃) ^ 2
            = (14 * M * C_v) ^ 2 * ((2 * q₄ + 1) ^ 2 * P₃ ^ 2) := by ring
          _ < (14 * M * C_v) ^ 2 * (9 * q₄ ^ 3) := Nat.mul_lt_mul_of_pos_left h1 hpos
          _ = (14 * M * C_v) ^ 2 * 9 * q₄ ^ 3 := by ring
      have h2r : ((14 * M * C_v * (2 * q₄ + 1) * P₃ : ℕ) : ℝ) ^ 2 <
          (((14 * M * C_v) ^ 2 * 9 * q₄ ^ 3 : ℕ) : ℝ) := by exact_mod_cast h2
      simpa only [C_rad, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2r
    -- Clean direct radical bound: `radical(A*B*C) ≤ 14 * M * C_v * (2*q₄+1) * P₃`.
    have hrad_prod : ∀ A B C : ℕ, A * B * C ∣ (2 * q₄ + 1) ^ 2 * 7 * (8 * P.s * P.v ^ 2) →
        radical (A * B * C) ≤ 14 * M * C_v * (2 * q₄ + 1) * P₃ := fun A B C hdvd ↦ by
      have hstep : radical (A * B * C) ≤ 14 * P.s * (2 * q₄ + 1) * radical P.v := by
        refine radical_le_of_prime_dvd_lc4f
          (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (by omega)) (radical_pos_lc4f P.v))
          fun r hr hrABC ↦ ?_
        have hpd := dvd_trans hrABC hdvd
        rcases hr.dvd_mul.mp hpd with h1 | h8sv
        · rcases hr.dvd_mul.mp h1 with h2q | h7
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h2q) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans h7 (by decide : 7 ∣ 14)) _) _) _
        · rcases hr.dvd_mul.mp h8sv with h8s | hv2
          · rcases hr.dvd_mul.mp h8s with h8 | hs
            · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 3 from h8)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_trans hr2 (by decide : 2 ∣ 14)) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _) _
          · have hrv : r ∈ P.v.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hv2, P.hv_pos.ne'⟩
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x ↦ x) hrv) _
      have hs_le_M : P.s ≤ M := le_trans (Nat.le_of_dvd h123_pos hs_dvd_123) h123_le_M
      calc radical (A * B * C) ≤ 14 * P.s * (2 * q₄ + 1) * radical P.v := hstep
        _ ≤ 14 * M * (2 * q₄ + 1) * (C_v * P₃) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 14 hs_le_M)) hrad_v_le
        _ = 14 * M * C_v * (2 * q₄ + 1) * P₃ := by ring
    by_cases h7 : 7 ∣ 2 * q₄ + 1
    · obtain ⟨t, ht⟩ := h7
      have ht_pos : 0 < t := by omega
      have h7_dvd_rhs : 7 ∣ 8 * P.s * P.v ^ 2 := by
        rw [← heq8, ht]; exact ⟨7 * t ^ 2 + 1, by ring⟩
      set C' := 8 * P.s * P.v ^ 2 / 7
      have h7C' : 7 * C' = 8 * P.s * P.v ^ 2 := Nat.mul_div_cancel' h7_dvd_rhs
      have hsum' : 7 * t ^ 2 + 1 = C' := by
        have : 7 * (7 * t ^ 2 + 1) = 7 * C' := by rw [h7C', ← heq8, ht]; ring
        exact Nat.eq_of_mul_eq_mul_left (by decide) this
      have hdvd' : 7 * t ^ 2 * 1 * C' ∣ (2 * q₄ + 1) ^ 2 * 7 * (8 * P.s * P.v ^ 2) := by
        refine ⟨343, ?_⟩
        have h1 : (2 * q₄ + 1) ^ 2 = 49 * t ^ 2 := by rw [ht]; ring
        rw [h1, ← h7C']; ring
      have habc := abc_nat_pow_lc4f K hABC 6 (Nat.mul_pos (by decide) (pow_pos ht_pos 2)) Nat.one_pos
        hsum' (Nat.coprime_one_right _) (hrad_prod _ _ _ hdvd') (by decide)
      rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, show 6 + 1 = 7 by decide] at habc
      have h12 := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
      have hC'_lb : (q₄ : ℝ) ^ 2 < 7 * (C' : ℝ) := by
        have hq4_nat : q₄ ^ 2 < 7 * C' := by
          have hid : (2 * q₄ + 1) ^ 2 = 4 * q₄ ^ 2 + 4 * q₄ + 1 := by ring
          rw [h7C', ← heq8, hid]; omega
        exact_mod_cast hq4_nat
      set R_val : ℝ := ((14 * M * C_v * (2 * q₄ + 1) * P₃ : ℕ) : ℝ)
      have hrad_sq' : R_val ^ 2 < C_rad * (q₄ : ℝ) ^ 3 := hrad_sq
      have hcomb : (q₄ : ℝ) ^ 3 * (q₄ : ℝ) ^ 21 < Q_rhs * (q₄ : ℝ) ^ 21 := by
        calc (q₄ : ℝ) ^ 3 * (q₄ : ℝ) ^ 21 = ((q₄ : ℝ) ^ 2) ^ 12 := by ring
          _ < (7 * (C' : ℝ)) ^ 12 := pow_lt_pow_left₀ hC'_lb (by positivity) (by decide)
          _ = (7 : ℝ) ^ 12 * ((C' : ℝ) ^ 6) ^ 2 := by rw [mul_pow, ← pow_mul]
          _ < (7 : ℝ) ^ 12 * (K (1 / 6) ^ 6 * R_val ^ 7) ^ 2 :=
              mul_lt_mul_of_pos_left h12 (by positivity)
          _ = (7 : ℝ) ^ 12 * K (1 / 6) ^ 12 * (R_val ^ 2) ^ 7 := by ring
          _ < (7 : ℝ) ^ 12 * K (1 / 6) ^ 12 * (C_rad * (q₄ : ℝ) ^ 3) ^ 7 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_sq' (by positivity) (by decide)) (by positivity)
          _ = Q_rhs * (q₄ : ℝ) ^ 21 := by
              dsimp only [Q_rhs]; rw [mul_pow, ← pow_mul, show 3 * 7 = 21 by decide, ← mul_assoc]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    · have hcop7 : Nat.Coprime ((2 * q₄ + 1) ^ 2) 7 :=
        (((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm).pow_left 2
      have habc := abc_nat_pow_lc4f K hABC 6 (by positivity) (by decide) heq8 hcop7
        (hrad_prod _ _ _ dvd_rfl) (by decide)
      rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, show 6 + 1 = 7 by decide] at habc
      have h12 := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
      have hC_lb : (q₄ : ℝ) ^ 2 < ((8 * P.s * P.v ^ 2 : ℕ) : ℝ) := by
        have hq4_nat : q₄ ^ 2 < 8 * P.s * P.v ^ 2 := by
          have hid : (2 * q₄ + 1) ^ 2 = 4 * q₄ ^ 2 + 4 * q₄ + 1 := by ring
          rw [← heq8, hid]; omega
        exact_mod_cast hq4_nat
      set R_val : ℝ := ((14 * M * C_v * (2 * q₄ + 1) * P₃ : ℕ) : ℝ)
      have hrad_sq' : R_val ^ 2 < C_rad * (q₄ : ℝ) ^ 3 := hrad_sq
      have hcomb : (q₄ : ℝ) ^ 3 * (q₄ : ℝ) ^ 21 < Q_rhs * (q₄ : ℝ) ^ 21 := by
        have h1_le_7 : (1 : ℝ) ≤ (7 : ℝ) ^ 12 := one_le_pow₀ (by norm_num)
        calc (q₄ : ℝ) ^ 3 * (q₄ : ℝ) ^ 21 = ((q₄ : ℝ) ^ 2) ^ 12 := by ring
          _ < ((8 * P.s * P.v ^ 2 : ℕ) : ℝ) ^ 12 :=
              pow_lt_pow_left₀ hC_lb (by positivity) (by decide : 12 ≠ 0)
          _ = (((8 * P.s * P.v ^ 2 : ℕ) : ℝ) ^ 6) ^ 2 := by rw [← pow_mul]
          _ < (K (1 / 6) ^ 6 * R_val ^ 7) ^ 2 := h12
          _ = 1 * (K (1 / 6) ^ 12 * (R_val ^ 2) ^ 7) := by ring
          _ ≤ (7 : ℝ) ^ 12 * (K (1 / 6) ^ 12 * (R_val ^ 2) ^ 7) :=
              mul_le_mul_of_nonneg_right h1_le_7 (by positivity)
          _ = (7 : ℝ) ^ 12 * K (1 / 6) ^ 12 * (R_val ^ 2) ^ 7 := by ring
          _ < (7 : ℝ) ^ 12 * K (1 / 6) ^ 12 * (C_rad * (q₄ : ℝ) ^ 3) ^ 7 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad_sq' (by positivity) (by decide)) (by positivity)
          _ = Q_rhs * (q₄ : ℝ) ^ 21 := by
              dsimp only [Q_rhs]; rw [mul_pow, ← pow_mul, show 3 * 7 = 21 by decide, ← mul_assoc]
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hq4_lt_Q : q₄ < Q_bd :=
    Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt
      (real_le_pow_lc4f (k := 3) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide)) hq4_3) hQ_bd)
  have hrad_le : radical P.index ≤ M * max 993 Q_bd := by
    rw [hrad.2.1]
    exact Nat.mul_le_mul h123_le_M (le_trans hq4_lt_Q.le (le_max_right _ _))
  exact hB_rad n hodd hperf P hrad_le

/-! ### Block 4 — M6: Pocket (II-c) `q₀ = q₃, e₃ = e₄ = 1` (Public Theorem 4) -/

/-- Unconditional `g = 1` anatomy for Pocket (II-c) (`q₀ = q₃, g = 1, e₃ = e₄ = 1`):
proves `q₄ ∣ σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂))` using
`15 * (q₃ ^ 2 + q₃ + 2) < 16 * (q₃ + 1) ^ 2` and `3 * (q₃ ^ 2 + q₃ + 2) < 4 * (q₃ + 2) ^ 2`. -/
private theorem pocket2c_g1_q4_dvd_sigma_q1_q2_lc4f
    {n q₁ q₂ q₃ q₄ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : P.index.primeFactors = {q₁, q₂, q₃, q₄})
    (hq₃_m : q₃ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)))
    (hg1 : eulerGeneratorCofactor P q₃ = 1)
    (he3_1 : P.m.factorization q₃ = 1) (he4_1 : P.m.factorization q₄ = 1) :
    q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂)) := by
  classical
  have hq₃_p : q₃.Prime := Nat.prime_of_mem_primeFactors hq₃_m
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have hq3_ge3 : 3 ≤ q₃ := prime_ge3_of_mem_m_lc4f hodd P hq₃_m
  have hq4_ge_q3_2 : q₃ + 2 ≤ q₄ := by
    have ho3 := Nat.odd_iff.mp (hq₃_p.odd_of_ne_two (by omega))
    have ho4 := Nat.odd_iff.mp (hq₄_p.odd_of_ne_two (by omega))
    omega
  have hineq16 : 15 * (q₃ ^ 2 + q₃ + 2) < 16 * (q₃ + 1) ^ 2 := by nlinarith
  have hineq4 : 3 * (q₃ ^ 2 + q₃ + 2) < 4 * (q₃ + 2) ^ 2 := by nlinarith
  have hd_prod := index_eq_prod_sigma_of_g1_lc4f hodd hperf P hα1 hq₃_m hp_dvd hg1
  obtain ⟨_, _, _, h2sv2, _⟩ :=
    alpha_one_e0_one_v_index_eq_two hodd hperf P hα1 hq₃_m hp_dvd he3_1
  rw [hg1, mul_one] at h2sv2
  have hσ_ratio3 : ∀ r e : ℕ, r.Prime → 3 ≤ r → 2 * σ 1 (r ^ (2 * e)) < 3 * r ^ (2 * e) := fun r e hr hr3 ↦ by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hr (2 * e)
    have hmul : (r - 1) * (2 * σ 1 (r ^ (2 * e))) < (r - 1) * (3 * r ^ (2 * e)) := by
      have hL : (r - 1) * (2 * σ 1 (r ^ (2 * e))) = 2 * (r ^ (2 * e + 1) - 1) := by
        have : (r - 1) * σ 1 (r ^ (2 * e)) = r ^ (2 * e + 1) - 1 := by omega
        linarith
      rw [hL, pow_succ]
      have h23r : 2 * r ≤ 3 * (r - 1) := by omega
      have hpos : 1 ≤ r ^ (2 * e) * r := Nat.mul_pos (pow_pos hr.pos _) hr.pos
      calc 2 * (r ^ (2 * e) * r - 1) < 2 * (r ^ (2 * e) * r) := by omega
        _ = r ^ (2 * e) * (2 * r) := by ring
        _ ≤ r ^ (2 * e) * (3 * (r - 1)) := Nat.mul_le_mul_left _ h23r
        _ = (r - 1) * (3 * r ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hσ_ratio5 : ∀ r e : ℕ, r.Prime → 5 ≤ r → 4 * σ 1 (r ^ (2 * e)) < 5 * r ^ (2 * e) := fun r e hr hr5 ↦ by
    have h1 := one_add_pred_mul_sigma_one_prime_pow hr (2 * e)
    have hmul : (r - 1) * (4 * σ 1 (r ^ (2 * e))) < (r - 1) * (5 * r ^ (2 * e)) := by
      have hL : (r - 1) * (4 * σ 1 (r ^ (2 * e))) = 4 * (r ^ (2 * e + 1) - 1) := by
        have : (r - 1) * σ 1 (r ^ (2 * e)) = r ^ (2 * e + 1) - 1 := by omega
        linarith
      rw [hL, pow_succ]
      have h45r : 4 * r ≤ 5 * (r - 1) := by omega
      have hpos : 1 ≤ r ^ (2 * e) * r := Nat.mul_pos (pow_pos hr.pos _) hr.pos
      calc 4 * (r ^ (2 * e) * r - 1) < 4 * (r ^ (2 * e) * r) := by omega
        _ = r ^ (2 * e) * (4 * r) := by ring
        _ ≤ r ^ (2 * e) * (5 * (r - 1)) := Nat.mul_le_mul_left _ h45r
        _ = (r - 1) * (5 * r ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  by_contra hndvd
  let T : Finset ℕ := (P.m.primeFactors.erase q₃).filter (fun r ↦ q₄ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
  have hT_props : ∀ r ∈ T, r.Prime ∧ 3 ≤ r ∧ r ∣ P.v ∧ P.m.factorization r = P.v.factorization r ∧
      r ^ (2 * P.m.factorization r) ∣ P.v ^ 2 := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hr_er, hq4_r⟩
    have hr_ne3 : r ≠ q₃ := Finset.ne_of_mem_erase hr_er
    have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr_er
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_ge3 : 3 ≤ r := prime_ge3_of_mem_m_lc4f hodd P hr_m
    have hr_ne4 : r ≠ q₄ := fun h ↦ by
      subst r
      have hcop := coprime_prime_sigma_one_prime_pow hq₄_p (2 * P.m.factorization q₄)
      exact hq₄_p.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hq4_r)
    have hr_ne1 : r ≠ q₁ := fun h ↦ hndvd (dvd_mul_of_dvd_left (h ▸ hq4_r) _)
    have hr_ne2 : r ≠ q₂ := fun h ↦ hndvd (dvd_mul_of_dvd_right (h ▸ hq4_r) _)
    have hr_notd : ¬ (r ∣ P.index) := fun hrd ↦ by
      have hmem : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hrd, (index_pos_lc4f P).ne'⟩
      rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> tauto
    have hfs0 : P.s.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hr_notd (dvd_trans h ⟨P.u ^ 2, rfl⟩)
    have hfu0 : P.u.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hr_notd (dvd_trans (dvd_pow h (by decide : 2 ≠ 0)) ⟨P.s, mul_comm _ _⟩)
    have hfm_eq : P.m.factorization r = P.v.factorization r := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply, add_apply, hfs0, hfu0]
      omega
    have hr_v : r ∣ P.v := by
      have h1 : 1 ≤ P.m.factorization r :=
        (hr_p.dvd_iff_one_le_factorization (m_pos_lc4f P).ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      exact (hr_p.dvd_iff_one_le_factorization P.hv_pos.ne').mpr (by omega)
    have hpow_dvd : r ^ (2 * P.m.factorization r) ∣ P.v ^ 2 := by
      rw [hfm_eq, mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd ((hr_p.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr le_rfl) 2
    exact ⟨hr_p, hr_ge3, hr_v, hfm_eq, hpow_dvd⟩
  have hT_ne : T.Nonempty := by
    have hq4_dvd : q₄ ∣ ∏ w ∈ P.m.primeFactors.erase q₃, σ 1 (w ^ (2 * P.m.factorization w)) :=
      hd_prod ▸ Nat.dvd_of_mem_primeFactors hq₄_d
    have hdvd_prod : ∀ S : Finset ℕ, q₄ ∣ ∏ w ∈ S, σ 1 (w ^ (2 * P.m.factorization w)) →
        ∃ r ∈ S, q₄ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h1; rw [Finset.prod_empty] at h1; exact absurd h1 hq₄_p.not_dvd_one
      | insert a s ha ih =>
        intro hd
        rw [Finset.prod_insert ha] at hd
        rcases hq₄_p.dvd_mul.mp hd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨r, hr, hqr⟩ := ih h2
          exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩
    obtain ⟨r, hr_er, hr_q4⟩ := hdvd_prod _ hq4_dvd
    exact ⟨r, Finset.mem_filter.mpr ⟨hr_er, hr_q4⟩⟩
  by_cases hq4_s : q₄ ∣ P.s
  · -- Subcase 1: `q₄ ∣ P.s` ⇒ `4 * q₄ ^ 2 < 3 * (q₃ ^ 2 + q₃ + 2)`.
    obtain ⟨r, hrT⟩ := hT_ne
    obtain ⟨hr_p, hr_ge3, _, _, hpow_dvd⟩ := hT_props r hrT
    have hq4_r : q₄ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := (Finset.mem_filter.mp hrT).2
    have hσ_lt := hσ_ratio3 r (P.m.factorization r) hr_p hr_ge3
    have hq4_le_σ : q₄ ≤ σ 1 (r ^ (2 * P.m.factorization r)) :=
      Nat.le_of_dvd (sigma_prime_pow_pos_lc4f hr_p _) hq4_r
    have h2q4_le : 2 * q₄ * r ^ (2 * P.m.factorization r) ≤ q₃ ^ 2 + q₃ + 2 := by
      rw [← h2sv2]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_of_dvd P.hs_pos hq4_s))
        (Nat.le_of_dvd (pow_pos P.hv_pos 2) hpow_dvd)
    have h4q4_lt : 4 * q₄ ^ 2 < 3 * (q₃ ^ 2 + q₃ + 2) := by
      calc 4 * q₄ ^ 2 = (2 * q₄) * (2 * q₄) := by ring
        _ ≤ (2 * q₄) * (2 * σ 1 (r ^ (2 * P.m.factorization r))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hq4_le_σ)
        _ < (2 * q₄) * (3 * r ^ (2 * P.m.factorization r)) :=
            Nat.mul_lt_mul_of_pos_left hσ_lt (Nat.mul_pos (by decide) hq₄_p.pos)
        _ = 3 * (2 * q₄ * r ^ (2 * P.m.factorization r)) := by ring
        _ ≤ 3 * (q₃ ^ 2 + q₃ + 2) := Nat.mul_le_mul_left 3 h2q4_le
    have hq4_sq : (q₃ + 2) ^ 2 ≤ q₄ ^ 2 := Nat.pow_le_pow_left hq4_ge_q3_2 2
    omega
  · -- Subcase 2: `¬ (q₄ ∣ P.s)` ⇒ `q₄ ∣ P.u` ⇒ `2 ≤ v_{q₄}(P.index)`.
    have hq4_u : q₄ ∣ P.u := by
      have h1 : q₄ ∣ P.s * P.u ^ 2 := Nat.dvd_of_mem_primeFactors hq₄_d
      rcases hq₄_p.dvd_mul.mp h1 with hs | hu2
      · exact absurd hs hq4_s
      · exact hq₄_p.dvd_of_dvd_pow hu2
    have hv4_d : 2 ≤ P.index.factorization q₄ := by
      have hsq : q₄ ^ 2 ∣ P.index :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq4_u 2) P.s
      exact (hq₄_p.pow_dvd_iff_le_factorization (index_pos_lc4f P).ne').mp hsq
    have hfac_sum : P.index.factorization q₄ =
        ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₄ := by
      have hpos_all : ∀ w ∈ P.m.primeFactors.erase q₃, 0 < σ 1 (w ^ (2 * P.m.factorization w)) :=
        fun w hw ↦ sigma_prime_pow_pos_lc4f
          (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hw)) _
      have hprod_fac : ∀ S : Finset ℕ, (∀ w ∈ S, 0 < σ 1 (w ^ (2 * P.m.factorization w))) →
          (∏ w ∈ S, σ 1 (w ^ (2 * P.m.factorization w))).factorization q₄ =
            ∑ w ∈ S, (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₄ := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
            Finset.sum_empty]
        | insert a s ha ih =>
          intro hpos
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            Nat.factorization_mul (hpos a (Finset.mem_insert_self a s)).ne'
              (Finset.prod_pos fun w hw ↦ hpos w (Finset.mem_insert_of_mem hw)).ne',
            add_apply, ih fun w hw ↦ hpos w (Finset.mem_insert_of_mem hw)]
      rw [hd_prod, hprod_fac _ hpos_all]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnotT ↦ ?_
      have hnd : ¬ (q₄ ∣ σ 1 (w ^ (2 * P.m.factorization w))) := fun h ↦
        hnotT (Finset.mem_filter.mpr ⟨hw, h⟩)
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    by_cases hex2 : ∃ r ∈ T, 2 ≤ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₄
    · obtain ⟨r, hrT, hr2⟩ := hex2
      obtain ⟨hr_p, hr_ge3, _, _, hpow_dvd⟩ := hT_props r hrT
      have hq4_sq_dvd : q₄ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
        (hq₄_p.pow_dvd_iff_le_factorization (sigma_prime_pow_pos_lc4f hr_p _).ne').mpr hr2
      have hq4_sq_le : q₄ ^ 2 ≤ σ 1 (r ^ (2 * P.m.factorization r)) :=
        Nat.le_of_dvd (sigma_prime_pow_pos_lc4f hr_p _) hq4_sq_dvd
      have hσ_lt := hσ_ratio3 r (P.m.factorization r) hr_p hr_ge3
      have h2r_le : 2 * r ^ (2 * P.m.factorization r) ≤ q₃ ^ 2 + q₃ + 2 := by
        rw [← h2sv2]
        calc 2 * r ^ (2 * P.m.factorization r) ≤ 2 * P.v ^ 2 :=
              Nat.mul_le_mul_left 2 (Nat.le_of_dvd (pow_pos P.hv_pos 2) hpow_dvd)
          _ ≤ 2 * P.s * P.v ^ 2 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ P.hs_pos)
      have h4q4_lt : 4 * q₄ ^ 2 < 3 * (q₃ ^ 2 + q₃ + 2) := by
        calc 4 * q₄ ^ 2 = 2 * (2 * q₄ ^ 2) := by ring
          _ ≤ 2 * (2 * σ 1 (r ^ (2 * P.m.factorization r))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hq4_sq_le)
          _ < 2 * (3 * r ^ (2 * P.m.factorization r)) := Nat.mul_lt_mul_of_pos_left hσ_lt (by decide)
          _ = 3 * (2 * r ^ (2 * P.m.factorization r)) := by ring
          _ ≤ 3 * (q₃ ^ 2 + q₃ + 2) := Nat.mul_le_mul_left 3 h2r_le
      have hq4_sq : (q₃ + 2) ^ 2 ≤ q₄ ^ 2 := Nat.pow_le_pow_left hq4_ge_q3_2 2
      omega
    · push Not at hex2
      have hT_card : 1 < T.card := by
        have hle : ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₄ ≤ T.card := by
          calc ∑ r ∈ T, (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₄
              ≤ ∑ _r ∈ T, 1 := Finset.sum_le_sum fun r hr ↦ by have := hex2 r hr; omega
            _ = T.card := (Finset.card_eq_sum_ones T).symm
        omega
      obtain ⟨r₁, hr1, r₂, hr2, hr12⟩ := Finset.one_lt_card.mp hT_card
      obtain ⟨hr1_p, hr1_ge3, _, _, hpow1_dvd⟩ := hT_props r₁ hr1
      obtain ⟨hr2_p, hr2_ge3, _, _, hpow2_dvd⟩ := hT_props r₂ hr2
      have hq4_1 : q₄ ≤ σ 1 (r₁ ^ (2 * P.m.factorization r₁)) :=
        Nat.le_of_dvd (sigma_prime_pow_pos_lc4f hr1_p _) (Finset.mem_filter.mp hr1).2
      have hq4_2 : q₄ ≤ σ 1 (r₂ ^ (2 * P.m.factorization r₂)) :=
        Nat.le_of_dvd (sigma_prime_pow_pos_lc4f hr2_p _) (Finset.mem_filter.mp hr2).2
      have hcop12 : Nat.Coprime (r₁ ^ (2 * P.m.factorization r₁)) (r₂ ^ (2 * P.m.factorization r₂)) :=
        ((Nat.coprime_primes hr1_p hr2_p).mpr hr12).pow _ _
      have hprod_dvd_v2 : r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂) ∣ P.v ^ 2 :=
        hcop12.mul_dvd_of_dvd_of_dvd hpow1_dvd hpow2_dvd
      have h2prod_le : 2 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) ≤
          q₃ ^ 2 + q₃ + 2 := by
        rw [← h2sv2]
        calc 2 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))
            ≤ 2 * P.v ^ 2 := Nat.mul_le_mul_left 2 (Nat.le_of_dvd (pow_pos P.hv_pos 2) hprod_dvd_v2)
          _ ≤ 2 * P.s * P.v ^ 2 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ P.hs_pos)
      have h8_lt : 8 * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) <
          15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by
        have hge5 : 5 ≤ r₁ ∨ 5 ≤ r₂ := by
          have ho1 := Nat.odd_iff.mp (hr1_p.odd_of_ne_two (by omega))
          have ho2 := Nat.odd_iff.mp (hr2_p.odd_of_ne_two (by omega))
          omega
        rcases hge5 with h1_5 | h2_5
        · have ha := hσ_ratio5 r₁ (P.m.factorization r₁) hr1_p h1_5
          have hb := hσ_ratio3 r₂ (P.m.factorization r₂) hr2_p hr2_ge3
          calc 8 * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)))
              = (4 * σ 1 (r₁ ^ (2 * P.m.factorization r₁))) * (2 * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) := by ring
            _ < (5 * r₁ ^ (2 * P.m.factorization r₁)) * (3 * r₂ ^ (2 * P.m.factorization r₂)) :=
                Nat.mul_lt_mul'' ha hb
            _ = 15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by ring
        · have ha := hσ_ratio3 r₁ (P.m.factorization r₁) hr1_p hr1_ge3
          have hb := hσ_ratio5 r₂ (P.m.factorization r₂) hr2_p h2_5
          calc 8 * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)))
              = (2 * σ 1 (r₁ ^ (2 * P.m.factorization r₁))) * (4 * σ 1 (r₂ ^ (2 * P.m.factorization r₂))) := by ring
            _ < (3 * r₁ ^ (2 * P.m.factorization r₁)) * (5 * r₂ ^ (2 * P.m.factorization r₂)) :=
                Nat.mul_lt_mul'' ha hb
            _ = 15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂)) := by ring
      have h16_lt : 16 * q₄ ^ 2 < 15 * (q₃ ^ 2 + q₃ + 2) := by
        calc 16 * q₄ ^ 2 = 2 * (8 * (q₄ * q₄)) := by ring
          _ ≤ 2 * (8 * (σ 1 (r₁ ^ (2 * P.m.factorization r₁)) * σ 1 (r₂ ^ (2 * P.m.factorization r₂)))) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 8 (Nat.mul_le_mul hq4_1 hq4_2))
          _ < 2 * (15 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))) :=
              Nat.mul_lt_mul_of_pos_left h8_lt (by decide)
          _ = 15 * (2 * (r₁ ^ (2 * P.m.factorization r₁) * r₂ ^ (2 * P.m.factorization r₂))) := by ring
          _ ≤ 15 * (q₃ ^ 2 + q₃ + 2) := Nat.mul_le_mul_left 15 h2prod_le
      have hq4_sq : (q₃ + 1) ^ 2 ≤ q₄ ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega

/-- **Public Theorem 4 (Pocket (II-c) `q₀ = q₃, e₃ = e₄ = 1` Anatomy & Two-Hit Closure)**:
1. (**100% Unconditional**, `g = 1`): forces `q₄ ∣ σ(q₁^(2e₁)) * σ(q₂^(2e₂))`.
2. (**`EffectiveABC + FourTermABC`, ALL `g ≥ 1`, Zero `Poly`, Zero `JRB`, Zero `hTV`**): closes
   `¬ (q₃ ∣ σ(q₄²))` (`52082 > 0`) and `q₄ ∣ σ(q₁^(2e₁)) ∧ q₄ ∣ σ(q₂^(2e₂)) ∧ ¬(q₃ ∣ σ(q₁^(2e₁)) * σ(q₂^(2e₂)))`
   (`c = 1`, margin `2 * 1341 - 14 * 98 = 1310 > 0`). -/
theorem lock_c_omega_four_pocket2c_q3_anatomy_and_two_hit_closed
    (K K4 : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (h4ABC : FourTermABCConjectureStmt K4) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      eulerGeneratorCofactor P q₃ = 1 →
      P.m.factorization q₃ = 1 → P.m.factorization q₄ = 1 →
      q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ∧
    (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ q₄ : ℕ),
      P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ →
      P.index.primeFactors = {q₁, q₂, q₃, q₄} →
      q₃ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₃ ^ (2 * P.m.factorization q₃)) →
      P.m.factorization q₃ = 1 → P.m.factorization q₄ = 1 →
      (¬ (q₃ ∣ σ 1 (q₄ ^ 2)) ∨
       (q₄ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) ∧
        q₄ ∣ σ 1 (q₂ ^ (2 * P.m.factorization q₂)) ∧
        ¬ (q₃ ∣ σ 1 (q₁ ^ (2 * P.m.factorization q₁)) * σ 1 (q₂ ^ (2 * P.m.factorization q₂))))) →
      n < B) := by
  refine ⟨fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 he3_1 he4_1 ↦
    pocket2c_g1_q4_dvd_sigma_q1_q2_lc4f hodd hperf P hα1 h12 h23 h34 hpf hq₃_m hp_dvd hg1 he3_1 he4_1, ?_⟩
  have hK48_p : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK4_p : 0 < K4 (1 / 2) := (h4ABC (1 / 2) (by norm_num)).1
  obtain ⟨B_nuc, hB_nuc⟩ := lock_c_general_k_two_unbounded_exps_forced_of_abc K hABC 4 14 (by decide)
  let K48 : ℝ := K (1 / 48) ^ 48
  let M_nr : ℝ := (K48 ^ 2) ^ 46 * K48 ^ 196
  let R_nr : ℝ := (K48 * M_nr ^ 49) ^ 4
  let M_2h : ℝ := (K48 ^ 2) ^ 2 * (K4 (1 / 2) ^ 2) ^ 98
  let R_2h : ℝ := (K4 (1 / 2) ^ 2 * M_2h ^ 14) ^ 4
  obtain ⟨R_nat, hR_nat⟩ := exists_nat_gt (max R_nr R_2h)
  obtain ⟨B_rad, hB_rad⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R_nat
  refine ⟨max B_nuc B_rad,
    fun n hodd hperf P q₁ q₂ q₃ q₄ hα1 h12 h23 h34 hpf hq₃_m hp_dvd he3_1 he4_1 hcase ↦ ?_⟩
  by_cases hlt_nuc : n < B_nuc
  · exact lt_of_lt_of_le hlt_nuc (le_max_left _ _)
  have hBn : B_nuc ≤ n := by omega
  have hK48_pos : 0 < K48 := pow_pos hK48_p 48
  have hrad := rad_div_pf4_all_lc4f P h12 h23 h34 hpf
  have h2u := hB_nuc n hodd hperf P hα1 hrad.1 hBn
  rw [hpf] at h2u
  obtain ⟨he1_gt, he2_gt⟩ := two_unb_q1_q2_of_e3_e4_one_lc4f h12 h23 h34 (by decide) he3_1 he4_1 h2u
  have he1_15 : 15 ≤ P.m.factorization q₁ := by omega
  have he2_15 : 15 ≤ P.m.factorization q₂ := by omega
  have hq₁_d : q₁ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, true_or]
  have hq₂_d : q₂ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hq₄_d : q₄ ∈ P.index.primeFactors := by rw [hpf]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
  have hq₁_p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁_d
  have hq₂_p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂_d
  have hq₄_p : q₄.Prime := Nat.prime_of_mem_primeFactors hq₄_d
  have h12_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
    have : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁_p.pos hq₂_p.pos; exact_mod_cast this
  have hrad_lt4 : (radical P.index : ℝ) < (q₄ : ℝ) ^ 4 := by
    have h : radical P.index < q₄ ^ 4 := by
      rw [hrad.2.1]
      have h1 : q₁ * q₂ < q₄ * q₄ := Nat.mul_lt_mul'' (lt_trans h12 (lt_trans h23 h34)) (lt_trans h23 h34)
      have h2 : q₁ * q₂ * q₃ < q₄ * q₄ * q₄ := Nat.mul_lt_mul'' h1 h34
      calc q₁ * q₂ * q₃ * q₄ < (q₄ * q₄ * q₄) * q₄ := Nat.mul_lt_mul_of_pos_right h2 hq₄_p.pos
        _ = q₄ ^ 4 := by ring
    exact_mod_cast h
  have hclose_rad : (radical P.index : ℝ) < max R_nr R_2h → n < max B_nuc B_rad := fun hlt ↦
    lt_of_lt_of_le (hB_rad n hodd hperf P (Nat.cast_le.mp (le_of_lt (lt_trans hlt hR_nat))))
      (le_max_right _ _)
  rcases hcase with hnd3_4 | ⟨hq4_1, hq4_2, hnd3_12⟩
  · -- Branch 1: `¬ (q₃ ∣ σ(q₄²))` (`52082 + 49 * 196 = 46 * 1341`).
    have hσ4_dvd : σ 1 (q₄ ^ 2) ∣ P.index := by
      have h := sigma_prime_pow_dvd_index_of_ne_lc4f hodd hperf P hα1 hq₃_m hp_dvd
        (prime_mem_m_of_mem_index_lc4f P hq₄_d).1 h34.ne'
      rwa [he4_1, mul_one] at h
    have hq4_46 : (q₄ : ℝ) ^ 46 < K48 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 := by
      have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₄ 1 (q₁ * q₂) hq₄_p
        (by decide) (Nat.mul_pos hq₁_p.pos hq₂_p.pos) fun r hr hrσ ↦ by
          rw [mul_one] at hrσ
          have hcop := coprime_prime_sigma_one_prime_pow hq₄_p 2
          have hr_ne4 : r ≠ q₄ := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hr_ne3 : r ≠ q₃ := fun h ↦ hnd3_4 (h ▸ hrσ)
          have hrd : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrσ hσ4_dvd, (index_pos_lc4f P).ne'⟩
          rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
          rcases hrd with rfl | rfl | rfl | rfl
          · exact dvd_mul_right _ _
          · exact dvd_mul_left _ _
          · exact absurd rfl hr_ne3
          · exact absurd rfl hr_ne4
      rw [show (2 * 1 - 1) * 48 - 2 = 46 by decide, show ((48 : ℕ) : ℝ) = 48 by norm_num,
        show 48 + 1 = 49 by decide] at hraw
      simpa only [K48, Nat.cast_mul] using hraw
    have hq1_1390 : (q₁ : ℝ) ^ 1390 < K48 * ((q₂ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49 := by
      have hraw := abc_nongen_erase_rad_lc4f K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd
        hq₁_d (lt_trans h12 h23).ne
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide, hrad.2.2.1] at hraw
      have h234 : ((q₂ * q₃ * q₄ : ℕ) : ℝ) < (q₂ : ℝ) * (q₄ : ℝ) ^ 2 := by
        have : q₂ * q₃ * q₄ < q₂ * q₄ ^ 2 := by
          rw [sq, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h34 hq₂_p.pos) hq₄_p.pos
        exact_mod_cast this
      calc (q₁ : ℝ) ^ 1390 ≤ (q₁ : ℝ) ^ ((2 * P.m.factorization q₁ - 1) * 48 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le) (by clear * - he1_15; omega)
        _ < K48 * ((q₂ * q₃ * q₄ : ℕ) : ℝ) ^ 49 := hraw
        _ < K48 * ((q₂ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h234 (Nat.cast_nonneg _) (by decide)) hK48_pos
    have hq2_1390 : (q₂ : ℝ) ^ 1390 < K48 * ((q₁ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49 := by
      have hraw := abc_nongen_erase_rad_lc4f K hABC 48 (by decide) hodd hperf P hα1 hq₃_m hp_dvd
        hq₂_d h23.ne
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide, hrad.2.2.2.1] at hraw
      have h134 : ((q₁ * q₃ * q₄ : ℕ) : ℝ) < (q₁ : ℝ) * (q₄ : ℝ) ^ 2 := by
        have : q₁ * q₃ * q₄ < q₁ * q₄ ^ 2 := by
          rw [sq, ← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h34 hq₁_p.pos) hq₄_p.pos
        exact_mod_cast this
      calc (q₂ : ℝ) ^ 1390 ≤ (q₂ : ℝ) ^ ((2 * P.m.factorization q₂ - 1) * 48 - 2) :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le) (by clear * - he2_15; omega)
        _ < K48 * ((q₁ * q₃ * q₄ : ℕ) : ℝ) ^ 49 := hraw
        _ < K48 * ((q₁ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h134 (Nat.cast_nonneg _) (by decide)) hK48_pos
    have hq12_1341 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 < K48 ^ 2 * (q₄ : ℝ) ^ 196 := by
      have hcomb : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 <
          (K48 ^ 2 * (q₄ : ℝ) ^ 196) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 := by
        have hL : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 =
            (q₁ : ℝ) ^ 1390 * (q₂ : ℝ) ^ 1390 := by
          rw [pow_mul_pow_eq_lc4f (by norm_num : 1341 + 49 = 1390), mul_pow]
        have hR : (K48 * ((q₂ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49) * (K48 * ((q₁ : ℝ) * (q₄ : ℝ) ^ 2) ^ 49) =
            (K48 ^ 2 * (q₄ : ℝ) ^ 196) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 := by
          simp only [mul_pow, pow_pow_eq_lc4f (by decide : 2 * 49 = 98)]
          have hre : ∀ k x y w : ℝ, (k * (y * w)) * (k * (x * w)) = (k ^ 2 * (w * w)) * (x * y) :=
            fun _ _ _ _ ↦ by ring
          rw [hre, pow_mul_pow_eq_lc4f (by norm_num : 98 + 98 = 196)]
        rw [hL, ← hR]
        exact mul_lt_mul'' hq1_1390 hq2_1390 (by positivity) (by positivity)
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hq12_lt : (q₁ : ℝ) * (q₂ : ℝ) < M_nr := elim_two_pow_lc4f h12_ge1
      (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK48_pos 2) hK48_pos (by omega) (by decide) (by omega)
      (by norm_num : 52082 + 196 * 49 = 1341 * 46) hq12_1341 hq4_46
    have hq4_lt : (q₄ : ℝ) < K48 * M_nr ^ 49 :=
      lt_of_le_of_lt (real_le_pow_lc4f (k := 46) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
        (lt_trans hq4_46 (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq12_lt (by positivity) (by decide)) hK48_pos))
    exact hclose_rad (lt_of_lt_of_le
      (lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))) (le_max_left _ _))
  · -- Branch 2: `q₄ ∣ σ(q₁^(2e₁)) ∧ q₄ ∣ σ(q₂^(2e₂)) ∧ ¬(q₃ ∣ σ(q₁^(2e₁)) * σ(q₂^(2e₂)))` (`1310 > 0`).
    set e₁ := P.m.factorization q₁
    set e₂ := P.m.factorization q₂
    have hnd3_1 : ¬ (q₃ ∣ σ 1 (q₁ ^ (2 * e₁))) := fun h ↦ hnd3_12 (dvd_mul_of_dvd_left h _)
    have hnd3_2 : ¬ (q₃ ∣ σ 1 (q₂ ^ (2 * e₂))) := fun h ↦ hnd3_12 (dvd_mul_of_dvd_right h _)
    have hσ1_pos : 0 < σ 1 (q₁ ^ (2 * e₁)) := sigma_prime_pow_pos_lc4f hq₁_p (2 * e₁)
    have hσ2_pos : 0 < σ 1 (q₂ ^ (2 * e₂)) := sigma_prime_pow_pos_lc4f hq₂_p (2 * e₂)
    have hS_sub : ({q₁, q₂} : Finset ℕ) ⊆ P.m.primeFactors.erase q₃ := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      refine Finset.mem_erase.mpr ⟨by rcases hr with rfl | rfl <;> omega, ?_⟩
      rcases hr with rfl | rfl
      · exact (prime_mem_m_of_mem_index_lc4f P hq₁_d).1
      · exact (prime_mem_m_of_mem_index_lc4f P hq₂_d).1
    have hprod_dvd : σ 1 (q₁ ^ (2 * e₁)) * σ 1 (q₂ ^ (2 * e₂)) ∣ P.index := by
      have h := sigma_prod_dvd_index_lc4f hodd hperf P hα1 hq₃_m hp_dvd {q₁, q₂} hS_sub
      rwa [Finset.prod_insert (by simp only [Finset.mem_singleton]; exact h12.ne),
        Finset.prod_singleton] at h
    have hd_m2 : P.index ∣ P.m ^ 2 :=
      ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
    have hfac_q4 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₄ + (σ 1 (q₂ ^ (2 * e₂))).factorization q₄ ≤ 2 := by
      have h1 := (Nat.factorization_le_iff_dvd (Nat.mul_pos hσ1_pos hσ2_pos).ne'
        (index_pos_lc4f P).ne').mpr hprod_dvd q₄
      have h2 := (Nat.factorization_le_iff_dvd (index_pos_lc4f P).ne'
        (pow_ne_zero 2 (m_pos_lc4f P).ne')).mpr hd_m2 q₄
      rw [Nat.factorization_mul hσ1_pos.ne' hσ2_pos.ne', add_apply] at h1
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul, he4_1, mul_one] at h2
      exact le_trans h1 h2
    have hv4_1 : (σ 1 (q₁ ^ (2 * e₁))).factorization q₄ = 1 := by
      have h1 := (hq₄_p.dvd_iff_one_le_factorization hσ1_pos.ne').mp hq4_1
      have h2 := (hq₄_p.dvd_iff_one_le_factorization hσ2_pos.ne').mp hq4_2; omega
    have hv4_2 : (σ 1 (q₂ ^ (2 * e₂))).factorization q₄ = 1 := by
      have h1 := (hq₄_p.dvd_iff_one_le_factorization hσ1_pos.ne').mp hq4_1
      have h2 := (hq₄_p.dvd_iff_one_le_factorization hσ2_pos.ne').mp hq4_2; omega
    have hdiv_u1 : ∀ r, r.Prime → r ∣ σ 1 (q₁ ^ (2 * e₁)) / q₄ → r ∣ q₁ * q₂ * 1 := fun r hr hru ↦ by
      have hrσ : r ∣ σ 1 (q₁ ^ (2 * e₁)) :=
        dvd_trans hru ⟨q₄, by rw [mul_comm _ q₄]; exact (Nat.mul_div_cancel' hq4_1).symm⟩
      have hr_ne4 : r ≠ q₄ := fun h ↦ by
        subst r
        have hsq : q₄ ^ 2 ∣ σ 1 (q₁ ^ (2 * e₁)) := by
          rw [sq, ← Nat.mul_div_cancel' hq4_1]; exact Nat.mul_dvd_mul_left q₄ hru
        have := (hq₄_p.pow_dvd_iff_le_factorization hσ1_pos.ne').mp hsq; omega
      have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_right _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
      rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
      rcases hrd with rfl | rfl | rfl | rfl
      · rw [mul_one]; exact dvd_mul_right _ _
      · rw [mul_one]; exact dvd_mul_left _ _
      · exact absurd hrσ hnd3_1
      · exact absurd rfl hr_ne4
    have hdiv_u2 : ∀ r, r.Prime → r ∣ σ 1 (q₂ ^ (2 * e₂)) / q₄ → r ∣ q₁ * q₂ * 1 := fun r hr hru ↦ by
      have hrσ : r ∣ σ 1 (q₂ ^ (2 * e₂)) :=
        dvd_trans hru ⟨q₄, by rw [mul_comm _ q₄]; exact (Nat.mul_div_cancel' hq4_2).symm⟩
      have hr_ne4 : r ≠ q₄ := fun h ↦ by
        subst r
        have hsq : q₄ ^ 2 ∣ σ 1 (q₂ ^ (2 * e₂)) := by
          rw [sq, ← Nat.mul_div_cancel' hq4_2]; exact Nat.mul_dvd_mul_left q₄ hru
        have := (hq₄_p.pow_dvd_iff_le_factorization hσ2_pos.ne').mp hsq; omega
      have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
      rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
      rcases hrd with rfl | rfl | rfl | rfl
      · rw [mul_one]; exact dvd_mul_right _ _
      · rw [mul_one]; exact dvd_mul_left _ _
      · exact absurd hrσ hnd3_2
      · exact absurd rfl hr_ne4
    -- M4 with `c = 1` ⇒ `q₄ ^ 2 < K4(1/2)^2 * (q₁ * q₂)^14`.
    have hq4_sq : (q₄ : ℝ) ^ 2 < K4 (1 / 2) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 14 := by
      have h := four_term_eliminate_shared_prime_lc4f K4 h4ABC hq₁_p hq₂_p hq₄_p h12.ne
        Nat.one_pos (by omega) (by omega) hq4_1 hq4_2 hdiv_u1 hdiv_u2
      simpa only [Nat.cast_one, one_pow, mul_one] using h
    -- `abc(1/48)` on `q₁, q₂` avoiding `q₃` ⇒ `(q₁ * q₂) ^ 1341 < K48 ^ 2 * q₄ ^ 98`.
    have hq1_1390 : (q₁ : ℝ) ^ 1390 < K48 * ((q₂ : ℝ) * (q₄ : ℝ)) ^ 49 := by
      have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₁ e₁ (q₂ * q₄) hq₁_p
        (by omega) (Nat.mul_pos hq₂_p.pos hq₄_p.pos) fun r hr hrσ ↦ by
          have hcop := coprime_prime_sigma_one_prime_pow hq₁_p (2 * e₁)
          have hr_ne1 : r ≠ q₁ := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_right _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
          rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
          rcases hrd with rfl | rfl | rfl | rfl
          · exact absurd rfl hr_ne1
          · exact dvd_mul_right _ _
          · exact absurd hrσ hnd3_1
          · exact dvd_mul_left _ _
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₁_p.one_le)
        (by clear * - he1_15; omega : 1390 ≤ (2 * e₁ - 1) * 48 - 2)) hraw
      simpa only [K48, Nat.cast_mul] using h1
    have hq2_1390 : (q₂ : ℝ) ^ 1390 < K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49 := by
      have hraw := abc_sigma_prime_pow_rad_lc4f K hABC 48 (by decide) q₂ e₂ (q₁ * q₄) hq₂_p
        (by omega) (Nat.mul_pos hq₁_p.pos hq₄_p.pos) fun r hr hrσ ↦ by
          have hcop := coprime_prime_sigma_one_prime_pow hq₂_p (2 * e₂)
          have hr_ne2 : r ≠ q₂ := fun h ↦ by
            subst h; exact hr.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hrσ)
          have hrd : r ∈ P.index.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hr, dvd_trans hrσ (dvd_trans (dvd_mul_left _ _) hprod_dvd), (index_pos_lc4f P).ne'⟩
          rw [hpf] at hrd; simp only [Finset.mem_insert, Finset.mem_singleton] at hrd
          rcases hrd with rfl | rfl | rfl | rfl
          · exact dvd_mul_right _ _
          · exact absurd rfl hr_ne2
          · exact absurd hrσ hnd3_2
          · exact dvd_mul_left _ _
      rw [show ((48 : ℕ) : ℝ) = 48 by norm_num, show 48 + 1 = 49 by decide] at hraw
      have h1 := lt_of_le_of_lt (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq₂_p.one_le)
        (by clear * - he2_15; omega : 1390 ≤ (2 * e₂ - 1) * 48 - 2)) hraw
      simpa only [K48, Nat.cast_mul] using h1
    have hq12_1341 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 < K48 ^ 2 * (q₄ : ℝ) ^ 98 := by
      have hcomb : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 <
          (K48 ^ 2 * (q₄ : ℝ) ^ 98) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 := by
        have hL : ((q₁ : ℝ) * (q₂ : ℝ)) ^ 1341 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 =
            (q₁ : ℝ) ^ 1390 * (q₂ : ℝ) ^ 1390 := by
          rw [pow_mul_pow_eq_lc4f (by norm_num : 1341 + 49 = 1390), mul_pow]
        have hR : (K48 * ((q₂ : ℝ) * (q₄ : ℝ)) ^ 49) * (K48 * ((q₁ : ℝ) * (q₄ : ℝ)) ^ 49) =
            (K48 ^ 2 * (q₄ : ℝ) ^ 98) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ 49 := by
          simp only [mul_pow]
          have hre : ∀ k x y w : ℝ, (k * (y * w)) * (k * (x * w)) = (k ^ 2 * (w * w)) * (x * y) :=
            fun _ _ _ _ ↦ by ring
          rw [hre, pow_mul_pow_eq_lc4f (by decide : 49 + 49 = 98)]
        rw [hL, ← hR]
        exact mul_lt_mul'' hq1_1390 hq2_1390 (by positivity) (by positivity)
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    -- Eliminate `q₄` (`2 * 1341 - 14 * 98 = 1310 > 0`).
    have hq12_lt : (q₁ : ℝ) * (q₂ : ℝ) < M_2h := elim_two_pow_lc4f h12_ge1
      (Nat.cast_pos.mpr hq₄_p.pos) (pow_pos hK48_pos 2) (pow_pos hK4_p 2) (by decide) (by decide) (by omega)
      (by norm_num : 1310 + 98 * 14 = 1341 * 2) hq12_1341 hq4_sq
    have hq4_lt : (q₄ : ℝ) < K4 (1 / 2) ^ 2 * M_2h ^ 14 :=
      lt_of_le_of_lt (real_le_pow_lc4f (k := 2) (Nat.one_le_cast.mpr hq₄_p.one_le) (by decide))
        (lt_trans hq4_sq (mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hq12_lt (by positivity) (by decide)) (pow_pos hK4_p 2)))
    exact hclose_rad (lt_of_lt_of_le
      (lt_trans hrad_lt4 (pow_lt_pow_left₀ hq4_lt (Nat.cast_nonneg _) (by decide))) (le_max_right _ _))

/-! ### Block 5 — M7: Anti-Spoof & Pure-`ℕ`/`ℤ` Margin Certificate (Public Theorem 5) -/

/-- **Public Theorem 5 (Anti-Spoof & Pure-`ℕ`/`ℤ` Margin Certificate for `ω(d) = 4` Final Pockets)**:
Certifies Descartes' spoof (`descartesSpoof`, `22021 = 19 ^ 2 * 61`), Voight's negative spoof
(`voightSpoof`, `-127`), all 6 elimination margins (`6662646`, `175218`, `6708645`, `188830`,
`1310`, `994 * 6 - 5515 ≥ 14`, `412 * 10 - 3802 ≥ 41`), `31 ^ 2 + 31 + 1 = 993`, and the two
unconditional `g = 1` inequalities (`15 * (q² + q + 2) < 16 * (q + 1)²` and
`3 * (q² + q + 2) < 4 * (q + 2)²` for all `3 ≤ q`). -/
theorem descartes_and_voight_omega4_final_pockets_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    IsSpoofPerfect voightSpoof ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    (6662646 + 4021038 = 10683684 ∧ 10683684 = 5049 * 2116 ∧ 4021038 = 291 * 13818) ∧
    (175218 + 57036 = 232254 ∧ 232254 = 5049 * 46 ∧ 57036 = 291 * 196) ∧
    (6708645 + 4192146 = 10900791 ∧ 10900791 = 5049 * 2159 ∧ 4192146 = 291 * 14406) ∧
    (188830 + 987 * 2254 = 92 * 26234) ∧
    (1310 + 14 * 98 = 2 * 1341) ∧
    (14 ≤ 994 * 6 - 5515 ∧ 41 ≤ 412 * 10 - 3802) ∧
    31 ^ 2 + 31 + 1 = 993 ∧
    (∀ q : ℕ, 3 ≤ q → 15 * (q ^ 2 + q + 2) < 16 * (q + 1) ^ 2 ∧
      3 * (q ^ 2 + q + 2) < 4 * (q + 2) ^ 2) := by
  have hv := voight_and_descartes_brauer_hilbert_separation
  have hvoight_σ : σ 1 ((9 * 7 * 11 * 19) ^ 2) = 121 * 57 * 133 * 381 := by
    rw [show (9 * 7 * 11 * 19) ^ 2 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_one_prime_pow (by norm_num : Nat.Prime 3) 4,
      sigma_one_prime_pow (by norm_num : Nat.Prime 7) 2,
      sigma_one_prime_pow (by norm_num : Nat.Prime 11) 2,
      sigma_one_prime_pow (by norm_num : Nat.Prime 19) 2]
    norm_num [Finset.sum_range_succ]
  refine ⟨hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.1, by norm_num, by rw [hvoight_σ]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun q hq ↦ ⟨by nlinarith, by nlinarith⟩⟩

end Strategy.Proofs
