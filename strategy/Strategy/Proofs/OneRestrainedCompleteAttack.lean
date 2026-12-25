module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.Proofs.Dickson
public import Assumptions.Proofs.Nielsen
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.LinearForms2Log.Pell7AndDrisApplications
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OneRestrainedQ0Three
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RadicalWallHalfJointRadical
public import Strategy.Proofs.RestrainedBigOmega
public import Strategy.Proofs.SuperNortonPastenCoupling
public import Strategy.Proofs.TopPrimesEngine
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Front 2B — Complete Attack on `1`-Restrained Odd Perfect Numbers & `(k, V)`-Restrained `JRB` Finiteness

This module proves cleanly in Lean `v4.37.0` (completely formalized, standard axioms only, zero warnings):

1. **Block 1 (Unconditional `1`-Restrained `3`-Adic Structure & `p ≡ 1 [MOD 12]`)**:
   - `one_restrained_p_mod_twelve_eq_one`: EVERY `1`-restrained OPN (ALL `α ≥ 1`) satisfies
     `P.p % 12 = 1` (via quadratic reciprocity for `q₀ = 3` and `phi3_prime_factor_mod_three`
     for `q₀ ≠ 3`);
   - `one_restrained_three_structure_all_alpha`: EVERY `1`-restrained OPN (ALL `α ≥ 1`)
     satisfies `2 ≤ e₃`, `P.p % 12 = 1`, `3 ∣ P.u` (killing `|M₁^(1)| ≤ 1` via exact rational
     abundancy bounds), `v₃(σ(p^α)) = v₃(α + 1)`, `3 ∣ P.v ↔ 9 ∣ P.α + 1`, and
     `|M₁^(1)| = 2 * e₃ - v₃(α + 1) ≥ 2`;
   - `one_restrained_three_not_dvd_v`: whenever `¬ (9 ∣ P.α + 1)` (in particular for
     `α = 1, 5, 9, 13, ...`), proves `¬ (3 ∣ P.v)`, `Squarefree P.v`, `Nat.Coprime P.s P.v`,
     `Squarefree (P.s * P.v)`, `3 ^ (e₃ - 1) ∣ P.u`, `v₃(σ(p^α)) = v₃(P.s) ≤ 1`,
     `|M₁^(1)| = 2 * e₃ - v₃(P.s)`, and `2 * e₃ + 1 ≤ omega n`;
   - `one_restrained_alpha_one_three_structure`: sharp `α = 1` specialization (`3 ∤ P.s`,
     `3 ∤ P.v`, `3 ^ e₃ ∣ P.u`, `¬ (3 ∣ P.p + 1)`, `|M₁^(1)| = 2 * e₃`, `2 * e₃ + 2 ≤ omega n`).
2. **Block 2 (Linear `ω`-Pinch & Fixed-`v₃` Finiteness)**:
   - `one_restrained_omega_pinch_unconditional`, `one_restrained_bounded_v3_finite_unconditional`,
     and `one_restrained_bounded_v3_all_alpha_finite_of_effective_abc`.
3. **Block 3 (Ochem–Zelinsky Factorial Explosion, Repunit `abc`, Lock B `abc`, `JRB` `P₁(n)`)**:
   - `one_restrained_factorial_lower_and_ochem_zelinsky`, `one_restrained_repunit_abc_v_bound`,
     `one_restrained_lock_b_abc_bound`, and `one_restrained_alpha_one_P1_subpoly_of_jrb`.
4. **Block 4 (Stretch `F2A-2`)**:
   - `finite_k_restrained_bounded_v3_of_jrb`: pure-Mathlib `(k, V)`-restrained finiteness
     under `JointRadicalBoundStmt` alone (zero `Poly = 0` exception, all `α ≥ 1`).
5. **Block 5 (Anti-Spoof Filter)**:
   - `descartesSpoof_one_restrained_attack_filter` (exact radical `3480477`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Common Private Helpers -/

private lemma m_pos_orc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma sigma_prime_pow_pos_orc {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, mem_range.mpr (Nat.succ_pos a)⟩

private lemma sigma_prime_sq_eq_orc {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one]
  ring

private lemma sigma_three_pow_mod_three_orc (k : ℕ) : σ 1 (3 ^ k) % 3 = 1 := by
  rw [sigma_one_prime_pow Nat.prime_three]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have h3 : 3 ^ (k + 1) % 3 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (Nat.succ_ne_zero k))
    rw [h3]

private lemma factorization_three_sigma_three_pow_orc (k : ℕ) :
    (σ 1 (3 ^ k)).factorization 3 = 0 := by
  have hmod := sigma_three_pow_mod_three_orc k
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

private lemma factorization_three_phi3_orc {q : ℕ} :
    (q ^ 2 + q + 1).factorization 3 = if q % 3 = 1 then 1 else 0 := by
  have hpos : q ^ 2 + q + 1 ≠ 0 := by positivity
  by_cases h1 : q % 3 = 1
  · rw [ite_eq_left h1]
    have h3 : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr h1
    have hge1 : 1 ≤ (q ^ 2 + q + 1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three hpos h3
    have hnot9 : ¬ 3 ^ 2 ∣ q ^ 2 + q + 1 := by
      simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using not_nine_dvd_phi3 q
    have hlt2 : ¬ 2 ≤ (q ^ 2 + q + 1).factorization 3 := fun h2 ↦
      hnot9 ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).mpr h2)
    omega
  · rw [ite_eq_right h1]
    have hndvd : ¬ 3 ∣ q ^ 2 + q + 1 := fun h ↦ h1 ((three_dvd_phi3_iff q).mp h)
    exact Nat.factorization_eq_zero_of_not_dvd hndvd

private lemma odd_of_dvd_odd_orc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private lemma params_factorization_orc {n : ℕ} (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors ∧
    n.factorization P.p = P.α ∧
    (∀ q, q ≠ P.p → n.factorization q = 2 * P.m.factorization q) := by
  have hm_pos := m_pos_orc P
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self _ _
  have hp_not_m : P.p ∉ P.m.primeFactors := (omega_and_radical_eq_of_params n P).2.1
  have hp_fm : P.m.factorization P.p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp_not_m ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨P.hp_prime, hd⟩)
  have hfn : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
    congrArg Nat.factorization P.hn_eq
  have hfp : n.factorization P.p = P.α := by
    rw [hfn, Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, P.hp_prime.factorization_self,
      hp_fm, mul_one, mul_zero, add_zero]
  have hfq : ∀ q, q ≠ P.p → n.factorization q = 2 * P.m.factorization q := by
    intro q hqp
    rw [hfn, Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      P.hp_prime.factorization, Finsupp.single_eq_of_ne hqp, mul_zero, zero_add]
  exact ⟨hp_mem, hfp, hfq⟩

private lemma sigma_m_sq_prod_orc {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_orc P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma factorization_prod_apply_orc {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ S, f x ≠ 0)
    (r : ℕ) :
    (∏ x ∈ S, f x).factorization r = ∑ x ∈ S, (f x).factorization r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (mem_insert_self a s)
    have hs0 : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ hf x (mem_insert_of_mem hx)
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hs0, add_apply,
      ih fun x hx ↦ hf x (mem_insert_of_mem hx)]

private lemma squarefree_factorization_le_one_orc {s q : ℕ} (hs : Squarefree s) (hq : q.Prime) :
    s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private lemma squarefree_of_factorization_le_one_orc {k : ℕ} (hk0 : k ≠ 0)
    (hle : ∀ q : ℕ, q.Prime → k.factorization q ≤ 1) : Squarefree k := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hpow : q ^ 2 ∣ k := by rwa [sq]
  have h2 : 2 ≤ k.factorization q := (hq.pow_dvd_iff_le_factorization hk0).mp hpow
  have h1 := hle q hq
  omega

private lemma coprime_of_factorization_disj_orc {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hdisj : ∀ q : ℕ, q.Prime → a.factorization q = 0 ∨ b.factorization q = 0) :
    Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun q hq hqa hqb ↦ ?_
  have h1 : 1 ≤ a.factorization q := (hq.dvd_iff_one_le_factorization ha).mp hqa
  have h2 : 1 ≤ b.factorization q := (hq.dvd_iff_one_le_factorization hb).mp hqb
  rcases hdisj q hq with h0 | h0 <;> omega

private lemma prime_dvd_finset_prod_orc {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hpi⟩

private lemma prod_le_prod_nonneg_orc {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

/-! ### Block 1 — Unconditional `p ≡ 1 [MOD 12]` & Complete `3`-Adic Structure for `1`-Restrained OPNs -/

private lemma not_isSquare_two_zmod3_orc : ¬ IsSquare (2 : ZMod 3) := by decide

/-- **Unconditional `P.p % 12 = 1` for EVERY `1`-Restrained Odd Perfect Number (ALL `α ≥ 1`)**:
since `3 ^ 4 ∣ n` (`one_restrained_q0_eq_three`) and every other `q ∈ P.m.primeFactors` has
`v_q(P.m) = 1`, the Euler generator `q₀` of `P.p` either satisfies `q₀ ≠ 3` (forcing
`P.p ∣ q₀² + q₀ + 1`, hence `P.p % 3 = 1`) or `q₀ = 3` (forcing `P.p ∣ 3^(2e₃ + 1) - 1`, so `3` is
a square mod `P.p`, hence by quadratic reciprocity and `P.p % 4 = 1`, `P.p` is a square mod `3`,
i.e. `P.p % 3 = 1`). Combined with `P.p % 4 = 1`, this gives `P.p % 12 = 1` and `13 ≤ P.p`. -/
theorem one_restrained_p_mod_twelve_eq_one
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    P.p % 12 = 1 ∧ 13 ≤ P.p := by
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  obtain ⟨_, _, hq_fact⟩ := params_factorization_orc P
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have hp_dvd_σm : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← sigma_m_sq_prod_orc P, P.hsigma_m]
    have hα_pos : 1 ≤ P.α := by have := P.hα4; omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _) _
  obtain ⟨q₀, hq₀_m, hp_dvd_q₀⟩ :=
    prime_dvd_finset_prod_orc P.m.primeFactors _ P.hp_prime hp_dvd_σm
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_mem_n : q₀ ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem hq₀_m
  have hq₀_ne_p : q₀ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq₀_m)
  have hp_mod3 : P.p % 3 = 1 := by
    by_cases hq₀3 : q₀ = 3
    · subst hq₀3
      set e₃ := P.m.factorization 3
      have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
      have hp_dvd_pow_sub : P.p ∣ 3 ^ (2 * e₃ + 1) - 1 := by
        have h2σ : 2 * σ 1 (3 ^ (2 * e₃)) = 3 ^ (2 * e₃ + 1) - 1 := by omega
        rw [← h2σ]
        exact dvd_mul_of_dvd_right hp_dvd_q₀ 2
      have hpow_zmod : ((3 : ZMod P.p) ^ (2 * e₃ + 1)) = 1 := by
        have h1_le : 1 ≤ 3 ^ (2 * e₃ + 1) := Nat.one_le_pow _ _ (by decide)
        have h0 : ((3 ^ (2 * e₃ + 1) - 1 : ℕ) : ZMod P.p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ P.p).mpr hp_dvd_pow_sub
        rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      have hsq3 : IsSquare (3 : ZMod P.p) := by
        refine ⟨(3 : ZMod P.p) ^ (e₃ + 1), ?_⟩
        calc (3 : ZMod P.p) = 1 * (3 : ZMod P.p) := (one_mul _).symm
          _ = (3 : ZMod P.p) ^ (2 * e₃ + 1) * (3 : ZMod P.p) := by rw [hpow_zmod]
          _ = (3 : ZMod P.p) ^ (2 * e₃ + 2) := (pow_succ _ _).symm
          _ = (3 : ZMod P.p) ^ (e₃ + 1) * (3 : ZMod P.p) ^ (e₃ + 1) := by
                rw [← pow_add]; congr 1; omega
      have : Fact P.p.Prime := ⟨P.hp_prime⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hsq_p3 : IsSquare (P.p : ZMod 3) :=
        (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one P.hp4 (by decide : (3 : ℕ) ≠ 2)).mp hsq3
      have hp_ndvd3 : ¬ (3 ∣ P.p) := fun h ↦
        hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp h).symm
      have hp_ne2_mod3 : P.p % 3 ≠ 2 := by
        intro h2
        have hcast : (P.p : ZMod 3) = (2 : ZMod 3) := by
          rw [← ZMod.natCast_mod P.p 3, h2]
          rfl
        rw [hcast] at hsq_p3
        exact not_isSquare_two_zmod3_orc hsq_p3
      omega
    · have hvq₀ : P.m.factorization q₀ = 1 := by
        have h2 := hrest_eq2 q₀ hq₀_mem_n hq₀_ne_p hq₀3
        have hf := hq_fact q₀ hq₀_ne_p
        omega
      rw [hvq₀, mul_one, sigma_prime_sq_eq_orc hq₀_pr] at hp_dvd_q₀
      exact (phi3_prime_factor_mod_three P.hp_prime hp_dvd_q₀).resolve_left hp_ne3
  have hp12 : P.p % 12 = 1 := by have := P.hp4; omega
  have hp13 : 13 ≤ P.p := by have := P.hp_prime.two_le; omega
  exact ⟨hp12, hp13⟩

private lemma phi3_div_sq_mono_orc {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (((b : ℝ) ^ 2 + (b : ℝ) + 1) / (b : ℝ) ^ 2) ≤
      (((a : ℝ) ^ 2 + (a : ℝ) + 1) / (a : ℝ) ^ 2) := by
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hb_r : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_r hab_r
  rw [div_le_div_iff₀ (pow_pos hb_r 2) (pow_pos ha_r 2)]
  have hdiff : ((a : ℝ) ^ 2 + (a : ℝ) + 1) * (b : ℝ) ^ 2 -
      ((b : ℝ) ^ 2 + (b : ℝ) + 1) * (a : ℝ) ^ 2 =
      ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * (b : ℝ) + (a : ℝ) + (b : ℝ)) := by ring
  have hnn : 0 ≤ ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * (b : ℝ) + (a : ℝ) + (b : ℝ)) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private lemma exp_le_inv_one_sub_orc {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  rw [Real.exp_neg] at h2
  have h3 := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos x)) h1).mpr h2
  rwa [inv_inv] at h3

/-- Upper bound on the Euler product over primes `q ∈ S` (`q ≥ 5, q % 3 = 2, q.Prime`)
whose `q² + q + 1` is `{p}`-smooth for a prime `p ≡ 1 [MOD 12]`:
`∏ q ∈ S, (q² + q + 1) / q² ≤ (3541 / 3481) * (125 / 122)`. -/
private lemma prod_pure_p_phi3_le_orc {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1)
    (S : Finset ℕ)
    (hS_props : ∀ q ∈ S, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ {p}) :
    ∏ q ∈ S, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (3541 / 3481 : ℝ) * (125 / 122) := by
  classical
  have hp13 : 13 ≤ p := by have := hp.two_le; omega
  set S₁ := S.filter (fun q ↦ q ^ 2 + q + 1 = p)
  set S₃ := S.filter (fun q ↦ q ^ 2 + q + 1 ≠ p)
  have hsplit : S = S₁ ∪ S₃ := by
    ext q
    simp only [S₁, S₃, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₃ := by
    rw [Finset.disjoint_left]
    intro q h1 h3
    exact (mem_filter.mp h3).2 (mem_filter.mp h1).2
  rw [hsplit, Finset.prod_union hdisj]
  have hS₁_le : ∏ q ∈ S₁, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ 3541 / 3481 := by
    by_cases hempty : S₁ = ∅
    · rw [hempty, Finset.prod_empty]; norm_num
    · obtain ⟨q, hq1⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      have hS₁_eq : S₁ = {q} := by
        ext r
        simp only [mem_singleton]
        constructor
        · intro hr1
          exact phi3_inj ((mem_filter.mp hr1).2.trans (mem_filter.mp hq1).2.symm)
        · rintro rfl; exact hq1
      rw [hS₁_eq, Finset.prod_singleton]
      have hqS := (mem_filter.mp hq1).1
      have hq_eq : q ^ 2 + q + 1 = p := (mem_filter.mp hq1).2
      obtain ⟨hq_pr, hq5, hq3, _⟩ := hS_props q hqS
      have hq_odd : q % 2 = 1 := by
        have hne2 : q ≠ 2 := by omega
        exact Nat.odd_iff.mp (hq_pr.odd_of_ne_two hne2)
      have hq4 : q % 4 = 3 := by
        have hmod4 : (q ^ 2 + q + 1) % 4 = 1 := by rw [hq_eq]; omega
        have hcases : q % 4 = 1 ∨ q % 4 = 3 := by omega
        rcases hcases with h1 | h3
        · exfalso
          have hq_decomp : q = 4 * (q / 4) + 1 := by omega
          have hval4 : q ^ 2 + q + 1 = 4 * (4 * (q / 4) ^ 2 + 3 * (q / 4)) + 3 := by
            conv_lhs => rw [hq_decomp]
            ring
          omega
        · exact h3
      have hq12 : q % 12 = 11 := by omega
      have hq59 : 59 ≤ q := by
        by_contra hlt
        have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact absurd (hq_eq ▸ hp) (by norm_num : ¬ Nat.Prime (11 ^ 2 + 11 + 1))
        · exact absurd (hq_eq ▸ hp) (by norm_num : ¬ Nat.Prime (23 ^ 2 + 23 + 1))
        · exact absurd hq_pr (by norm_num : ¬ Nat.Prime 35)
        · exact absurd (hq_eq ▸ hp) (by norm_num : ¬ Nat.Prime (47 ^ 2 + 47 + 1))
      have hmono := phi3_div_sq_mono_orc (by decide : 0 < 59) hq59
      linarith [show (((59 : ℕ) : ℝ) ^ 2 + ((59 : ℕ) : ℝ) + 1) / ((59 : ℕ) : ℝ) ^ 2 =
          3541 / 3481 by norm_num]
  have hS₃_le : ∏ q ∈ S₃, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ 125 / 122 := by
    have hnot_sq_p : ¬ IsSquare p := by
      rintro ⟨r, hr⟩
      have hr2 : p = r ^ 2 := by rw [sq]; exact hr
      have hdiv : r ∣ p := ⟨r, hr⟩
      rcases hp.eq_one_or_self_of_dvd r hdiv with rfl | rfl
      · norm_num at hr2; omega
      · nlinarith [hp.two_le]
    have hprod_exp := prod_phi3_div_sq_le_exp_euler {p}
      (fun r hr ↦ by rw [mem_singleton.mp hr]; exact hp)
      S₃ {p}
      (fun q hq ↦ (hS_props q (mem_filter.mp hq).1).2.1)
      (fun q hq ↦ (hS_props q (mem_filter.mp hq).1).2.2.2)
      (fun M hM ↦ by rw [mem_singleton.mp hM]; exact hp.pos)
      (fun M hM ↦ by rw [mem_singleton.mp hM, hp.primeFactors])
      (fun M hM ↦ by rw [mem_singleton.mp hM]; exact hnot_sq_p)
      (fun q hq hmem ↦ (mem_filter.mp hq).2 (mem_singleton.mp hmem))
    simp only [prod_singleton, sum_singleton] at hprod_exp
    refine le_trans hprod_exp ?_
    set x : ℝ := (Real.sqrt (p : ℝ))⁻¹
    set y : ℝ := ((p : ℝ))⁻¹
    have hp_r : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp13
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hx_pos : 0 < x := inv_pos.mpr hs_pos
    have hy_pos : 0 < y := inv_pos.mpr hp_pos
    have hxy : x ^ 2 = y := by
      dsimp only [x, y]
      rw [inv_pow, Real.sq_sqrt hp_pos.le]
    have hy_le : y ≤ 1 / 13 := by
      dsimp only [y]
      rw [inv_le_comm₀ hp_pos (by norm_num : (0 : ℝ) < 1 / 13)]
      norm_num
      linarith
    have hs_ge : (36 / 10 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hp_pos.le]
      linarith
    have hx_le : x ≤ 5 / 18 := by
      dsimp only [x]
      have h1 := (inv_le_inv₀ hs_pos (by norm_num : (0 : ℝ) < 36 / 10)).mpr hs_ge
      linarith [show ((36 / 10 : ℝ))⁻¹ = 5 / 18 by norm_num]
    have hx_lt1 : x < 1 := by linarith
    have hy_lt1 : y < 1 := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have h1my : 0 < 1 - y := by linarith
    have h1my2 : 0 < 1 - y ^ 2 := by nlinarith
    have hterm1 : (1 - x)⁻¹ - (1 - y)⁻¹ - x ≤ 5 / 216 := by
      have hid : (1 - x)⁻¹ - (1 - y)⁻¹ - x = x ^ 3 / (1 - y) := by
        have h1mx2 : 1 - x ^ 2 ≠ 0 := by linarith [hxy, h1my]
        rw [← hxy]
        field_simp [h1mx.ne', h1mx2]
        ring
      rw [hid, div_le_iff₀ h1my]
      have hx3 : x ^ 3 ≤ (5 / 18 : ℝ) * (1 / 13) := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this, hxy]
        nlinarith
      nlinarith
    have hterm2 : (1 - y)⁻¹ - (1 - y ^ 2)⁻¹ - y ≤ 1 / 2184 := by
      have hid : (1 - y)⁻¹ - (1 - y ^ 2)⁻¹ - y = y ^ 3 / (1 - y ^ 2) := by
        field_simp
        ring
      rw [hid, div_le_iff₀ h1my2]
      have hy3 : y ^ 3 ≤ (1 / 13 : ℝ) ^ 3 := by
        exact pow_le_pow_left₀ hy_pos.le hy_le 3
      have h1my2_ge : (168 / 169 : ℝ) ≤ 1 - y ^ 2 := by nlinarith
      nlinarith
    have hexp_arg :
        ((1 - x)⁻¹ - (1 - y)⁻¹ - x) + (29 / 25 : ℝ) * ((1 - y)⁻¹ - (1 - y ^ 2)⁻¹ - y) ≤
          24 / 1000 := by
      linarith
    calc Real.exp (((1 - x)⁻¹ - (1 - y)⁻¹ - x) +
            (29 / 25 : ℝ) * ((1 - y)⁻¹ - (1 - y ^ 2)⁻¹ - y))
        ≤ Real.exp (24 / 1000) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ (1 - (24 / 1000 : ℝ))⁻¹ := exp_le_inv_one_sub_orc (by norm_num)
      _ = 125 / 122 := by norm_num
  have hS₁_nn : 0 ≤ ∏ q ∈ S₁, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  exact mul_le_mul hS₁_le hS₃_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)

/-- Exact abundancy product identity for a `1`-restrained OPN:
`2 = (σ(3^{2e₃}) / 3^{2e₃}) * (σ(p^α) / p^α) * (∏ r ∈ M₁^(1), (r²+r+1)/r²) * (∏ q ∈ M₁^(2), (q²+q+1)/q²)`. -/
private lemma one_restrained_abundancy_split_orc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    (2 : ℝ) <
      (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
        (∏ r ∈ n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1),
          (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
        (∏ q ∈ n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2),
          (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) := by
  set e₃ := P.m.factorization 3
  set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  set M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2)
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  obtain ⟨hp_mem, hp_fact, hq_fact⟩ := params_factorization_orc P
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3 : n.factorization 3 = 2 * e₃ := hq_fact 3 h3_ne_p
  have hσ_eq : 2 * n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact ((Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf).symm
  have hn_prod : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hn0).symm
  have htwo_eq : (2 : ℝ) =
      ∏ q ∈ n.primeFactors, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) := by
    have hmul_r : (2 : ℝ) * (n : ℝ) =
        ∏ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q) : ℝ) := by
      exact_mod_cast hσ_eq
    have hn_r : (n : ℝ) = ∏ q ∈ n.primeFactors, ((q ^ n.factorization q : ℕ) : ℝ) := by
      exact_mod_cast hn_prod
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    rw [Finset.prod_div_distrib, ← hmul_r, ← hn_r]
    field_simp
  have h3_in_erase : 3 ∈ n.primeFactors.erase P.p := Finset.mem_erase.mpr ⟨h3_ne_p, h3_mem⟩
  have hR_eq : (n.primeFactors.erase P.p).erase 3 = M11 ∪ M12 := by
    ext q
    simp only [M11, M12, mem_erase, mem_union, mem_filter]
    constructor
    · rintro ⟨hq3, hqp, hqm⟩
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
      have hndvd3 : ¬ 3 ∣ q := fun h ↦
        hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp h).symm
      have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hmod with h1' | h2'
      · exact Or.inl ⟨hqm, hqp, h1'⟩
      · exact Or.inr ⟨hqm, hqp, h2'⟩
    · rintro (⟨hqm, hqp, h1'⟩ | ⟨hqm, hqp, h2'⟩)
      · exact ⟨by omega, hqp, hqm⟩
      · exact ⟨by omega, hqp, hqm⟩
  have hdisj12 : Disjoint M11 M12 := by
    rw [Finset.disjoint_left]
    intro q h1' h2'
    have := (mem_filter.mp h1').2.2
    have := (mem_filter.mp h2').2.2
    omega
  have hcongr11 :
      ∏ r ∈ M11, ((σ 1 (r ^ n.factorization r) : ℝ) / ((r ^ n.factorization r : ℕ) : ℝ)) =
        ∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rcases mem_filter.mp hr with ⟨hrm, hrp, hr1⟩
    have hr3 : r ≠ 3 := by omega
    rw [hrest_eq2 r hrm hrp hr3, sigma_prime_sq_eq_orc (Nat.prime_of_mem_primeFactors hrm)]
    push_cast
    ring
  have hcongr12 :
      ∏ q ∈ M12, ((σ 1 (q ^ n.factorization q) : ℝ) / ((q ^ n.factorization q : ℕ) : ℝ)) =
        ∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rcases mem_filter.mp hq with ⟨hqm, hqp, hq2⟩
    have hq3 : q ≠ 3 := by omega
    rw [hrest_eq2 q hqm hqp hq3, sigma_prime_sq_eq_orc (Nat.prime_of_mem_primeFactors hqm)]
    push_cast
    ring
  conv_lhs =>
    rw [htwo_eq, ← Finset.mul_prod_erase _ _ hp_mem, ← Finset.mul_prod_erase _ _ h3_in_erase,
      hR_eq, Finset.prod_union hdisj12, hcongr11, hcongr12, hp_fact, hv3]
  have h3_lt : ((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ)) < 3 / 2 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
    have hnat : σ 1 (3 ^ (2 * e₃)) * 2 < 3 * 3 ^ (2 * e₃) := by
      rw [pow_succ'] at hgeom; omega
    have hpos : (0 : ℝ) < ((3 ^ (2 * e₃) : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast hnat
  have hp_lt : ((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) <
      (P.p : ℝ) / ((P.p : ℝ) - 1) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have hnat : (P.p - 1) * σ 1 (P.p ^ P.α) < P.p * P.p ^ P.α := by
      rw [pow_succ'] at hgeom; omega
    have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
    have hsub_pos : (0 : ℝ) < (P.p : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) := by
      exact_mod_cast pow_pos P.hp_prime.pos P.α
    rw [div_lt_div_iff₀ hpos hsub_pos]
    have hcast : ((P.p - 1 : ℕ) : ℝ) = (P.p : ℝ) - 1 := by
      rw [Nat.cast_sub P.hp_prime.one_le, Nat.cast_one]
    have hreal : ((P.p - 1 : ℕ) : ℝ) * (σ 1 (P.p ^ P.α) : ℝ) <
        (P.p : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcast] at hreal
    linarith
  have h11_pos : 0 < ∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2) :=
    Finset.prod_pos fun r hr ↦ by
      have hr_pos : (0 : ℝ) < (r : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos
      positivity
  have h12_pos : 0 < ∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
    Finset.prod_pos fun q hq ↦ by
      have hq_pos : (0 : ℝ) < (q : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos
      positivity
  have h3_pos : (0 : ℝ) < ((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ)) := by
    have : 0 < σ 1 (3 ^ (2 * e₃)) := sigma_prime_pow_pos_orc Nat.prime_three _
    positivity
  have hp_pos : (0 : ℝ) < ((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) := by
    have : 0 < σ 1 (P.p ^ P.α) := sigma_prime_pow_pos_orc P.hp_prime _
    have : 0 < P.p ^ P.α := pow_pos P.hp_prime.pos _
    positivity
  have h12_mul :
      ((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) *
        ((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ)) <
      (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) := by
    calc ((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) *
            ((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ))
        < ((P.p : ℝ) / ((P.p : ℝ) - 1)) * (3 / 2 : ℝ) := mul_lt_mul'' hp_lt h3_lt hp_pos.le h3_pos.le
      _ = (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) := mul_comm _ _
  have hfinal := mul_lt_mul_of_pos_right h12_mul (mul_pos h11_pos h12_pos)
  linarith [show ((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) *
      (((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ)) *
        ((∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
         (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)))) =
      (((σ 1 (P.p ^ P.α) : ℝ) / ((P.p ^ P.α : ℕ) : ℝ)) *
        ((σ 1 (3 ^ (2 * e₃)) : ℝ) / ((3 ^ (2 * e₃) : ℕ) : ℝ))) *
      ((∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
       (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2))) by ring,
    show (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
        (∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
        (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) =
      ((3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1))) *
      ((∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
       (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2))) by ring]

/-- For every `q ∈ M₁^(2)` of a `1`-restrained OPN, every prime divisor `t ∣ q² + q + 1`
lies in `insert P.p M₁^(1)`. -/
private lemma one_restrained_M12_support_orc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) {q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2)) :
    q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧
    (q ^ 2 + q + 1).primeFactors ⊆
      insert P.p (n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  rcases mem_filter.mp hq with ⟨hqm, hqp, hq2⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors hqm)
  have hq5 : 5 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hq3 : q ≠ 3 := by omega
  have hvq : n.factorization q = 2 := hrest_eq2 q hqm hqp hq3
  refine ⟨hq_pr, hq5, hq2, fun t ht ↦ ?_⟩
  have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_dvd_phi : t ∣ q ^ 2 + q + 1 := Nat.dvd_of_mem_primeFactors ht
  have ht_ne3 : t ≠ 3 := by
    intro h3
    rw [h3] at ht_dvd_phi
    have := (three_dvd_phi3_iff q).mp ht_dvd_phi
    omega
  have ht_mod3 : t % 3 = 1 := (phi3_prime_factor_mod_three ht_pr ht_dvd_phi).resolve_left ht_ne3
  have ht_odd : Odd t := odd_of_dvd_odd_orc (phi3_odd q) ht_dvd_phi
  have ht_dvd_2n : t ∣ 2 * n := by
    have hσ : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hqm)
    rw [hvq, sigma_prime_sq_eq_orc hq_pr]
    exact ht_dvd_phi
  have ht_dvd_n : t ∣ n := (Nat.Coprime.symm (Nat.coprime_two_left.mpr ht_odd)).dvd_of_dvd_mul_left ht_dvd_2n
  have ht_mem_n : t ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨ht_pr, ht_dvd_n⟩
  by_cases htp : t = P.p
  · exact mem_insert.mpr (Or.inl htp)
  · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨ht_mem_n, htp, ht_mod3⟩))

/-- **Subcase 2a + 2b Unconditional Abundancy Kill**: for EVERY `1`-restrained OPN (ALL `α ≥ 1`),
`|M₁^(1)| ≤ 1` is IMPOSSIBLE (`2 ≤ |M₁^(1)|`). -/
private lemma one_restrained_card_M11_ge_two_orc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    2 ≤ (n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)).card := by
  classical
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  obtain ⟨hp12, hp13⟩ := one_restrained_p_mod_twelve_eq_one n P hodd hperf h1
  set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  set M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2)
  have hab : (2 : ℝ) <
      (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
        (∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) *
        (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) :=
    one_restrained_abundancy_split_orc P hodd hperf h1
  by_contra hlt2
  have hcard01 : M11.card = 0 ∨ M11.card = 1 := by omega
  rcases hcard01 with h0 | h1card
  · -- Subcase 2a: `M11 = ∅`
    have hM11_empty : M11 = ∅ := Finset.card_eq_zero.mp h0
    have hM12_le : ∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        (3541 / 3481 : ℝ) * (125 / 122) := by
      refine prod_pure_p_phi3_le_orc P.hp_prime hp12 M12 fun q hq ↦ ?_
      have hs := one_restrained_M12_support_orc P hodd hperf h1 hq
      change q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ insert P.p M11 at hs
      rw [hM11_empty] at hs
      exact hs
    have hp_div : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 13 / 12 := by
      have hp_r : (13 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp13
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hM11_prod : (∏ r ∈ M11, (((r : ℝ) ^ 2 + (r : ℝ) + 1) / (r : ℝ) ^ 2)) = 1 := by
      rw [hM11_empty, Finset.prod_empty]
    rw [hM11_prod, mul_one] at hab
    have hM12_nn : 0 ≤ ∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have hbound : (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
        (∏ q ∈ M12, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) ≤
        (3 / 2 : ℝ) * (13 / 12) * ((3541 / 3481) * (125 / 122)) := by
      have h1' : (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) ≤ (3 / 2 : ℝ) * (13 / 12) :=
        mul_le_mul_of_nonneg_left hp_div (by norm_num)
      exact mul_le_mul h1' hM12_le hM12_nn (by norm_num)
    linarith [show (3 / 2 : ℝ) * (13 / 12) * ((3541 / 3481) * (125 / 122)) < 2 by norm_num]
  · -- Subcase 2b: `M11 = {r₀}`
    obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp h1card
    have hr₀_mem : r₀ ∈ M11 := by rw [hr₀_eq]; exact mem_singleton_self r₀
    rcases mem_filter.mp hr₀_mem with ⟨hr₀_n, hr₀_ne_p, hr₀_mod3⟩
    have hr₀_pr : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀_n
    have hr₀_odd : Odd r₀ := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors hr₀_n)
    have hr₀_ne3 : r₀ ≠ 3 := by omega
    have hr₀_ge7 : 7 ≤ r₀ := by have := hr₀_pr.two_le; have := Nat.odd_iff.mp hr₀_odd; omega
    have hr₀_v2 : n.factorization r₀ = 2 := hrest_eq2 r₀ hr₀_n hr₀_ne_p hr₀_ne3
    -- Step 1: `r₀² + r₀ + 1 = 3 * P.p ^ c` with `c ≥ 1`
    have hr₀_phi_pf : (r₀ ^ 2 + r₀ + 1).primeFactors ⊆ {3, P.p} := by
      intro t ht
      have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors ht
      have ht_dvd : t ∣ r₀ ^ 2 + r₀ + 1 := Nat.dvd_of_mem_primeFactors ht
      rcases phi3_prime_factor_mod_three ht_pr ht_dvd with rfl | ht1
      · exact mem_insert_self 3 _
      · have ht_ne_r₀ : t ≠ r₀ := by
          intro heq
          rw [heq] at ht_dvd
          have h1dvd : r₀ ∣ 1 := (Nat.dvd_add_right ⟨r₀ + 1, by ring⟩).mp ht_dvd
          exact hr₀_pr.not_dvd_one h1dvd
        have ht_odd : Odd t := odd_of_dvd_odd_orc (phi3_odd r₀) ht_dvd
        have ht_dvd_2n : t ∣ 2 * n := by
          have hσ : σ 1 n = 2 * n := by
            rw [sigma_one_apply]
            exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
          rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hr₀_n)
          rw [hr₀_v2, sigma_prime_sq_eq_orc hr₀_pr]
          exact ht_dvd
        have ht_dvd_n : t ∣ n :=
          (Nat.Coprime.symm (Nat.coprime_two_left.mpr ht_odd)).dvd_of_dvd_mul_left ht_dvd_2n
        have ht_n : t ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨ht_pr, ht_dvd_n⟩
        by_cases htp : t = P.p
        · exact mem_insert_of_mem (mem_singleton.mpr htp)
        · exfalso
          have ht_in : t ∈ M11 := mem_filter.mpr ⟨ht_n, htp, ht1⟩
          rw [hr₀_eq, mem_singleton] at ht_in
          exact ht_ne_r₀ ht_in
    have hr₀_eq_pow : ∃ c : ℕ, 1 ≤ c ∧ r₀ ^ 2 + r₀ + 1 = 3 * P.p ^ c := by
      set M := r₀ ^ 2 + r₀ + 1
      have hM0 : M ≠ 0 := by positivity
      have hv3_M : M.factorization 3 = 1 := by
        rw [factorization_three_phi3_orc, ite_eq_left hr₀_mod3]
      set c := M.factorization P.p
      have hM_prod : M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hM0).symm
      have hM_eq : M = 3 * P.p ^ c := by
        have hsub : M.primeFactors ⊆ {3, P.p} := hr₀_phi_pf
        have h3_ne_p : (3 : ℕ) ≠ P.p := by omega
        have hprod_eq : ∏ q ∈ ({3, P.p} : Finset ℕ), q ^ M.factorization q =
            ∏ q ∈ M.primeFactors, q ^ M.factorization q := by
          refine (Finset.prod_subset hsub fun q _ hq_not ↦ ?_).symm
          have : M.factorization q = 0 := by
            by_contra hne
            exact hq_not (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
          rw [this, pow_zero]
        rw [hM_prod, ← hprod_eq, Finset.prod_pair h3_ne_p, hv3_M, pow_one]
      have hc1 : 1 ≤ c := by
        by_contra hc0
        have : c = 0 := by omega
        rw [this, pow_zero, mul_one] at hM_eq
        dsimp only [M] at hM_eq
        nlinarith [hr₀_ge7]
      exact ⟨c, hc1, hM_eq⟩
    obtain ⟨c, hc1, hr₀_pow⟩ := hr₀_eq_pow
    -- Step 2: `B(P.p, r₀) ≤ 1652 / 1000`
    have hB_le :
        (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
          (((r₀ : ℝ) ^ 2 + (r₀ : ℝ) + 1) / (r₀ : ℝ) ^ 2) ≤ 1652 / 1000 := by
      have hr₀_ne7 : r₀ ≠ 7 := by
        rintro rfl
        have hpc : P.p ^ c = 19 := by omega
        have hp19 : P.p = 19 := by
          have hd : P.p ∣ 19 := hpc ▸ dvd_pow_self P.p (by omega)
          exact ((by decide : Nat.Prime 19).eq_one_or_self_of_dvd P.p hd).resolve_left P.hp_prime.ne_one
        omega
      by_cases hr13 : r₀ = 13
      · subst hr13
        have hpc : P.p ^ c = 61 := by omega
        have hp61 : P.p = 61 := by
          have hd : P.p ∣ 61 := hpc ▸ dvd_pow_self P.p (by omega)
          exact ((by decide : Nat.Prime 61).eq_one_or_self_of_dvd P.p hd).resolve_left P.hp_prime.ne_one
        rw [hp61]
        norm_num
      · have hr₀_ge19 : 19 ≤ r₀ := by
          have hmod6 : r₀ % 6 = 1 := by have := Nat.odd_iff.mp hr₀_odd; omega
          omega
        by_cases hp_eq13 : P.p = 13
        · have hc3 : 3 ≤ c := by
            by_contra hlt3
            have h12 : c = 1 ∨ c = 2 := by omega
            rcases h12 with rfl | rfl
            · rw [hp_eq13] at hr₀_pow; nlinarith [hr₀_ge19]
            · rw [hp_eq13] at hr₀_pow
              have hr22 : r₀ = 22 := by nlinarith
              exact absurd (hr22 ▸ hr₀_pr) (by decide : ¬ Nat.Prime 22)
          have hr₀_ge81 : 81 ≤ r₀ := by
            have hpow3 : 13 ^ 3 ≤ 13 ^ c := Nat.pow_le_pow_right (by decide) hc3
            rw [hp_eq13] at hr₀_pow
            nlinarith
          have hmono := phi3_div_sq_mono_orc (by decide : 0 < 81) hr₀_ge81
          rw [hp_eq13]
          have h81_val : (((81 : ℕ) : ℝ) ^ 2 + ((81 : ℕ) : ℝ) + 1) / ((81 : ℕ) : ℝ) ^ 2 =
              6643 / 6561 := by norm_num
          have h1 : (((r₀ : ℝ) ^ 2 + (r₀ : ℝ) + 1) / (r₀ : ℝ) ^ 2) ≤ 6643 / 6561 := by
            linarith
          have h2 : (3 / 2 : ℝ) * (((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1)) = 13 / 8 := by norm_num
          rw [h2]
          linarith
        · have hp37 : 37 ≤ P.p := by
            by_contra hlt
            have h25 : P.p = 25 := by omega
            exact absurd (h25 ▸ P.hp_prime) (by decide : ¬ Nat.Prime 25)
          have hp_div : (P.p : ℝ) / ((P.p : ℝ) - 1) ≤ 37 / 36 := by
            have hp_r : (37 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp37
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          have hmono := phi3_div_sq_mono_orc (by decide : 0 < 19) hr₀_ge19
          have h19_val : (((19 : ℕ) : ℝ) ^ 2 + ((19 : ℕ) : ℝ) + 1) / ((19 : ℕ) : ℝ) ^ 2 =
              381 / 361 := by norm_num
          have hr_le : (((r₀ : ℝ) ^ 2 + (r₀ : ℝ) + 1) / (r₀ : ℝ) ^ 2) ≤ 381 / 361 := by linarith
          have h1 : (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) ≤ (3 / 2 : ℝ) * (37 / 36) :=
            mul_le_mul_of_nonneg_left hp_div (by norm_num)
          have hr_nn : 0 ≤ (((r₀ : ℝ) ^ 2 + (r₀ : ℝ) + 1) / (r₀ : ℝ) ^ 2) := by positivity
          have hmul := mul_le_mul h1 hr_le hr_nn (by norm_num)
          linarith [show (3 / 2 : ℝ) * (37 / 36) * (381 / 361) ≤ 1652 / 1000 by norm_num]
    -- Step 3: every `q ∈ M12` satisfies `17 ≤ q`
    have hM12_ge17 : ∀ q ∈ M12, 17 ≤ q := by
      intro q hq
      obtain ⟨hq_pr, hq5, hq2, hq_pf⟩ := one_restrained_M12_support_orc P hodd hperf h1 hq
      change (q ^ 2 + q + 1).primeFactors ⊆ insert P.p M11 at hq_pf
      rw [hr₀_eq] at hq_pf
      have hq_odd : Odd q := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
      have hq_mod6 : q % 6 = 5 := by have := Nat.odd_iff.mp hq_odd; omega
      have hq_ne5 : q ≠ 5 := by
        rintro rfl
        have h31_in : 31 ∈ (5 ^ 2 + 5 + 1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        have h31_mem := hq_pf h31_in
        simp only [mem_insert, mem_singleton] at h31_mem
        rcases h31_mem with h31p | h31r
        · omega
        · rw [← h31r] at hr₀_pow
          have hpc : P.p ^ c = 331 := by omega
          have hp331 : P.p = 331 := by
            have hd : P.p ∣ 331 := hpc ▸ dvd_pow_self P.p (by omega)
            exact ((by norm_num : Nat.Prime 331).eq_one_or_self_of_dvd P.p hd).resolve_left P.hp_prime.ne_one
          omega
      have hq_ne11 : q ≠ 11 := by
        rintro rfl
        have h7_in : 7 ∈ (11 ^ 2 + 11 + 1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        have h19_in : 19 ∈ (11 ^ 2 + 11 + 1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        have h7_mem := hq_pf h7_in
        have h19_mem := hq_pf h19_in
        simp only [mem_insert, mem_singleton] at h7_mem h19_mem
        omega
      omega
    -- Step 4: split `M12` into `S_hit` (`r₀ ∣ q² + q + 1`, `card ≤ 2`) and `S_pure` (`{P.p}`-smooth)
    set S_hit := M12.filter (fun q ↦ r₀ ∣ q ^ 2 + q + 1)
    set S_pure := M12.filter (fun q ↦ ¬ (r₀ ∣ q ^ 2 + q + 1))
    have hsplit12 : M12 = S_hit ∪ S_pure := by
      ext q; simp only [S_hit, S_pure, mem_union, mem_filter]; tauto
    have hdisj_hp : Disjoint S_hit S_pure := by
      rw [Finset.disjoint_left]
      intro q h1' h2'
      exact (mem_filter.mp h2').2 (mem_filter.mp h1').2
    have hcard_hit : S_hit.card ≤ 2 := by
      have hsum_le : S_hit.card ≤ ∑ q ∈ S_hit, (σ 1 (q ^ n.factorization q)).factorization r₀ := by
        calc S_hit.card = ∑ _q ∈ S_hit, 1 := by simp
          _ ≤ ∑ q ∈ S_hit, (σ 1 (q ^ n.factorization q)).factorization r₀ := by
                refine Finset.sum_le_sum fun q hq ↦ ?_
                have hq12 := (mem_filter.mp hq).1
                have hqr₀ := (mem_filter.mp hq).2
                rcases mem_filter.mp hq12 with ⟨hqm, hqp, hq2⟩
                have hq_pr := Nat.prime_of_mem_primeFactors hqm
                rw [hrest_eq2 q hqm hqp (by omega), sigma_prime_sq_eq_orc hq_pr]
                exact Nat.Prime.factorization_pos_of_dvd hr₀_pr (by positivity) hqr₀
      have hsub_n : S_hit ⊆ n.primeFactors := fun q hq ↦ (mem_filter.mp (mem_filter.mp hq).1).1
      have hsum_all : ∑ q ∈ S_hit, (σ 1 (q ^ n.factorization q)).factorization r₀ ≤
          ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r₀ :=
        Finset.sum_le_sum_of_subset hsub_n
      have hσ_eq : 2 * n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
        rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
        exact ((Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf).symm
      have hv_all : ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r₀ = 2 := by
        rw [← factorization_prod_apply_orc (fun q hq ↦
          (sigma_prime_pow_pos_orc (Nat.prime_of_mem_primeFactors hq) _).ne'), ← hσ_eq,
          Nat.factorization_mul (by decide : 2 ≠ 0) hn0, add_apply,
          Nat.factorization_eq_zero_of_not_dvd
            (fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega),
          zero_add, hr₀_v2]
      linarith only [hsum_le, hsum_all, hv_all]
    have hShit_le : ∏ q ∈ S_hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤ (307 / 289 : ℝ) ^ 2 := by
      have h1' : ∏ q ∈ S_hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
          ∏ _q ∈ S_hit, (307 / 289 : ℝ) := by
        refine prod_le_prod_nonneg_orc S_hit _ _ (fun _ _ ↦ by positivity) fun q hq ↦ ?_
        have hq17 := hM12_ge17 q (mem_filter.mp hq).1
        have hmono := phi3_div_sq_mono_orc (by decide : 0 < 17) hq17
        linarith [show (((17 : ℕ) : ℝ) ^ 2 + ((17 : ℕ) : ℝ) + 1) / ((17 : ℕ) : ℝ) ^ 2 =
            307 / 289 by norm_num]
      rw [Finset.prod_const] at h1'
      exact le_trans h1' (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 307 / 289) hcard_hit)
    have hSpure_le : ∏ q ∈ S_pure, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) ≤
        (3541 / 3481 : ℝ) * (125 / 122) := by
      refine prod_pure_p_phi3_le_orc P.hp_prime hp12 S_pure fun q hq ↦ ?_
      have hq12 := (mem_filter.mp hq).1
      have hndvd := (mem_filter.mp hq).2
      obtain ⟨hq_pr, hq5, hq2, hq_pf⟩ := one_restrained_M12_support_orc P hodd hperf h1 hq12
      change (q ^ 2 + q + 1).primeFactors ⊆ insert P.p M11 at hq_pf
      rw [hr₀_eq] at hq_pf
      refine ⟨hq_pr, hq5, hq2, fun t ht ↦ ?_⟩
      have ht_mem := hq_pf ht
      simp only [mem_insert, mem_singleton] at ht_mem ⊢
      rcases ht_mem with htp | htr
      · exact htp
      · exfalso
        exact hndvd (htr ▸ Nat.dvd_of_mem_primeFactors ht)
    rw [hr₀_eq, Finset.prod_singleton, hsplit12, Finset.prod_union hdisj_hp] at hab
    have hB_nn : 0 ≤ (3 / 2 : ℝ) * ((P.p : ℝ) / ((P.p : ℝ) - 1)) *
        (((r₀ : ℝ) ^ 2 + (r₀ : ℝ) + 1) / (r₀ : ℝ) ^ 2) := by
      have hp_r : (13 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp13
      have : (0 : ℝ) < (P.p : ℝ) - 1 := by linarith
      positivity
    have hShit_nn : 0 ≤ ∏ q ∈ S_hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have hSpure_nn : 0 ≤ ∏ q ∈ S_pure, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have h12_le :
        (∏ q ∈ S_hit, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
        (∏ q ∈ S_pure, (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (q : ℝ) ^ 2)) ≤
        (307 / 289 : ℝ) ^ 2 * ((3541 / 3481) * (125 / 122)) :=
      mul_le_mul hShit_le hSpure_le hSpure_nn (by norm_num)
    have htotal := mul_le_mul hB_le h12_le (mul_nonneg hShit_nn hSpure_nn) (by norm_num)
    linarith [show (1652 / 1000 : ℝ) * ((307 / 289) ^ 2 * ((3541 / 3481) * (125 / 122))) < 2 by
      norm_num]

/-- **Unconditional All-`α` Master `3`-Adic Structure Theorem for `1`-Restrained OPNs**:
for EVERY `1`-restrained odd perfect number `n` with canonical `P : OddPerfectParams n`
(ALL `α ≥ 1`, letting `e₃ := P.m.factorization 3`):
1. `2 ≤ e₃`, `P.p % 12 = 1`, `13 ≤ P.p`, and `3 ∣ P.u` (so `9 ∣ P.index`);
2. `(σ 1 (P.p ^ P.α)).factorization 3 = (P.α + 1).factorization 3`;
3. `(n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - (P.α + 1).factorization 3`,
   `2 ≤ (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card`, and
   `(P.α + 1).factorization 3 ≤ 2 * e₃ - 2`;
4. exact equivalence `3 ∣ P.v ↔ 9 ∣ P.α + 1`;
5. for every prime `q ≠ 3`, `P.v.factorization q ≤ 1` and `P.s.factorization q = 0 ∨ P.v.factorization q = 0`. -/
theorem one_restrained_three_structure_all_alpha
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    let e₃ := P.m.factorization 3
    2 ≤ e₃ ∧ P.p % 12 = 1 ∧ 13 ≤ P.p ∧
    3 ∣ P.u ∧ 9 ∣ P.index ∧
    (σ 1 (P.p ^ P.α)).factorization 3 = (P.α + 1).factorization 3 ∧
    (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - (P.α + 1).factorization 3 ∧
    2 ≤ (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card ∧
    (P.α + 1).factorization 3 ≤ 2 * e₃ - 2 ∧
    (3 ∣ P.v ↔ 9 ∣ P.α + 1) ∧
    (∀ q : ℕ, q.Prime → q ≠ 3 →
      P.v.factorization q ≤ 1 ∧ (P.s.factorization q = 0 ∨ P.v.factorization q = 0)) := by
  intro e₃
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm_pos := m_pos_orc P
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨hv3_ge4, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  obtain ⟨hp_mem, hp_fact, hq_fact⟩ := params_factorization_orc P
  obtain ⟨hp12, hp13⟩ := one_restrained_p_mod_twelve_eq_one n P hodd hperf h1
  have h3_ne_p : (3 : ℕ) ≠ P.p := by omega
  have hv3_eq : n.factorization 3 = 2 * e₃ := hq_fact 3 h3_ne_p
  have he₃_ge2 : 2 ≤ e₃ := by omega
  have hα_odd : Odd (n.factorization P.p) := by
    rw [hp_fact]; exact Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hcons := one_restrained_three_adic_conservation n P.p hperf hodd hp_mem hα_odd hrest_eq2
  rw [hv3_eq, hp_fact, ite_eq_right (by omega : P.p % 3 ≠ 2), add_zero] at hcons
  -- Exact 3-adic valuation of `σ 1 (P.m ^ 2)` equals `|M₁^(1)|`
  have hv3_σm : (σ 1 (P.m ^ 2)).factorization 3 =
      (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card := by
    rw [sigma_m_sq_prod_orc P, factorization_prod_apply_orc (fun q hq ↦
      (sigma_prime_pow_pos_orc (Nat.prime_of_mem_primeFactors hq) _).ne')]
    have hcongr : ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization 3 =
        ∑ q ∈ P.m.primeFactors, if q % 3 = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      by_cases hq3 : q = 3
      · subst hq3
        rw [factorization_three_sigma_three_pow_orc]
        simp
      · have hq_mem_n : q ∈ n.primeFactors := by
          rw [(omega_and_radical_eq_of_params n P).1]
          exact Finset.mem_insert_of_mem hq
        have hq_ne_p : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq)
        have hvq : P.m.factorization q = 1 := by
          have := hrest_eq2 q hq_mem_n hq_ne_p hq3
          have := hq_fact q hq_ne_p
          omega
        rw [hvq, mul_one, sigma_prime_sq_eq_orc hq_pr, factorization_three_phi3_orc]
    rw [hcongr, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext r
    rw [(omega_and_radical_eq_of_params n P).1]
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hrm, hr1⟩
      exact ⟨Or.inr hrm, fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hrm), hr1⟩
    · rintro ⟨(rfl | hrm), hrp, hr1⟩
      · exact absurd rfl hrp
      · exact ⟨hrm, hr1⟩
  have hv3_σm_su : (σ 1 (P.m ^ 2)).factorization 3 = P.s.factorization 3 + 2 * P.u.factorization 3 := by
    rw [P.hsigma_m, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ P.hp_prime.ne_zero) P.hs_pos.ne')
      (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
      Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) P.hs_pos.ne', add_apply,
      Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      P.hp_prime.factorization, Finsupp.single_eq_of_ne h3_ne_p, mul_zero, zero_add]
  have hv3_σp_sv : (σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3 + 2 * P.v.factorization 3 := by
    rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide : 2 ≠ 0) P.hs_pos.ne')
      (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) P.hs_pos.ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hv3_m : e₃ = P.s.factorization 3 + P.u.factorization 3 + P.v.factorization 3 := by
    change (P.s * P.u * P.v).factorization 3 = _
    rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
  have hv3_σp : (σ 1 (P.p ^ P.α)).factorization 3 = (P.α + 1).factorization 3 := by omega
  have hM11_ge2 := one_restrained_card_M11_ge_two_orc P hodd hperf h1
  have hs3_le1 : P.s.factorization 3 ≤ 1 := squarefree_factorization_le_one_orc P.hs_squarefree Nat.prime_three
  have hu3_ge1 : 1 ≤ P.u.factorization 3 := by omega
  have h3_dvd_u : 3 ∣ P.u := (Nat.prime_three.dvd_iff_one_le_factorization P.hu_pos.ne').mpr hu3_ge1
  have h9_dvd_idx : 9 ∣ P.index := by
    dsimp only [OddPerfectParams.index]
    rcases h3_dvd_u with ⟨k, hk⟩
    exact ⟨P.s * k ^ 2, by rw [hk]; ring⟩
  have h3v_iff : 3 ∣ P.v ↔ 9 ∣ P.α + 1 := by
    have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
    have hα1_ne : P.α + 1 ≠ 0 := by omega
    rw [h9eq, Nat.prime_three.pow_dvd_iff_le_factorization hα1_ne,
      Nat.prime_three.dvd_iff_one_le_factorization P.hv_pos.ne']
    omega
  have hq_other : ∀ q : ℕ, q.Prime → q ≠ 3 →
      P.v.factorization q ≤ 1 ∧ (P.s.factorization q = 0 ∨ P.v.factorization q = 0) := by
    intro q hq hq3
    by_cases hqm : q ∈ P.m.primeFactors
    · have hq_n : q ∈ n.primeFactors := by
        rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hqm
      have hqp : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hqm)
      have hvq_m : P.m.factorization q = 1 := by
        have := hrest_eq2 q hq_n hqp hq3; have := hq_fact q hqp; omega
      have hsum_q : P.s.factorization q + P.u.factorization q + P.v.factorization q = 1 := by
        change (P.s * P.u * P.v).factorization q = 1 at hvq_m
        rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
          Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at hvq_m
        exact hvq_m
      omega
    · have hvq_m : P.m.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦
          hqm ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq, hd⟩)
      change (P.s * P.u * P.v).factorization q = 0 at hvq_m
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply] at hvq_m
      omega
  exact ⟨he₃_ge2, hp12, hp13, h3_dvd_u, h9_dvd_idx, hv3_σp, by omega, hM11_ge2, by omega,
    h3v_iff, hq_other⟩

/-- **Exact `3 ∤ P.v` Master Structure Theorem for `1`-Restrained OPNs with `¬ (9 ∣ P.α + 1)`**
(in particular covering `α = 1, 5, 9, 13, 21, ...`; note `one_restrained_three_structure_all_alpha`
proves the exact equivalence `3 ∣ P.v ↔ 9 ∣ P.α + 1` unconditionally for ALL `α ≥ 1`):
1. `2 ≤ e₃` and `¬ (3 ∣ P.v)`;
2. `Squarefree P.v`, `Nat.Coprime P.s P.v`, `Squarefree (P.s * P.v)`, and `3 ^ (e₃ - 1) ∣ P.u`;
3. `(σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3` and `(σ 1 (P.p ^ P.α)).factorization 3 ≤ 1`;
4. `(3 ∣ P.α + 1 → P.p % 12 = 1 ∧ 3 ∣ P.s)` and `(P.α = 1 → ¬ (9 ∣ P.p + 1))`;
5. `(n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - P.s.factorization 3`,
   and `2 * e₃ + 1 ≤ omega n`. -/
theorem one_restrained_three_not_dvd_v
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (h9 : ¬ (9 ∣ P.α + 1)) :
    let e₃ := P.m.factorization 3
    2 ≤ e₃ ∧ ¬ (3 ∣ P.v) ∧
    Squarefree P.v ∧ Nat.Coprime P.s P.v ∧ Squarefree (P.s * P.v) ∧
    3 ^ (e₃ - 1) ∣ P.u ∧
    (σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3 ∧
    (σ 1 (P.p ^ P.α)).factorization 3 ≤ 1 ∧
    (3 ∣ P.α + 1 → P.p % 12 = 1 ∧ 3 ∣ P.s) ∧
    (P.α = 1 → ¬ (9 ∣ P.p + 1)) ∧
    (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - P.s.factorization 3 ∧
    2 * e₃ + 1 ≤ omega n := by
  intro e₃
  obtain ⟨he₃, hp12, _, _, _, hv3_σp, hM11_eq, _, _, h3v_iff, hq_other⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  have h3_ndvd_v : ¬ (3 ∣ P.v) := fun h ↦ h9 (h3v_iff.mp h)
  have hv3_v0 : P.v.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3_ndvd_v
  have hs3_le1 : P.s.factorization 3 ≤ 1 :=
    squarefree_factorization_le_one_orc P.hs_squarefree Nat.prime_three
  have hv3_σp_sv : (σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3 + 2 * P.v.factorization 3 := by
    rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide : 2 ≠ 0) P.hs_pos.ne')
      (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
      Nat.factorization_mul (by decide : 2 ≠ 0) P.hs_pos.ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hv3_σp_eq_s : (σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3 := by omega
  have hv3_α_eq_s : (P.α + 1).factorization 3 = P.s.factorization 3 := by omega
  have hsf_v : Squarefree P.v := by
    refine squarefree_of_factorization_le_one_orc P.hv_pos.ne' fun q hq ↦ ?_
    by_cases hq3 : q = 3
    · subst hq3; omega
    · exact (hq_other q hq hq3).1
  have hcop_sv : Nat.Coprime P.s P.v := by
    refine coprime_of_factorization_disj_orc P.hs_pos.ne' P.hv_pos.ne' fun q hq ↦ ?_
    by_cases hq3 : q = 3
    · subst hq3; exact Or.inr hv3_v0
    · exact (hq_other q hq hq3).2
  have hsf_sv : Squarefree (P.s * P.v) :=
    (Nat.squarefree_mul hcop_sv).mpr ⟨P.hs_squarefree, hsf_v⟩
  have hu3_ge : e₃ - 1 ≤ P.u.factorization 3 := by
    have hv3_m : e₃ = P.s.factorization 3 + P.u.factorization 3 + P.v.factorization 3 := by
      change (P.s * P.u * P.v).factorization 3 = _
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have h3pow_u : 3 ^ (e₃ - 1) ∣ P.u :=
    (Nat.prime_three.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr hu3_ge
  have h3α : 3 ∣ P.α + 1 → P.p % 12 = 1 ∧ 3 ∣ P.s := by
    intro h3d
    have hα1_ne : P.α + 1 ≠ 0 := by omega
    have h1' : 1 ≤ (P.α + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hα1_ne).mp h3d
    exact ⟨hp12, (Nat.prime_three.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)⟩
  have hα1_9 : P.α = 1 → ¬ (9 ∣ P.p + 1) := by omega
  have hM11_eq' : (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card =
      2 * e₃ - P.s.factorization 3 := by omega
  have homega : 2 * e₃ + 1 ≤ omega n := by
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
    have h3_mem : 3 ∈ n.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
    have hp_mem : P.p ∈ n.primeFactors := (params_factorization_orc P).1
    set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
    have hsub : insert P.p (insert 3 M11) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxm
      · exact hp_mem
      · exact h3_mem
      · exact (mem_filter.mp hxm).1
    have h3_not_M11 : 3 ∉ M11 := fun h ↦ by have := (mem_filter.mp h).2.2; omega
    have hp_not_ins : P.p ∉ insert 3 M11 := by
      simp only [mem_insert]
      rintro (hp3 | hpm)
      · omega
      · exact (mem_filter.mp hpm).2.1 rfl
    have hcard_le : (insert P.p (insert 3 M11)).card ≤ omega n := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_not_ins, Finset.card_insert_of_notMem h3_not_M11] at hcard_le
    omega
  exact ⟨he₃, h3_ndvd_v, hsf_v, hcop_sv, hsf_sv, h3pow_u, hv3_σp_eq_s, by omega, h3α, hα1_9,
    hM11_eq', homega⟩

/-- **Sharp `α = 1` Unconditional `3`-Adic Structure for `1`-Restrained OPNs**:
for EVERY `1`-restrained OPN with `P.α = 1`:
`3 ∤ P.s`, `3 ∤ P.v`, `3 ^ e₃ ∣ P.u`, `¬ (3 ∣ P.p + 1)`, `|M₁^(1)| = 2 * e₃`, and `2 * e₃ + 2 ≤ omega n`. -/
theorem one_restrained_alpha_one_three_structure
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (hα1 : P.α = 1) :
    let e₃ := P.m.factorization 3
    2 ≤ e₃ ∧ P.p % 12 = 1 ∧
    ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ 3 ^ e₃ ∣ P.u ∧ ¬ (3 ∣ P.p + 1) ∧
    (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ ∧
    2 * e₃ + 2 ≤ omega n := by
  intro e₃
  have h9 : ¬ (9 ∣ P.α + 1) := by omega
  obtain ⟨he₃, h3v, _, _, _, _, hv3_σp_s, _, _, _, hM11_eq, _⟩ :=
    one_restrained_three_not_dvd_v n P hodd hperf h1 h9
  obtain ⟨_, hp12, _, _, _, hv3_σp, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  have hv3_2 : (P.α + 1).factorization 3 = 0 := by
    rw [hα1]; exact Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hs3_0 : P.s.factorization 3 = 0 := by omega
  have hv3_0 : P.v.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3v
  have h3_ndvd_s : ¬ (3 ∣ P.s) := fun h ↦ by
    have := (Nat.prime_three.dvd_iff_one_le_factorization P.hs_pos.ne').mp h; omega
  have hu3_eq : P.u.factorization 3 = e₃ := by
    have hv3_m : e₃ = P.s.factorization 3 + P.u.factorization 3 + P.v.factorization 3 := by
      change (P.s * P.u * P.v).factorization 3 = _
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    omega
  have h3pow_u : 3 ^ e₃ ∣ P.u :=
    (Nat.prime_three.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr (by omega)
  have hM11_2e : (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ := by omega
  have homega2 : 2 * e₃ + 2 ≤ omega n := by
    have hn0 : n ≠ 0 := hperf.2.ne'
    have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
    have h3_mem : 3 ∈ n.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
    have hp_mem : P.p ∈ n.primeFactors := (params_factorization_orc P).1
    set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
    have hsub : insert P.p (insert 3 M11) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxm
      · exact hp_mem
      · exact h3_mem
      · exact (mem_filter.mp hxm).1
    have h3_not_M11 : 3 ∉ M11 := fun h ↦ by have := (mem_filter.mp h).2.2; omega
    have hp_not_ins : P.p ∉ insert 3 M11 := by
      simp only [mem_insert]
      rintro (hp3 | hpm)
      · omega
      · exact (mem_filter.mp hpm).2.1 rfl
    have hcard_le : (insert P.p (insert 3 M11)).card ≤ omega n := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hp_not_ins, Finset.card_insert_of_notMem h3_not_M11] at hcard_le
    omega
  exact ⟨he₃, hp12, h3_ndvd_s, h3v, h3pow_u, by omega, hM11_2e, homega2⟩

/-! ### Block 2 — Unconditional Linear `ω`-Pinch & Fixed-`v₃` Finiteness (`F2B-2`) -/

private lemma radical_mul_le_orc (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, radical, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).one_le
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, radical, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact Finset.one_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).one_le
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
      ≤ (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
        classical
        have hu : a.primeFactors ∪ b.primeFactors = a.primeFactors ∪ (b.primeFactors \ a.primeFactors) :=
          (Finset.union_sdiff_self_eq_union).symm
        rw [hu, Finset.prod_union Finset.disjoint_sdiff]
        refine Nat.mul_le_mul_left _ ?_
        exact Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset fun q hq _ ↦
          (Nat.prime_of_mem_primeFactors hq).one_le

private lemma radical_pow_le_orc {a : ℕ} (ha : a ≠ 0) (k : ℕ) : radical (a ^ k) ≤ a := by
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, radical, Nat.primeFactors_one, Finset.prod_empty]
    omega
  unfold radical
  rw [Nat.primeFactors_pow a hk]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (radical_dvd_self ha).1

private lemma radical_prime_pow_eq_orc {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    radical (p ^ k) = p := by
  unfold radical
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton]

/-- Double-counting upper bound on mixed `M₁^(2)` primes in a `1`-restrained OPN:
every `q ∈ M₁^(2)` whose `q² + q + 1` is divisible by at least one `r ∈ M₁^(1)` contributes
at least `1` to `∑ r ∈ M₁^(1), v_r(σ(q²))`, while `v_r(σ(n)) = v_r(n) = 2`. -/
private lemma one_restrained_mixed_card_le_orc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    let M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
    let M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2)
    (M12.filter (fun q ↦ ∃ r ∈ M11, r ∣ q ^ 2 + q + 1)).card ≤ 2 * M11.card := by
  intro M11 M12
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  set M_mix := M12.filter (fun q ↦ ∃ r ∈ M11, r ∣ q ^ 2 + q + 1)
  have h1_le : M_mix.card ≤ ∑ q ∈ M_mix, ∑ r ∈ M11, (σ 1 (q ^ n.factorization q)).factorization r := by
    calc M_mix.card = ∑ _q ∈ M_mix, 1 := by simp
      _ ≤ ∑ q ∈ M_mix, ∑ r ∈ M11, (σ 1 (q ^ n.factorization q)).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq12 := (mem_filter.mp hq).1
        obtain ⟨r, hr11, hr_dvd⟩ := (mem_filter.mp hq).2
        rcases mem_filter.mp hq12 with ⟨hqm, hqp, hq2⟩
        have hq_pr := Nat.prime_of_mem_primeFactors hqm
        have hr_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr11).1
        have hpos_r : 1 ≤ (σ 1 (q ^ n.factorization q)).factorization r := by
          rw [hrest_eq2 q hqm hqp (by omega), sigma_prime_sq_eq_orc hq_pr]
          exact Nat.Prime.factorization_pos_of_dvd hr_pr (by positivity) hr_dvd
        exact le_trans hpos_r
          (Finset.single_le_sum (f := fun r ↦ (σ 1 (q ^ n.factorization q)).factorization r)
            (fun _ _ ↦ Nat.zero_le _) hr11)
  rw [Finset.sum_comm] at h1_le
  have hsub_n : M_mix ⊆ n.primeFactors := fun q hq ↦ (mem_filter.mp (mem_filter.mp hq).1).1
  have hσ_eq : 2 * n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact ((Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf).symm
  have h2_le : ∑ r ∈ M11, ∑ q ∈ M_mix, (σ 1 (q ^ n.factorization q)).factorization r ≤
      ∑ _r ∈ M11, 2 := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rcases mem_filter.mp hr with ⟨hrm, hrp, hr1⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hrm
    have hr_odd := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors hrm)
    have hr_ne2 : ¬ r ∣ 2 := fun hd ↦ by
      have h2 := hr_pr.two_le
      have := Nat.odd_iff.mp hr_odd
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hr_v2 : n.factorization r = 2 := hrest_eq2 r hrm hrp (by omega)
    calc ∑ q ∈ M_mix, (σ 1 (q ^ n.factorization q)).factorization r
        ≤ ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r :=
          Finset.sum_le_sum_of_subset hsub_n
      _ = (2 * n).factorization r := by
          rw [hσ_eq, factorization_prod_apply_orc fun q hq ↦
            (sigma_prime_pow_pos_orc (Nat.prime_of_mem_primeFactors hq) _).ne']
      _ = 2 := by
          rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn0, add_apply,
            Nat.factorization_eq_zero_of_not_dvd hr_ne2, zero_add, hr_v2]
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2_le
  exact le_trans h1_le h2_le

/-- **Unconditional Linear `ω`-Pinch for `1`-Restrained OPNs**:
1. Universal (ALL `α ≥ 1`): `3 * omega n ≤ 8 * P.m.factorization 3 + 4 * P.α + 5`;
2. At `P.α = 1`: `3 * omega n ≤ 8 * e₃ + 9 ∧ omega n ≤ 6 * e₃ + 3`;
3. When `P.p % 3 = 2` (ALL `α ≥ 1`, ZERO `α`-dependence!): `omega n ≤ 6 * e₃ + 2`. -/
theorem one_restrained_omega_pinch_unconditional
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    let e₃ := P.m.factorization 3
    3 * omega n ≤ 8 * e₃ + 4 * P.α + 5 ∧
    (P.α = 1 → 3 * omega n ≤ 8 * e₃ + 9 ∧ omega n ≤ 6 * e₃ + 3) ∧
    (P.p % 3 = 2 → omega n ≤ 6 * e₃ + 2) := by
  intro e₃
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  obtain ⟨hp_mem, hp_fact, hq_fact⟩ := params_factorization_orc P
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3 : n.factorization 3 = 2 * e₃ := hq_fact 3 h3_ne_p
  have h11 := odd_perfect_bigOmega_ge_11_4_minus_n4 n hperf hodd
  have hn4_zero : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hqm ⟨hq3, hq4⟩
    by_cases hqp : q = P.p
    · subst hqp; have := P.hα4; omega
    · have := hrest_eq2 q hqm hqp hq3; omega
  have h3_in_erase : 3 ∈ n.primeFactors.erase P.p := Finset.mem_erase.mpr ⟨h3_ne_p, h3_mem⟩
  set R := (n.primeFactors.erase P.p).erase 3
  have hsum_exact : ∑ q ∈ n.primeFactors, n.factorization q = P.α + 2 * e₃ + 2 * R.card := by
    rw [← Finset.add_sum_erase _ _ hp_mem, hp_fact, ← Finset.add_sum_erase _ _ h3_in_erase, hv3]
    have hR_sum : ∑ q ∈ R, n.factorization q = 2 * R.card := by
      calc ∑ q ∈ R, n.factorization q = ∑ _q ∈ R, 2 := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have h1' := Finset.mem_erase.mp hq
            have h2' := Finset.mem_erase.mp h1'.2
            exact hrest_eq2 q h2'.2 h2'.1 h1'.1
        _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hR_sum]; ring
  have hcard_exact : n.primeFactors.card = R.card + 2 := by
    have h1' : (n.primeFactors.erase P.p).card + 1 = n.primeFactors.card :=
      Finset.card_erase_add_one hp_mem
    have h2' : R.card + 1 = (n.primeFactors.erase P.p).card :=
      Finset.card_erase_add_one h3_in_erase
    omega
  have hpinch : 3 * omega n ≤ 8 * e₃ + 4 * P.α + 5 := by
    unfold omega
    omega
  refine ⟨hpinch, fun hα1 ↦ ⟨by omega, by omega⟩, fun hp32 ↦ ?_⟩
  have hp12 := (one_restrained_p_mod_twelve_eq_one n P hodd hperf h1).1
  omega

/-- **Unconditional Fixed-`v₃` Finiteness for `1`-Restrained OPNs with `α = 1 ∨ p % 3 = 2`**:
explicit Nielsen bound `n < 2 ^ (4 ^ (3 * V + 3))`. -/
theorem one_restrained_bounded_v3_finite_unconditional (V : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧ n.factorization 3 ≤ V ∧
      ∃ P : OddPerfectParams n, P.α = 1 ∨ P.p % 3 = 2}.Finite := by
  refine (Set.finite_Iio (2 ^ (4 ^ (3 * V + 3)))).subset ?_
  rintro n ⟨hodd, hperf, h1, hv3_le, P, hcond⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 :=
    (params_factorization_orc P).2.2 3 h3_ne_p
  have hpinch := one_restrained_omega_pinch_unconditional n P hodd hperf h1
  have homega_le : omega n ≤ 3 * V + 3 := by
    rcases hcond with hα1 | hp32
    · have := (hpinch.2.1 hα1).2; omega
    · have := hpinch.2.2 hp32; omega
  have hnielsen := nielsen_upper_bound n hodd hperf
  have hpow : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (3 * V + 3)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) homega_le)
  exact lt_of_lt_of_le hnielsen hpow

/-- Pure-power *abc* bound at `ε = 1 / 4`: if `q.Prime`, `5 ≤ q`, `q % 3 = 2`,
`q² + q + 1 = p ^ a` with `5 ≤ a`, and `EffectiveABCConjectureStmt K`, then
`(q : ℝ) < K (1 / 4) ^ 8 * 144 ^ 5`. -/
private lemma one_restrained_pure_power_abc_bound_orc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {p q a : ℕ} (hp : p.Prime) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2)
    (ha5 : 5 ≤ a) (heq : q ^ 2 + q + 1 = p ^ a) :
    (q : ℝ) < K (1 / 4) ^ 8 * 144 ^ 5 := by
  obtain ⟨hK_pos, hABC4⟩ := hABC (1 / 4) (by norm_num)
  have hcop : Nat.Coprime 3 ((2 * q + 1) ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hsum : 3 + (2 * q + 1) ^ 2 = 4 * p ^ a := by linarith
  have habc_raw := hABC4 3 ((2 * q + 1) ^ 2) (4 * p ^ a) (by decide) (by positivity) hsum hcop
  set R := radical (3 * (2 * q + 1) ^ 2 * (4 * p ^ a))
  have hR_le : R ≤ 6 * (2 * q + 1) * p := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    have h3 : radical 3 = 3 := by
      unfold radical; rw [Nat.prime_three.primeFactors, Finset.prod_singleton]
    have h2 : radical (2 ^ 2) = 2 := radical_prime_pow_eq_orc Nat.prime_two (by decide)
    have hp_rad : radical (p ^ a) = p := radical_prime_pow_eq_orc hp (by omega)
    calc R = radical (3 * (2 * q + 1) ^ 2 * (2 ^ 2 * p ^ a)) := by rw [← h4]
      _ ≤ radical (3 * (2 * q + 1) ^ 2) * radical (2 ^ 2 * p ^ a) := radical_mul_le_orc _ _
      _ ≤ (radical 3 * radical ((2 * q + 1) ^ 2)) * (radical (2 ^ 2) * radical (p ^ a)) :=
          Nat.mul_le_mul (radical_mul_le_orc _ _) (radical_mul_le_orc _ _)
      _ ≤ (3 * (2 * q + 1)) * (2 * p) := by
          rw [h3, h2, hp_rad]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (radical_pow_le_orc (by omega) 2))
      _ = 6 * (2 * q + 1) * p := by ring
  have hR_sq_lt : (R : ℝ) ^ 2 < 144 * (p : ℝ) ^ (a + 2) := by
    have hnat : R ^ 2 < 144 * p ^ (a + 2) := by
      have h2q1 : (2 * q + 1) ^ 2 < 4 * p ^ a := by omega
      calc R ^ 2 ≤ (6 * (2 * q + 1) * p) ^ 2 := Nat.pow_le_pow_left hR_le 2
        _ = 36 * (2 * q + 1) ^ 2 * p ^ 2 := by ring
        _ < 36 * (4 * p ^ a) * p ^ 2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h2q1 (by decide)) (pow_pos hp.pos 2)
        _ = 144 * p ^ (a + 2) := by rw [pow_add]; ring
    exact_mod_cast hnat
  have h4p_pow4 : ((4 * p ^ a : ℕ) : ℝ) ^ 4 < K (1 / 4) ^ 4 * (R : ℝ) ^ 5 := by
    have hpow := pow_lt_pow_left₀ habc_raw (by positivity) (by decide : 4 ≠ 0)
    have hrpow4 : ((R : ℝ) ^ (1 + 1 / 4 : ℝ)) ^ (4 : ℕ) = (R : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]
      norm_num
    rw [mul_pow, hrpow4] at hpow
    exact hpow
  have h4p_pow8 : ((4 * p ^ a : ℕ) : ℝ) ^ 8 < K (1 / 4) ^ 8 * (144 * (p : ℝ) ^ (a + 2)) ^ 5 := by
    have hsq := pow_lt_pow_left₀ h4p_pow4 (by positivity) (by decide : 2 ≠ 0)
    have hR10 : ((R : ℝ) ^ 5) ^ 2 < (144 * (p : ℝ) ^ (a + 2)) ^ 5 := by
      rw [← pow_mul, show 5 * 2 = 2 * 5 by decide, pow_mul]
      exact pow_lt_pow_left₀ hR_sq_lt (by positivity) (by decide : 5 ≠ 0)
    calc ((4 * p ^ a : ℕ) : ℝ) ^ 8
        = (((4 * p ^ a : ℕ) : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]
      _ < (K (1 / 4) ^ 4 * (R : ℝ) ^ 5) ^ 2 := hsq
      _ = K (1 / 4) ^ 8 * ((R : ℝ) ^ 5) ^ 2 := by rw [mul_pow, ← pow_mul]
      _ < K (1 / 4) ^ 8 * (144 * (p : ℝ) ^ (a + 2)) ^ 5 :=
          mul_lt_mul_of_pos_left hR10 (pow_pos hK_pos 8)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.one_le
  have hpa_lt : (p : ℝ) ^ a < K (1 / 4) ^ 8 * 144 ^ 5 := by
    have h1' : (p : ℝ) ^ (8 * a) < K (1 / 4) ^ 8 * 144 ^ 5 * (p : ℝ) ^ (5 * a + 10) := by
      have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ 8 := by norm_num
      have hcast : ((4 * p ^ a : ℕ) : ℝ) ^ 8 = (4 : ℝ) ^ 8 * (p : ℝ) ^ (8 * a) := by
        push_cast; rw [mul_pow, ← pow_mul, mul_comm a 8]
      have hcast2 : (144 * (p : ℝ) ^ (a + 2)) ^ 5 = 144 ^ 5 * (p : ℝ) ^ (5 * a + 10) := by
        rw [mul_pow, ← pow_mul]; congr 2; ring
      rw [hcast, hcast2] at h4p_pow8
      have hle : (p : ℝ) ^ (8 * a) ≤ (4 : ℝ) ^ 8 * (p : ℝ) ^ (8 * a) :=
        le_mul_of_one_le_left (by positivity) h4ge1
      linarith
    have hsplit : (p : ℝ) ^ (8 * a) = (p : ℝ) ^ (3 * a - 10) * (p : ℝ) ^ (5 * a + 10) := by
      rw [← pow_add, show 3 * a - 10 + (5 * a + 10) = 8 * a by omega]
    rw [hsplit] at h1'
    have h3a : (p : ℝ) ^ (3 * a - 10) < K (1 / 4) ^ 8 * 144 ^ 5 :=
      lt_of_mul_lt_mul_right h1' (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ hp_ge1 (by omega : a ≤ 3 * a - 10)) h3a
  have hq_lt_pa : (q : ℝ) < (p : ℝ) ^ a := by
    have hnat : q < p ^ a := by nlinarith
    exact_mod_cast hnat
  exact lt_trans hq_lt_pa hpa_lt

/-- **All-`α` Linear `ω`-Pinch & Fixed-`v₃` Finiteness under `EffectiveABC` ALONE**:
for every `V : ℕ`, ALL `1`-restrained OPNs (arbitrary `α ≥ 1`) with `n.factorization 3 ≤ V`
have bounded `ω(n)` (completely independent of `α`!) and form a finite set. -/
theorem one_restrained_bounded_v3_all_alpha_finite_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (V : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧ n.factorization 3 ≤ V}.Finite := by
  classical
  set Q₀ : ℕ := Nat.ceil (K (1 / 4) ^ 8 * 144 ^ 5)
  refine (Set.finite_Iio (2 ^ (4 ^ (3 * V + Q₀ + 5)))).subset ?_
  rintro n ⟨hodd, hperf, h1, hv3_le⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  obtain ⟨hp_mem, _, hq_fact⟩ := params_factorization_orc P
  obtain ⟨_, _, _, _, _, _, hM11_eq, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 := hq_fact 3 h3_ne_p
  set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  set M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ q % 3 = 2)
  set M_mix := M12.filter (fun q ↦ ∃ r ∈ M11, r ∣ q ^ 2 + q + 1)
  set M_pure := M12.filter (fun q ↦ ¬ ∃ r ∈ M11, r ∣ q ^ 2 + q + 1)
  have hM11_le : M11.card ≤ V := by omega
  have hMmix_le : M_mix.card ≤ 2 * V := by
    have := one_restrained_mixed_card_le_orc P hodd hperf h1
    change M_mix.card ≤ 2 * M11.card at this
    omega
  -- Split `M_pure` into `a = 1`, `a = 3`, and `5 ≤ a` (bounded by `Q₀`)
  set S1 := M_pure.filter (fun q ↦ q ^ 2 + q + 1 = P.p)
  set S3 := M_pure.filter (fun q ↦ q ^ 2 + q + 1 = P.p ^ 3)
  set S5 := M_pure.filter (fun q ↦ q ^ 2 + q + 1 ≠ P.p ∧ q ^ 2 + q + 1 ≠ P.p ^ 3)
  have hS1_le : S1.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦
      phi3_inj ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm)
  have hS3_le : S3.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦
      phi3_inj ((mem_filter.mp hq₁).2.trans (mem_filter.mp hq₂).2.symm)
  have hS5_sub : S5 ⊆ Finset.range (Q₀ + 1) := by
    intro q hq
    have hq_pure := (mem_filter.mp hq).1
    have hq_ne13 := (mem_filter.mp hq).2
    have hq12 := (mem_filter.mp hq_pure).1
    have hq_nomix := (mem_filter.mp hq_pure).2
    obtain ⟨hq_pr, hq5, hq2, hq_pf⟩ := one_restrained_M12_support_orc P hodd hperf h1 hq12
    change (q ^ 2 + q + 1).primeFactors ⊆ insert P.p M11 at hq_pf
    have hpf_p : (q ^ 2 + q + 1).primeFactors ⊆ {P.p} := by
      intro t ht
      have htm := hq_pf ht
      rcases mem_insert.mp htm with htp | ht11
      · exact mem_singleton.mpr htp
      · exfalso
        exact hq_nomix ⟨t, ht11, Nat.dvd_of_mem_primeFactors ht⟩
    set M := q ^ 2 + q + 1
    set a := M.factorization P.p
    have hM_eq : M = P.p ^ a := by
      have hM0 : M ≠ 0 := by positivity
      have hM_prod : M = ∏ r ∈ M.primeFactors, r ^ M.factorization r := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hM0).symm
      have hprod_eq : ∏ r ∈ ({P.p} : Finset ℕ), r ^ M.factorization r =
          ∏ r ∈ M.primeFactors, r ^ M.factorization r := by
        refine (Finset.prod_subset hpf_p fun r _ hr_not ↦ ?_).symm
        have : M.factorization r = 0 := by
          by_contra hne
          exact hr_not (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
        rw [this, pow_zero]
      rw [hM_prod, ← hprod_eq, Finset.prod_singleton]
    have ha_odd : Odd a := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | hod
      · exfalso
        have hsq : q ^ 2 + q + 1 = (P.p ^ k) ^ 2 := by
          change M = _; rw [hM_eq, hk, ← two_mul, mul_comm 2 k, pow_mul]
        exact phi3_not_sq (by omega : 1 ≤ q) hsq
      · exact hod
    have ha5 : 5 ≤ a := by
      rcases ha_odd with ⟨k, hk⟩
      have hne1 : a ≠ 1 := fun h1' ↦ hq_ne13.1 (by rw [hM_eq, h1', pow_one])
      have hne3 : a ≠ 3 := fun h3' ↦ hq_ne13.2 (by rw [hM_eq, h3'])
      omega
    have hq_lt := one_restrained_pure_power_abc_bound_orc K hABC P.hp_prime hq5 hq2 ha5 hM_eq
    have hq_le_r : (q : ℝ) ≤ (Q₀ : ℝ) := le_trans hq_lt.le (Nat.le_ceil _)
    have hq_le : q ≤ Q₀ := by exact_mod_cast hq_le_r
    exact Finset.mem_range.mpr (by omega)
  have hS5_le : S5.card ≤ Q₀ + 1 := by
    calc S5.card ≤ (Finset.range (Q₀ + 1)).card := Finset.card_le_card hS5_sub
      _ = Q₀ + 1 := Finset.card_range _
  have hMpure_le : M_pure.card ≤ Q₀ + 3 := by
    have hsub : M_pure ⊆ S1 ∪ (S3 ∪ S5) := by
      intro q hq
      simp only [S1, S3, S5, mem_union, mem_filter]
      by_cases h1' : q ^ 2 + q + 1 = P.p
      · exact Or.inl ⟨hq, h1'⟩
      · by_cases h3' : q ^ 2 + q + 1 = P.p ^ 3
        · exact Or.inr (Or.inl ⟨hq, h3'⟩)
        · exact Or.inr (Or.inr ⟨hq, h1', h3'⟩)
    calc M_pure.card ≤ (S1 ∪ (S3 ∪ S5)).card := Finset.card_le_card hsub
      _ ≤ S1.card + (S3 ∪ S5).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S3.card + S5.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Q₀ + 3 := by omega
  have hM12_le : M12.card ≤ 2 * V + Q₀ + 3 := by
    have hsub : M12 ⊆ M_mix ∪ M_pure := by
      intro q hq
      simp only [M_mix, M_pure, mem_union, mem_filter]
      by_cases hex : ∃ r ∈ M11, r ∣ q ^ 2 + q + 1
      · exact Or.inl ⟨hq, hex⟩
      · exact Or.inr ⟨hq, hex⟩
    calc M12.card ≤ (M_mix ∪ M_pure).card := Finset.card_le_card hsub
      _ ≤ M_mix.card + M_pure.card := Finset.card_union_le _ _
      _ ≤ 2 * V + Q₀ + 3 := by omega
  have homega_le : omega n ≤ 3 * V + Q₀ + 5 := by
    have hsub : n.primeFactors ⊆ insert P.p (insert 3 (M11 ∪ M12)) := by
      intro q hq
      simp only [mem_insert, mem_union, M11, M12, mem_filter]
      by_cases hqp : q = P.p
      · exact Or.inl hqp
      · by_cases hq3 : q = 3
        · exact Or.inr (Or.inl hq3)
        · have hq_pr := Nat.prime_of_mem_primeFactors hq
          have hndvd3 : ¬ 3 ∣ q := fun hd ↦
            hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp hd).symm
          have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases hmod with h1' | h2'
          · exact Or.inr (Or.inr (Or.inl ⟨hq, hqp, h1'⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hq, hqp, h2'⟩))
    unfold omega
    calc n.primeFactors.card ≤ (insert P.p (insert 3 (M11 ∪ M12))).card := Finset.card_le_card hsub
      _ ≤ (insert 3 (M11 ∪ M12)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (M11 ∪ M12).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ M11.card + M12.card + 2 := by have := Finset.card_union_le M11 M12; omega
      _ ≤ 3 * V + Q₀ + 5 := by omega
  have hnielsen := nielsen_upper_bound n hodd hperf
  have hpow : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (3 * V + Q₀ + 5)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) homega_le)
  exact lt_of_lt_of_le hnielsen hpow

/-! ### Block 3 — Ochem–Zelinsky Factorial Explosions, Repunit `abc`, Lock B `abc`, & `JRB` `P₁(n)` (`F2B-3`) -/

private lemma prod_fin_succ_eq_factorial_orc (M : ℕ) :
    (∏ j : Fin M, (j.1 + 1)) = Nat.factorial M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm, ← ih]
    simp

private lemma factorial_lower_elem_orc (M : ℕ) :
    (M : ℝ) ^ M ≤ Real.exp (M : ℝ) * (Nat.factorial M : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1)
  have hterm : (M : ℝ) ^ M / (Nat.factorial M : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1), (M : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ (M : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
  have hle : (M : ℝ) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp (M : ℝ) := le_trans hterm hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  exact (div_le_iff₀ hfac_pos).mp hle

private lemma six_pow_mul_factorial_mono_orc {a b : ℕ} (hab : a ≤ b) :
    6 ^ a * Nat.factorial a ≤ 6 ^ b * Nat.factorial b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hab) (Nat.factorial_le hab)

private lemma one_restrained_factorial_lower_core_orc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) :
    let e₃ := P.m.factorization 3
    let M := (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card
    3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 ≤ n := by
  intro e₃ M
  have hm_pos := m_pos_orc P
  set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  set emb := M11.orderEmbOfFin (rfl : M11.card = M)
  have hemb_mem : ∀ j : Fin M, emb j ∈ M11 := fun j ↦ M11.orderEmbOfFin_mem rfl j
  have hemb_props : ∀ j : Fin M, 7 ≤ emb j ∧ emb j % 6 = 1 := by
    intro j
    have hmem := hemb_mem j
    rcases mem_filter.mp hmem with ⟨hrm, _, hr1⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hrm
    have hr_odd := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors hrm)
    have h2 := hr_pr.two_le
    have hmod2 := Nat.odd_iff.mp hr_odd
    exact ⟨by omega, by omega⟩
  have hemb_lb : ∀ k : ℕ, ∀ hk : k < M, 6 * (k + 1) + 1 ≤ emb ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact (hemb_props ⟨0, hk⟩).1
    | succ k ih =>
      intro hk
      have hk' : k < M := by omega
      have hprev := ih hk'
      have hlt : emb ⟨k, hk'⟩ < emb ⟨k + 1, hk⟩ :=
        emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hm1 := (hemb_props ⟨k, hk'⟩).2
      have hm2 := (hemb_props ⟨k + 1, hk⟩).2
      omega
  have hprod_ge : 6 ^ M * Nat.factorial M ≤ ∏ r ∈ M11, r := by
    have h1' : ∏ j : Fin M, (6 * (j.1 + 1)) = 6 ^ M * Nat.factorial M := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_fin_succ_eq_factorial_orc]
    have h2' : ∏ j : Fin M, emb j = ∏ r ∈ M11, r := by
      have hmap : ∏ r ∈ Finset.univ.map emb.toEmbedding, r = ∏ j : Fin M, emb j :=
        Finset.prod_map Finset.univ emb.toEmbedding (fun x ↦ x)
      rw [← hmap]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
      constructor
      · rintro ⟨j, rfl⟩; exact hemb_mem j
      · intro hx
        have hrange : Set.range emb = (M11 : Set ℕ) := M11.range_orderEmbOfFin rfl
        have : x ∈ Set.range emb := hrange.symm ▸ hx
        exact this
    rw [← h1', ← h2']
    exact Finset.prod_le_prod fun j _ ↦ by
      have hlb := hemb_lb j.1 j.2
      rw [Fin.eta] at hlb
      omega
  have hM11_sub_m : M11 ⊆ P.m.primeFactors := by
    intro r hr
    rcases mem_filter.mp hr with ⟨hrm, hrp, _⟩
    rw [(omega_and_radical_eq_of_params n P).1] at hrm
    exact (mem_insert.mp hrm).resolve_left hrp
  have hprod_dvd_m : (∏ r ∈ M11, r) ∣ P.m := by
    have hdvd_rad : (∏ r ∈ M11, r) ∣ radical P.m :=
      Finset.prod_dvd_prod_of_subset M11 P.m.primeFactors (fun r ↦ r) hM11_sub_m
    exact dvd_trans hdvd_rad (radical_dvd_self hm_pos.ne').1
  have h3pow_dvd_m : 3 ^ e₃ ∣ P.m :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hm_pos.ne').mpr le_rfl
  have hcop_3_prod : Nat.Coprime (3 ^ e₃) (∏ r ∈ M11, r) := by
    refine Nat.Coprime.pow_left e₃ (Nat.Coprime.prod_right fun r hr ↦ ?_)
    have hr1 := (mem_filter.mp hr).2.2
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hmul_dvd : 3 ^ e₃ * (∏ r ∈ M11, r) ∣ P.m :=
    hcop_3_prod.mul_dvd_of_dvd_of_dvd h3pow_dvd_m hprod_dvd_m
  have hm_ge : 3 ^ e₃ * (6 ^ M * Nat.factorial M) ≤ P.m :=
    le_trans (Nat.mul_le_mul_left _ hprod_ge) (Nat.le_of_dvd hm_pos hmul_dvd)
  have hsq_le : 3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 ≤ P.m ^ 2 := by
    have hpow := Nat.pow_le_pow_left hm_ge 2
    rw [mul_pow, ← pow_mul, mul_comm e₃ 2] at hpow
    exact hpow
  have hpα_ge1 : 1 ≤ P.p ^ P.α := Nat.one_le_pow _ _ P.hp_prime.pos
  calc 3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2
      ≤ P.m ^ 2 := hsq_le
    _ = 1 * P.m ^ 2 := (one_mul _).symm
    _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hpα_ge1
    _ = n := P.hn_eq.symm

/-- **Unconditional Factorial Lower Bound & Ochem–Zelinsky Explosion (`F2B-3(1)`, Oracle-1 Fixed)**:
1. For EVERY `1`-restrained OPN (ALL `α ≥ 1`), letting `e₃ := P.m.factorization 3` and
   `M := 2 * e₃ - (P.α + 1).factorization 3`, `3 ^ (2 * e₃) * (6 ^ M * M!) ^ 2 ≤ n`
   (and when `¬ (9 ∣ P.α + 1)`, `3 ^ (2 * e₃) * (6 ^ (2 * e₃ - 1) * (2 * e₃ - 1)!) ^ 2 ≤ n`);
2. Under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`), using `n ≥ 3 ^ (2 * e₃) * (m') ^ 2`:
   - `(10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ)` unconditionally for ALL `α ≥ 1`;
   - `¬ (9 ∣ P.α + 1) → 23 * 10 ^ 9 + 1 ≤ omega n`;
   - if `P.α = 1` and `P.p ∣ σ 1 (3 ^ (2 * e₃))`, then `(P.p : ℝ) ^ 45 < (n : ℝ)`. -/
theorem one_restrained_factorial_lower_and_ochem_zelinsky
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    let e₃ := P.m.factorization 3
    let M := 2 * e₃ - (P.α + 1).factorization 3
    3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 ≤ n ∧
    (¬ (9 ∣ P.α + 1) → 3 ^ (2 * e₃) * (6 ^ (2 * e₃ - 1) * Nat.factorial (2 * e₃ - 1)) ^ 2 ≤ n) ∧
    (23 * 10 ^ 9 ≤ n.factorization 3 →
      (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) ∧
      (¬ (9 ∣ P.α + 1) → 23 * 10 ^ 9 + 1 ≤ omega n) ∧
      (P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < (n : ℝ))) := by
  intro e₃ M
  obtain ⟨he₃, hp12, hp13, _, _, _, hM11_eq, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  have hfac_core : 3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 ≤ n := by
    have h := one_restrained_factorial_lower_core_orc P hodd
    dsimp only at h
    rwa [hM11_eq] at h
  have h3_ne_p : (3 : ℕ) ≠ P.p := by omega
  have hv3_eq : n.factorization 3 = 2 * e₃ := (params_factorization_orc P).2.2 3 h3_ne_p
  have hfac_not9 : ¬ (9 ∣ P.α + 1) →
      3 ^ (2 * e₃) * (6 ^ (2 * e₃ - 1) * Nat.factorial (2 * e₃ - 1)) ^ 2 ≤ n := by
    intro h9
    have h9eq : (9 : ℕ) = 3 ^ 2 := by decide
    have hα1_ne : P.α + 1 ≠ 0 := by omega
    have hv3_le1 : (P.α + 1).factorization 3 ≤ 1 := by
      by_contra hgt
      exact h9 (h9eq ▸ (Nat.prime_three.pow_dvd_iff_le_factorization hα1_ne).mpr (by omega))
    have hleM : 2 * e₃ - 1 ≤ M := by omega
    calc 3 ^ (2 * e₃) * (6 ^ (2 * e₃ - 1) * Nat.factorial (2 * e₃ - 1)) ^ 2
        ≤ 3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (six_pow_mul_factorial_mono_orc hleM) 2)
      _ ≤ n := hfac_core
  refine ⟨hfac_core, hfac_not9, fun hoz ↦ ?_⟩
  have h2e₃_oz : 23 * 10 ^ 9 ≤ 2 * e₃ := by omega
  -- Pure-rational Ochem–Zelinsky bound `(10 : ℝ) ^ (503 * 10 ^ 9) < (n : ℝ)` for ALL `α ≥ 1`
  have hn_gt_10 : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) := by
    set t := (P.α + 1).factorization 3
    by_cases ht25 : 25 ≤ t
    · have h3pow : 3 ^ 25 ∣ P.α + 1 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr ht25
      have hα_big : 503 * 10 ^ 9 ≤ P.α := by
        have hle := Nat.le_of_dvd (by omega : 0 < P.α + 1) h3pow
        have h325 : 503 * 10 ^ 9 + 1 ≤ 3 ^ 25 := by norm_num
        exact Nat.le_of_add_le_add_right (le_trans h325 hle)
      have h1' : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (13 : ℝ) ^ (503 * 10 ^ 9 : ℕ) :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
      have h2' : (13 : ℝ) ^ (503 * 10 ^ 9 : ℕ) ≤ (P.p : ℝ) ^ P.α := by
        have hp13_r : (13 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp13
        exact le_trans (pow_le_pow_left₀ (by norm_num) hp13_r _)
          (pow_le_pow_right₀ (by linarith) hα_big)
      have h3' : (P.p : ℝ) ^ P.α ≤ (n : ℝ) := by
        have hnat : P.p ^ P.α ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact Nat.le_mul_of_pos_right _ (pow_pos (m_pos_orc P) 2)
        exact_mod_cast hnat
      exact lt_of_lt_of_le h1' (le_trans h2' h3')
    · have hM_lb : 23 * 10 ^ 9 - 24 ≤ M := by omega
      have hM_pos : 0 < M := by omega
      have he_lt : Real.exp 1 < 27182818286 / 10 ^ 10 :=
        lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
      have hbase_gt : (507 * 10 ^ 8 : ℝ) < (6 * (M : ℝ)) / Real.exp 1 := by
        rw [lt_div_iff₀ (Real.exp_pos 1)]
        have hMr : ((23 * 10 ^ 9 - 24 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lb
        have hcalc : (507 * 10 ^ 8 : ℝ) * (27182818286 / 10 ^ 10) <
            6 * ((23 * 10 ^ 9 - 24 : ℕ) : ℝ) := by norm_num
        have hmul := mul_lt_mul_of_pos_left he_lt (by positivity : (0 : ℝ) < 507 * 10 ^ 8)
        exact lt_trans hmul (lt_of_lt_of_le hcalc (mul_le_mul_of_nonneg_left hMr (by norm_num)))
      have hbase20 : (10 : ℝ) ^ 214 < ((6 * (M : ℝ)) / Real.exp 1) ^ 20 := by
        have h507_small : (10 : ℝ) ^ 54 < (507 : ℝ) ^ 20 := by norm_num
        have h507 : (10 : ℝ) ^ 214 < (507 * 10 ^ 8 : ℝ) ^ 20 := by
          rw [mul_pow, ← pow_mul, show 8 * 20 = 160 by decide,
            show (214 : ℕ) = 54 + 160 by decide, pow_add]
          exact mul_lt_mul_of_pos_right h507_small (by positivity)
        exact lt_trans h507 (pow_lt_pow_left₀ hbase_gt (by positivity) (by decide))
      have h321 : (10 : ℝ) ^ 10 < (3 : ℝ) ^ 21 := by norm_num
      have hfac_r : (3 : ℝ) ^ (2 * e₃) * ((6 * (M : ℝ)) / Real.exp 1) ^ (2 * M) ≤ (n : ℝ) := by
        have hnat_r : (3 : ℝ) ^ (2 * e₃) * ((6 : ℝ) ^ M * (Nat.factorial M : ℝ)) ^ 2 ≤ (n : ℝ) := by
          exact_mod_cast hfac_core
        have hstirl : ((6 * (M : ℝ)) / Real.exp 1) ^ M ≤ (6 : ℝ) ^ M * (Nat.factorial M : ℝ) := by
          rw [div_pow, mul_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) M)]
          have hexp_eq : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by
            rw [← Real.exp_natCast_mul, mul_one]
          rw [hexp_eq]
          have hfl := factorial_lower_elem_orc M
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) M]
        have hsq := pow_le_pow_left₀ (by positivity) hstirl 2
        rw [← pow_mul, mul_comm M 2] at hsq
        exact le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) hnat_r
      have hpow210 : ((10 : ℝ) ^ (503 * 10 ^ 9 : ℕ)) ^ 210 < (n : ℝ) ^ 210 := by
        have h1' : ((10 : ℝ) ^ (503 * 10 ^ 9 : ℕ)) ^ 210 ≤
            ((10 : ℝ) ^ 10) ^ (10 * (2 * e₃)) * ((10 : ℝ) ^ 214) ^ (21 * M) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) ?_
          omega
        have h2' : ((10 : ℝ) ^ 10) ^ (10 * (2 * e₃)) * ((10 : ℝ) ^ 214) ^ (21 * M) <
            ((3 : ℝ) ^ 21) ^ (10 * (2 * e₃)) * (((6 * (M : ℝ)) / Real.exp 1) ^ 20) ^ (21 * M) :=
          mul_lt_mul'' (pow_lt_pow_left₀ h321 (by positivity) (by omega))
            (pow_lt_pow_left₀ hbase20 (by positivity) (by omega)) (by positivity) (by positivity)
        have h3' : ((3 : ℝ) ^ 21) ^ (10 * (2 * e₃)) *
            (((6 * (M : ℝ)) / Real.exp 1) ^ 20) ^ (21 * M) =
            ((3 : ℝ) ^ (2 * e₃) * ((6 * (M : ℝ)) / Real.exp 1) ^ (2 * M)) ^ 210 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
        have h4' := pow_le_pow_left₀ (by positivity) hfac_r 210
        rw [h3'] at h2'
        exact lt_of_le_of_lt h1' (lt_of_lt_of_le h2' h4')
      exact lt_of_pow_lt_pow_left₀ 210 (Nat.cast_nonneg n) hpow210
  -- Under `¬ (9 ∣ P.α + 1)`: `23 * 10 ^ 9 + 1 ≤ omega n`
  have homega_oz : ¬ (9 ∣ P.α + 1) → 23 * 10 ^ 9 + 1 ≤ omega n := by
    intro h9
    have hω := (one_restrained_three_not_dvd_v n P hodd hperf h1 h9).2.2.2.2.2.2.2.2.2.2.2
    omega
  -- Under `P.α = 1` and `P.p ∣ σ 1 (3 ^ (2 * e₃))`: `(P.p : ℝ) ^ 45 < (n : ℝ)`
  have hp45 : P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < (n : ℝ) := by
    intro hα1 hp_dvd
    have hM_eq : M = 2 * e₃ := by
      have hv2 : (P.α + 1).factorization 3 = 0 := by
        rw [hα1]; exact Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    have hp_lt_3pow : P.p < 3 ^ (2 * e₃ + 1) := by
      have hle := Nat.le_of_dvd (sigma_prime_pow_pos_orc Nat.prime_three (2 * e₃)) hp_dvd
      have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
      omega
    have he_lt : Real.exp 1 < 27182818286 / 10 ^ 10 :=
      lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
    have hbase_gt : (507 * 10 ^ 8 : ℝ) < (6 * (M : ℝ)) / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      have hMr : ((23 * 10 ^ 9 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 23 * 10 ^ 9 ≤ M by omega)
      have hcalc : (507 * 10 ^ 8 : ℝ) * (27182818286 / 10 ^ 10) <
          6 * ((23 * 10 ^ 9 : ℕ) : ℝ) := by norm_num
      have hmul := mul_lt_mul_of_pos_left he_lt (by positivity : (0 : ℝ) < 507 * 10 ^ 8)
      exact lt_trans hmul (lt_of_lt_of_le hcalc (mul_le_mul_of_nonneg_left hMr (by norm_num)))
    have hbase5 : (3 : ℝ) ^ 112 < ((6 * (M : ℝ)) / Real.exp 1) ^ 5 := by
      have h507 : (3 : ℝ) ^ 112 < (507 * 10 ^ 8 : ℝ) ^ 5 := by norm_num
      exact lt_trans h507 (pow_lt_pow_left₀ hbase_gt (by positivity) (by decide))
    have hfac_r : (3 : ℝ) ^ (2 * e₃) * ((6 * (M : ℝ)) / Real.exp 1) ^ (2 * M) ≤ (n : ℝ) := by
      have hnat_r : (3 : ℝ) ^ (2 * e₃) * ((6 : ℝ) ^ M * (Nat.factorial M : ℝ)) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast hfac_core
      have hstirl : ((6 * (M : ℝ)) / Real.exp 1) ^ M ≤ (6 : ℝ) ^ M * (Nat.factorial M : ℝ) := by
        rw [div_pow, mul_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) M)]
        have hexp_eq : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by
          rw [← Real.exp_natCast_mul, mul_one]
        rw [hexp_eq]
        have hfl := factorial_lower_elem_orc M
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) M]
      have hsq := pow_le_pow_left₀ (by positivity) hstirl 2
      rw [← pow_mul, mul_comm M 2] at hsq
      exact le_trans (mul_le_mul_of_nonneg_left hsq (by positivity)) hnat_r
    have hpow5 : ((P.p : ℝ) ^ 45) ^ 5 < (n : ℝ) ^ 5 := by
      have h1' : ((P.p : ℝ) ^ 45) ^ 5 < (3 : ℝ) ^ (450 * e₃ + 225) := by
        have hp_r : (P.p : ℝ) < (3 : ℝ) ^ (2 * e₃ + 1) := by exact_mod_cast hp_lt_3pow
        rw [← pow_mul]
        calc (P.p : ℝ) ^ (45 * 5) < ((3 : ℝ) ^ (2 * e₃ + 1)) ^ (45 * 5) :=
              pow_lt_pow_left₀ hp_r (Nat.cast_nonneg _) (by decide)
          _ = (3 : ℝ) ^ (450 * e₃ + 225) := by rw [← pow_mul]; congr 1; ring
      have h2' : (3 : ℝ) ^ (450 * e₃ + 225) ≤ (3 : ℝ) ^ (10 * e₃) * ((3 : ℝ) ^ 112) ^ (2 * M) := by
        rw [← pow_mul, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) ?_
        omega
      have h3' : (3 : ℝ) ^ (10 * e₃) * ((3 : ℝ) ^ 112) ^ (2 * M) <
          (3 : ℝ) ^ (10 * e₃) * (((6 * (M : ℝ)) / Real.exp 1) ^ 5) ^ (2 * M) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hbase5 (by positivity) (by omega)) (by positivity)
      have h4' : (3 : ℝ) ^ (10 * e₃) * (((6 * (M : ℝ)) / Real.exp 1) ^ 5) ^ (2 * M) =
          ((3 : ℝ) ^ (2 * e₃) * ((6 * (M : ℝ)) / Real.exp 1) ^ (2 * M)) ^ 5 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2 <;> ring
      have h5' := pow_le_pow_left₀ (by positivity) hfac_r 5
      rw [h4'] at h3'
      exact lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h1' h2') h3') h5'
    exact lt_of_pow_lt_pow_left₀ 5 (Nat.cast_nonneg n) hpow5
  exact ⟨hn_gt_10, homega_oz, hp45⟩

/-- **Base-3 Repunit Pinch under `EffectiveABC` ALONE (`F2B-3(2)`)**:
for `1`-restrained OPN with `P.α = 1`, `P.p ∣ σ 1 (3 ^ n.factorization 3)`, `n ≤ (radical n) ^ 2`,
and `8 < n.factorization 3`, `1 + 3 ^ (2 * e₃ + 1) = 4 * P.s * P.v ^ 2 = 2 * P.p + 2`, yielding
`(P.v : ℝ) ^ (1 + ε) < K ε * (3 / 2 : ℝ) ^ (1 + ε) * (2 * (P.p : ℝ) + 2) ^ ε` for every `ε > 0`. -/
theorem one_restrained_repunit_abc_v_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (hα1 : P.α = 1)
    (hp_dvd : P.p ∣ σ 1 (3 ^ n.factorization 3))
    (hrad : n ≤ (radical n) ^ 2) (he8 : 8 < n.factorization 3)
    {ε : ℝ} (hε : 0 < ε) :
    (P.v : ℝ) ^ (1 + ε) < K ε * (3 / 2 : ℝ) ^ (1 + ε) * (2 * (P.p : ℝ) + 2) ^ ε := by
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
  have hpinch := one_restrained_euler_gen_three_rad_ge_sqrt_pinch n P hodd hperf h1 h34 hα1 hp_dvd hrad
  have hσ3_eq : σ 1 (3 ^ n.factorization 3) = P.p := by
    rcases hpinch with h | ⟨h8, _⟩
    · exact h
    · omega
  have hrep : 1 + 2 * P.p = 3 ^ (n.factorization 3 + 1) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (n.factorization 3)
    rw [hσ3_eq] at hgeom
    omega
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hsum : 1 + 3 ^ (n.factorization 3 + 1) = 4 * P.s * P.v ^ 2 := by linarith
  have h2p2_eq : 4 * P.s * P.v ^ 2 = 2 * P.p + 2 := by linarith
  obtain ⟨hK_pos, hABCε⟩ := hABC ε hε
  have habc_raw := hABCε 1 (3 ^ (n.factorization 3 + 1)) (4 * P.s * P.v ^ 2)
    Nat.one_pos (pow_pos (by decide) _) hsum (Nat.coprime_one_left _)
  set R := radical (1 * 3 ^ (n.factorization 3 + 1) * (4 * P.s * P.v ^ 2))
  have hR_le : R ≤ 6 * P.s * P.v := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    have h3 : radical (3 ^ (n.factorization 3 + 1)) = 3 :=
      radical_prime_pow_eq_orc Nat.prime_three (Nat.succ_pos _)
    have h2 : radical (2 ^ 2) = 2 := radical_prime_pow_eq_orc Nat.prime_two (by decide)
    have hs_le : radical P.s ≤ P.s := Nat.le_of_dvd P.hs_pos (radical_dvd_self P.hs_pos.ne').1
    have hv_le : radical (P.v ^ 2) ≤ P.v := radical_pow_le_orc P.hv_pos.ne' 2
    calc R = radical (3 ^ (n.factorization 3 + 1) * ((2 ^ 2 * P.s) * P.v ^ 2)) := by
            dsimp only [R]; rw [one_mul, ← h4]
      _ ≤ radical (3 ^ (n.factorization 3 + 1)) * radical ((2 ^ 2 * P.s) * P.v ^ 2) :=
          radical_mul_le_orc _ _
      _ ≤ 3 * (radical (2 ^ 2 * P.s) * radical (P.v ^ 2)) := by
          rw [h3]; exact Nat.mul_le_mul_left 3 (radical_mul_le_orc _ _)
      _ ≤ 3 * ((radical (2 ^ 2) * radical P.s) * P.v) := by
          exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul (radical_mul_le_orc _ _) hv_le)
      _ ≤ 3 * ((2 * P.s) * P.v) := by
          rw [h2]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right P.v (Nat.mul_le_mul_left 2 hs_le))
      _ = 6 * P.s * P.v := by ring
  have hv_pos : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  have h2p2_r : ((4 * P.s * P.v ^ 2 : ℕ) : ℝ) = 2 * (P.p : ℝ) + 2 := by exact_mod_cast h2p2_eq
  have h2p2_pos : (0 : ℝ) < 2 * (P.p : ℝ) + 2 := by positivity
  have hR_r : (R : ℝ) ≤ (3 / 2 : ℝ) * (2 * (P.p : ℝ) + 2) / (P.v : ℝ) := by
    have h1' : (R : ℝ) ≤ 6 * (P.s : ℝ) * (P.v : ℝ) := by exact_mod_cast hR_le
    have h2' : 6 * (P.s : ℝ) * (P.v : ℝ) = (3 / 2 : ℝ) * (2 * (P.p : ℝ) + 2) / (P.v : ℝ) := by
      have h4sv : 4 * (P.s : ℝ) * (P.v : ℝ) ^ 2 = 2 * (P.p : ℝ) + 2 := by
        simpa [Nat.cast_mul, Nat.cast_pow] using h2p2_r
      rw [← h4sv]
      field_simp [hv_pos.ne']
      ring
    linarith
  have h1e_pos : (0 : ℝ) < 1 + ε := by linarith
  have hlt1 : 2 * (P.p : ℝ) + 2 <
      K ε * ((3 / 2 : ℝ) * (2 * (P.p : ℝ) + 2) / (P.v : ℝ)) ^ (1 + ε) := by
    rw [h2p2_r] at habc_raw
    have hrpow_le : (R : ℝ) ^ (1 + ε) ≤ ((3 / 2 : ℝ) * (2 * (P.p : ℝ) + 2) / (P.v : ℝ)) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg R) hR_r h1e_pos.le
    exact lt_of_lt_of_le habc_raw (mul_le_mul_of_nonneg_left hrpow_le hK_pos.le)
  rw [Real.div_rpow (by positivity) hv_pos.le,
    Real.mul_rpow (by norm_num) h2p2_pos.le,
    Real.rpow_add h2p2_pos, Real.rpow_one] at hlt1
  have hmul_v := mul_lt_mul_of_pos_right hlt1 (Real.rpow_pos_of_pos hv_pos (1 + ε))
  have hv_ne : (P.v : ℝ) ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hv_pos (1 + ε)).ne'
  have hrhs_eq :
      K ε * ((3 / 2 : ℝ) ^ (1 + ε) * ((2 * (P.p : ℝ) + 2) * (2 * (P.p : ℝ) + 2) ^ ε) /
        (P.v : ℝ) ^ (1 + ε)) * (P.v : ℝ) ^ (1 + ε) =
      (2 * (P.p : ℝ) + 2) * (K ε * (3 / 2 : ℝ) ^ (1 + ε) * (2 * (P.p : ℝ) + 2) ^ ε) := by
    field_simp [hv_ne]
  rw [hrhs_eq] at hmul_v
  exact lt_of_mul_lt_mul_left hmul_v h2p2_pos.le

/-- **Lock B `1`-Restrained Coupling (`F2B-3(3)`)**:
for `1`-restrained Lock B (`5 ≤ P.α ∧ P.m < P.p ^ P.α`), `P.α = 5 → P.p % 12 = 1` unconditionally,
and under `EffectiveABC` (ALL `α ≥ 5`, even when `9 ∣ P.α + 1`!):
`(3 : ℝ) ^ (97 * (e₃ - 1)) < 2 ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)`. -/
theorem one_restrained_lock_b_abc_bound
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    (P.α = 5 → P.p % 12 = 1) ∧
    (3 : ℝ) ^ (97 * (P.m.factorization 3 - 1)) <
      (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
  obtain ⟨he₃, hp12, _, _, _, _, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  refine ⟨fun _ ↦ hp12, ?_⟩
  set e₃ := P.m.factorization 3
  set a := P.s.factorization 3
  set b := P.u.factorization 3
  set c := P.v.factorization 3
  have he₃_sum : e₃ = a + b + c := by
    change (P.s * P.u * P.v).factorization 3 = _
    rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
      Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
  -- `P.u < 2 * P.v` from `P.m < P.p ^ P.α < σ(P.p ^ P.α) = 2 * P.s * P.v ^ 2`
  have hu_lt_2v : P.u < 2 * P.v := by
    have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
      rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
      have hpos : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, mem_range.mpr (by omega)⟩
      omega
    rw [P.hsigma_p] at hσ_gt
    have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
      have hm_eq : (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
      have hr_eq : (P.s * P.v) * (2 * P.v) = 2 * P.s * P.v ^ 2 := by ring
      rw [hm_eq, hr_eq]
      exact lt_trans hm_lt hσ_gt
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h3b_le : 3 ^ b ≤ P.u :=
    Nat.le_of_dvd P.hu_pos ((Nat.prime_three.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr le_rfl)
  obtain ⟨hK_pos, hABC96⟩ := hABC (1 / 96) (by norm_num)
  by_cases hac0 : a + c = 0
  · -- Case `a + c = 0`: direct from `euler_eq_v_upper_of_effective_abc_96`
    have h3e_lt : (3 : ℝ) ^ (e₃ - 1) < 4 * (P.v : ℝ) := by
      have hnat : 3 ^ (e₃ - 1) < 4 * P.v := by
        have hle : 3 ^ (e₃ - 1) ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact_mod_cast hnat
    have h4v := euler_eq_v_upper_of_effective_abc_96 K hABC P hα5
    have h1' : (3 : ℝ) ^ (97 * (e₃ - 1)) < (4 * (P.v : ℝ)) ^ 97 := by
      rw [mul_comm 97 (e₃ - 1), pow_mul]
      exact pow_lt_pow_left₀ h3e_lt (by positivity) (by decide)
    have h2' : K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) ≤
        (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
      have hpos : 0 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
        have : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
        positivity
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 97 by norm_num]
    linarith
  · -- Case `1 ≤ a + c`: save `3 ^ (a + c - 1)` directly inside `rad(P.s * P.v)`!
    have hac_pos : 1 ≤ a + c := by omega
    set M := P.s * P.v
    have hM_pos : 0 < M := Nat.mul_pos P.hs_pos P.hv_pos
    have hv3_M : M.factorization 3 = a + c := by
      rw [Nat.factorization_mul P.hs_pos.ne' P.hv_pos.ne', add_apply]
    have h3_in_M : 3 ∈ M.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hM_pos.ne').mpr
        ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hM_pos.ne').mpr (by omega)⟩
    have hrad_save : 3 ^ (a + c - 1) * radical M ≤ M := by
      refine Nat.le_of_dvd hM_pos ?_
      unfold radical
      rw [← Finset.mul_prod_erase M.primeFactors (fun q ↦ q) h3_in_M]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization,
        ← Finset.mul_prod_erase M.primeFactors (fun q ↦ q ^ M.factorization q) h3_in_M, hv3_M,
        ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hac_pos]
      refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_)
      have hq_in : q ∈ M.primeFactors := Finset.mem_of_mem_erase hq
      have hne : M.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hq_in
      exact dvd_pow_self q hne
    have hrad_sv2 : radical (P.s * P.v ^ 2) = radical M := by
      unfold radical
      congr 1
      rw [Nat.primeFactors_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'),
        Nat.primeFactors_pow P.v (by decide), Nat.primeFactors_mul P.hs_pos.ne' P.hv_pos.ne']
    obtain ⟨heq_abc, hcop_abc⟩ := euler_abc_equation n P
    have hp_sub4 : ∃ k : ℕ, 1 ≤ k ∧ P.p - 1 = 4 * k := by
      have hp4 := P.hp4; have hp2 := P.hp_prime.two_le
      exact ⟨(P.p - 1) / 4, by omega, by omega⟩
    obtain ⟨k, hk1, hpk⟩ := hp_sub4
    set R := radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1))
    have hR_le : R ≤ 2 * k * radical M * P.p := by
      have h23 : (8 : ℕ) = 2 ^ 3 := by decide
      have h2r : radical (2 ^ 3) = 2 := radical_prime_pow_eq_orc Nat.prime_two (by decide)
      have hpr : radical (P.p ^ (P.α + 1)) = P.p :=
        radical_prime_pow_eq_orc P.hp_prime (Nat.succ_pos _)
      have hkr : radical k ≤ k := Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1
      have hprod_eq : 1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1) =
          (2 ^ 3 * k) * ((P.s * P.v ^ 2) * P.p ^ (P.α + 1)) := by
        rw [hpk, ← h23]; ring
      calc R = radical ((2 ^ 3 * k) * ((P.s * P.v ^ 2) * P.p ^ (P.α + 1))) := by rw [← hprod_eq]
        _ ≤ radical (2 ^ 3 * k) * radical ((P.s * P.v ^ 2) * P.p ^ (P.α + 1)) :=
            radical_mul_le_orc _ _
        _ ≤ (radical (2 ^ 3) * radical k) * (radical (P.s * P.v ^ 2) * radical (P.p ^ (P.α + 1))) :=
            Nat.mul_le_mul (radical_mul_le_orc _ _) (radical_mul_le_orc _ _)
        _ = (2 * radical k) * (radical M * P.p) := by rw [h2r, hrad_sv2, hpr]
        _ ≤ (2 * k) * (radical M * P.p) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkr)
        _ = 2 * k * radical M * P.p := by ring
    have hmul_R_lt : 4 * 3 ^ (a + c - 1) * P.v * R < P.p ^ (P.α + 2) := by
      calc 4 * 3 ^ (a + c - 1) * P.v * R
          ≤ 4 * 3 ^ (a + c - 1) * P.v * (2 * k * radical M * P.p) :=
            Nat.mul_le_mul_left _ hR_le
        _ = 2 * (4 * k) * (3 ^ (a + c - 1) * radical M) * P.v * P.p := by ring
        _ ≤ 2 * (4 * k) * M * P.v * P.p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrad_save))
        _ = (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p := by rw [← hpk]; dsimp only [M]; ring
        _ < P.p ^ (P.α + 1) * P.p :=
            Nat.mul_lt_mul_of_pos_right (by omega) P.hp_prime.pos
        _ = P.p ^ (P.α + 2) := (pow_succ _ _).symm
    have hB_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 := by
      have hp1 : 0 < P.p - 1 := by have := P.hp_prime.two_le; omega
      have hs := P.hs_pos; have hv := P.hv_pos
      positivity
    have habc_raw := hABC96 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
      Nat.one_pos hB_pos heq_abc hcop_abc
    have hpow96 : ((P.p ^ (P.α + 1) : ℕ) : ℝ) ^ 96 < K (1 / 96) ^ 96 * (R : ℝ) ^ 97 := by
      have hpow := pow_lt_pow_left₀ habc_raw (by positivity) (by decide : 96 ≠ 0)
      have hrpow : ((R : ℝ) ^ (1 + 1 / 96 : ℝ)) ^ (96 : ℕ) = (R : ℝ) ^ (97 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]
        norm_num
      rw [mul_pow, hrpow] at hpow
      exact hpow
    set F : ℕ := 4 * 3 ^ (a + c - 1) * P.v
    have hF_pos : (0 : ℝ) < (F : ℝ) := by
      have : 0 < F := by dsimp only [F]; have := P.hv_pos; positivity
      exact Nat.cast_pos.mpr this
    have hF_R_lt : (F : ℝ) * (R : ℝ) < (P.p : ℝ) ^ (P.α + 2) := by
      exact_mod_cast hmul_R_lt
    have hF97_lt : (F : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
      have h1' : (F : ℝ) ^ 97 * (P.p : ℝ) ^ (96 * (P.α + 1)) <
          K (1 / 96) ^ 96 * ((F : ℝ) * (R : ℝ)) ^ 97 := by
        have hmul := mul_lt_mul_of_pos_left hpow96 (pow_pos hF_pos 97)
        have hl : (F : ℝ) ^ 97 * ((P.p ^ (P.α + 1) : ℕ) : ℝ) ^ 96 =
            (F : ℝ) ^ 97 * (P.p : ℝ) ^ (96 * (P.α + 1)) := by
          push_cast; rw [← pow_mul, mul_comm (P.α + 1) 96]
        have hr : (F : ℝ) ^ 97 * (K (1 / 96) ^ 96 * (R : ℝ) ^ 97) =
            K (1 / 96) ^ 96 * ((F : ℝ) * (R : ℝ)) ^ 97 := by rw [mul_pow]; ring
        rwa [hl, hr] at hmul
      have h2' : K (1 / 96) ^ 96 * ((F : ℝ) * (R : ℝ)) ^ 97 <
          K (1 / 96) ^ 96 * (P.p : ℝ) ^ (97 * (P.α + 2)) := by
        have h97 := pow_lt_pow_left₀ hF_R_lt (by positivity) (by decide : 97 ≠ 0)
        rw [← pow_mul, mul_comm (P.α + 2) 97] at h97
        exact mul_lt_mul_of_pos_left h97 (pow_pos hK_pos 96)
      have h3' := lt_trans h1' h2'
      have hsplit : (P.p : ℝ) ^ (97 * (P.α + 2)) =
          (P.p : ℝ) ^ (P.α + 98) * (P.p : ℝ) ^ (96 * (P.α + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hsplit, ← mul_assoc] at h3'
      have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      exact lt_of_mul_lt_mul_right h3' (by positivity)
    have h3e_lt_F : (3 : ℝ) ^ (e₃ - 1) < (F : ℝ) := by
      have hnat : 3 ^ (e₃ - 1) < F := by
        have hexp : e₃ - 1 = b + (a + c - 1) := by omega
        calc 3 ^ (e₃ - 1) = 3 ^ b * 3 ^ (a + c - 1) := by rw [hexp, pow_add]
          _ < (2 * P.v) * 3 ^ (a + c - 1) :=
              Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt h3b_le hu_lt_2v) (pow_pos (by decide) _)
          _ ≤ 4 * 3 ^ (a + c - 1) * P.v := by
              have hmul24 : 2 * (P.v * 3 ^ (a + c - 1)) ≤ 4 * (P.v * 3 ^ (a + c - 1)) :=
                Nat.mul_le_mul_right _ (by decide)
              linarith
      exact_mod_cast hnat
    have h397 : (3 : ℝ) ^ (97 * (e₃ - 1)) < (F : ℝ) ^ 97 := by
      rw [mul_comm 97 (e₃ - 1), pow_mul]
      exact pow_lt_pow_left₀ h3e_lt_F (by positivity) (by decide)
    have hle_rhs : K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) ≤
        (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by
      have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have hpos : 0 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98) := by positivity
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 97 by norm_num]
    linarith

private lemma nthLargestPrimeFactor_one_mem_orc {n : ℕ} (hne : n.primeFactors.Nonempty) :
    nthLargestPrimeFactor n 1 ∈ n.primeFactors := by
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil =>
    obtain ⟨q, hq⟩ := hne
    have hmem : q ∈ n.primeFactors.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hq
    rw [hL] at hmem
    exact absurd hmem List.not_mem_nil
  | cons a t =>
    simp only [List.getD_cons_zero]
    exact (Finset.mem_sort (· ≥ ·)).mp (hL ▸ List.mem_cons_self)

/-- **Universal `P₁(n) ≤ A * n ^ δ` for ALL `1`-Restrained `α = 1` OPNs under `JRB` (`F2B-3(4)`,
Oracle-1 Fixed with explicit `Poly r = 0` disjunction!)**: -/
theorem one_restrained_alpha_one_P1_subpoly_of_jrb
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨Rmax, Poly, A₁, hPoly_ne, hA₁_pos, hJ_all⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ δ hδ
  set K₀ : ℕ := max 1 (Nat.ceil (1 / δ))
  have hK₀_pos : 1 ≤ K₀ := le_max_left _ _
  have hK₀_inv : (1 : ℝ) / (K₀ : ℝ) ≤ δ := by
    have hle : 1 / δ ≤ (K₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have hK_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hK_pos]
    have := (div_le_iff₀ hδ).mp hle
    linarith
  set E₀ : ℕ := 3 ^ K₀
  set N₀ : ℕ := 2 ^ (4 ^ (6 * E₀ + 3))
  set A : ℝ := max (max A₁ 1) (N₀ : ℝ)
  have hA_ge_A₁ : A₁ ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA_ge1 : (1 : ℝ) ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA_ge_N₀ : (N₀ : ℝ) ≤ A := le_max_right _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n hodd hperf h1 P hα1 ↦ ?_⟩
  have hJ_n := hJ_all n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq
  rcases hJ_n with ⟨hidx_sub, he1_sub⟩ | hpoly
  · left
    have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1
    obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
    obtain ⟨hp_mem, _, hq_fact⟩ := params_factorization_orc P
    -- Find an Euler generator `q₀ ∈ P.m.primeFactors`
    have hp_dvd_σm : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [← sigma_m_sq_prod_orc P, P.hsigma_m, hα1, pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_right P.p P.s) _
    obtain ⟨q₀, hq₀_m, hp_dvd_q₀⟩ :=
      prime_dvd_finset_prod_orc P.m.primeFactors _ P.hp_prime hp_dvd_σm
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
    have hnδ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1 hδ.le
    by_cases hq₀3 : q₀ = 3
    · subst hq₀3
      set P1 := nthLargestPrimeFactor n 1
      have hP1_mem : P1 ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_orc ⟨P.p, hp_mem⟩
      have hP1_pr : P1.Prime := Nat.prime_of_mem_primeFactors hP1_mem
      have hp_le_P1 : P.p ≤ P1 := le_nthLargestPrimeFactor_one_of_mem hp_mem
      by_cases hP1_eq_p : P1 = P.p
      · -- Subcase `P1 = P.p` with `q₀ = 3`
        set e₃ := P.m.factorization 3
        obtain ⟨he₃_ge2, _, _, _, _, _, hM11_eq, _⟩ :=
          one_restrained_alpha_one_three_structure n P hodd hperf h1 hα1
        by_cases he_big : E₀ ≤ e₃
        · -- Large `e₃ ≥ 3 ^ K₀`: `(P.p : ℝ) ^ K₀ ≤ (n : ℝ) ⇒ P1 ≤ n ^ δ ≤ A * n ^ δ`
          have hp_lt_3pow : P.p < 3 ^ (2 * e₃ + 1) := by
            have hle := Nat.le_of_dvd (sigma_prime_pow_pos_orc Nat.prime_three (2 * e₃)) hp_dvd_q₀
            have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
            omega
          have hfac := one_restrained_factorial_lower_core_orc P hodd
          dsimp only at hfac
          rw [hM11_eq] at hfac
          have hfac_le_n : ((6 : ℝ) ^ (2 * e₃) * (Nat.factorial (2 * e₃) : ℝ)) ^ 2 ≤ (n : ℝ) := by
            have hnat : (6 ^ (2 * e₃) * Nat.factorial (2 * e₃)) ^ 2 ≤ n :=
              le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)) hfac
            exact_mod_cast hnat
          have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4e_le : (4 * (e₃ : ℝ)) ^ (4 * e₃) ≤ (n : ℝ) := by
            have hstep : (4 * (e₃ : ℝ)) ^ (2 * e₃) ≤ (6 : ℝ) ^ (2 * e₃) * (Nat.factorial (2 * e₃) : ℝ) := by
              have hfl := factorial_lower_elem_orc (2 * e₃)
              have hexp_le : Real.exp ((2 * e₃ : ℕ) : ℝ) ≤ (3 : ℝ) ^ (2 * e₃) := by
                rw [← mul_one ((2 * e₃ : ℕ) : ℝ), Real.exp_natCast_mul]
                exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp_lt3.le _
              have h1' : ((2 * e₃ : ℕ) : ℝ) ^ (2 * e₃) ≤ (3 : ℝ) ^ (2 * e₃) * (Nat.factorial (2 * e₃) : ℝ) :=
                le_trans hfl (mul_le_mul_of_nonneg_right hexp_le (by positivity))
              have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * e₃))
              have hl : (2 : ℝ) ^ (2 * e₃) * ((2 * e₃ : ℕ) : ℝ) ^ (2 * e₃) = (4 * (e₃ : ℝ)) ^ (2 * e₃) := by
                rw [← mul_pow]; congr 1; push_cast; ring
              have hr : (2 : ℝ) ^ (2 * e₃) * ((3 : ℝ) ^ (2 * e₃) * (Nat.factorial (2 * e₃) : ℝ)) =
                  (6 : ℝ) ^ (2 * e₃) * (Nat.factorial (2 * e₃) : ℝ) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
              rwa [hl, hr] at h2'
            have hsq := pow_le_pow_left₀ (by positivity) hstep 2
            rw [← pow_mul, show 2 * e₃ * 2 = 4 * e₃ by ring] at hsq
            exact le_trans hsq hfac_le_n
          have hpK_le_n : (P.p : ℝ) ^ K₀ ≤ (n : ℝ) := by
            have h3K_le : (3 : ℝ) ^ K₀ ≤ 4 * (e₃ : ℝ) := by
              have hnat : 3 ^ K₀ ≤ 4 * e₃ := by dsimp only [E₀] at he_big; omega
              exact_mod_cast hnat
            have h1' : (P.p : ℝ) ^ K₀ ≤ (3 : ℝ) ^ (3 * K₀ * e₃) := by
              have hnat : P.p ^ K₀ ≤ 3 ^ (3 * K₀ * e₃) := by
                have h21 : 2 * e₃ + 1 ≤ 3 * e₃ := by omega
                calc P.p ^ K₀ ≤ (3 ^ (2 * e₃ + 1)) ^ K₀ := Nat.pow_le_pow_left hp_lt_3pow.le K₀
                  _ ≤ (3 ^ (3 * e₃)) ^ K₀ := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h21) K₀
                  _ = 3 ^ (3 * K₀ * e₃) := by rw [← pow_mul]; congr 1; ring
              exact_mod_cast hnat
            have h2' : (3 : ℝ) ^ (3 * K₀ * e₃) ≤ (4 * (e₃ : ℝ)) ^ (4 * e₃) := by
              have h4e_ge1 : (1 : ℝ) ≤ 4 * (e₃ : ℝ) := by
                have : 1 ≤ 4 * e₃ := by omega
                exact_mod_cast this
              calc (3 : ℝ) ^ (3 * K₀ * e₃) = ((3 : ℝ) ^ K₀) ^ (3 * e₃) := by
                    rw [← pow_mul]; congr 1; ring
                _ ≤ (4 * (e₃ : ℝ)) ^ (3 * e₃) := pow_le_pow_left₀ (by positivity) h3K_le _
                _ ≤ (4 * (e₃ : ℝ)) ^ (4 * e₃) := pow_le_pow_right₀ h4e_ge1 (by omega)
            exact le_trans h1' (le_trans h2' h4e_le)
          have hp_le_nδ : (P.p : ℝ) ≤ (n : ℝ) ^ δ := by
            have hK_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
            have hrp := Real.rpow_le_rpow (by positivity) hpK_le_n (inv_nonneg.mpr hK_pos.le)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
              mul_inv_cancel₀ hK_pos.ne', Real.rpow_one] at hrp
            have hrp2 : (n : ℝ) ^ ((K₀ : ℝ)⁻¹) ≤ (n : ℝ) ^ δ :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by rwa [← one_div])
            exact le_trans hrp hrp2
          rw [hP1_eq_p]
          exact le_trans hp_le_nδ (le_mul_of_one_le_left (by positivity) hA_ge1)
        · -- Small `e₃ < E₀`: Nielsen bound absorbed into `A`
          have homega_le : omega n ≤ 6 * E₀ + 3 := by
            have h := ((one_restrained_omega_pinch_unconditional n P hodd hperf h1).2.1 hα1).2
            omega
          have hn_lt_N₀ : n < N₀ :=
            lt_of_lt_of_le (nielsen_upper_bound n hodd hperf)
              (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) homega_le))
          have hP1_le_n : P1 ≤ n := Nat.le_of_dvd hperf.2 (Nat.dvd_of_mem_primeFactors hP1_mem)
          have hP1_le_A : (P1 : ℝ) ≤ A := le_trans (by exact_mod_cast le_trans hP1_le_n hn_lt_N₀.le) hA_ge_N₀
          exact le_trans hP1_le_A (le_mul_of_one_le_right hA_pos.le hnδ_ge1)
      · -- Subcase `P1 ≠ P.p`: `P1 > P.p > (P.p + 1)/2 = P.s * P.v² ⇒ P1 ∣ P.u ∣ σ(m²)/p`!
        have hp_lt_P1 : P.p < P1 := lt_of_le_of_ne hp_le_P1 (Ne.symm hP1_eq_p)
        have hP1_in_m : P1 ∈ P.m.primeFactors := by
          rw [(omega_and_radical_eq_of_params n P).1] at hP1_mem
          exact (mem_insert.mp hP1_mem).resolve_left hP1_eq_p
        have hP1_dvd_m : P1 ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hP1_in_m
        have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
          have h := P.hsigma_p
          rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
            Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
          exact h
        have hsv2_lt : P.s * P.v ^ 2 < P1 := by
          have hp5 : 5 ≤ P.p := by have := P.hp4; have := P.hp_prime.two_le; omega
          linarith
        have hsv2_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
        have hP1_ndvd_sv2 : ¬ (P1 ∣ P.s * P.v ^ 2) := fun hd ↦ by
          have := Nat.le_of_dvd hsv2_pos hd; omega
        have hP1_ndvd_s : ¬ (P1 ∣ P.s) := fun hd ↦ hP1_ndvd_sv2 (dvd_mul_of_dvd_left hd _)
        have hP1_ndvd_v : ¬ (P1 ∣ P.v) := fun hd ↦
          hP1_ndvd_sv2 (dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _)
        have hP1_dvd_u : P1 ∣ P.u := by
          rcases hP1_pr.dvd_mul.mp hP1_dvd_m with hsu | hv
          · rcases hP1_pr.dvd_mul.mp hsu with hs | hu
            · exact absurd hs hP1_ndvd_s
            · exact hu
          · exact absurd hv hP1_ndvd_v
        have hP1_dvd_idx : P1 ∣ σ 1 (P.m ^ 2) / P.p ^ P.α := by
          have hdiv_eq : σ 1 (P.m ^ 2) / P.p ^ P.α = P.s * P.u ^ 2 := by
            rw [P.hsigma_m, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos P.hp_prime.pos _)]
          rw [hdiv_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hP1_dvd_u (by decide)) P.s
        have hle := hidx_sub P1 hP1_pr hP1_dvd_idx
        exact le_trans hle (mul_le_mul_of_nonneg_right hA_ge_A₁ (by positivity))
    · -- Case `q₀ ≠ 3`: `P.m.factorization q₀ = 1`, directly from `he1_sub`!
      have hq₀_n : q₀ ∈ n.primeFactors := by
        rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hq₀_m
      have hq₀_ne_p : q₀ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq₀_m)
      have hfq₀ : P.m.factorization q₀ = 1 := by
        have := hrest_eq2 q₀ hq₀_n hq₀_ne_p hq₀3
        have := hq_fact q₀ hq₀_ne_p
        omega
      have hle := he1_sub hα1 q₀ hq₀_m hp_dvd_q₀ hfq₀
      exact le_trans hle (mul_le_mul_of_nonneg_right hA_ge_A₁ (by positivity))
  · exact Or.inr hpoly

/-! ### Block 4 (Stretch `F2A-2`) — Pure-Mathlib `(k, V)`-Restrained Finiteness under `JRB` Alone -/

/-- Multivariate nonvanishing on finite grids: every nonzero `P ∈ ℚ[X₀,…,X_{L-1}]` fails to
vanish at some point of `A ^ L` whenever `P.totalDegree < A.card`. -/
private lemma mvPolynomial_exists_ne_zero_on_finset_orc :
    ∀ (L : ℕ) (P : MvPolynomial (Fin L) ℚ) (A : Finset ℚ),
      P ≠ 0 → P.totalDegree < A.card →
      ∃ x : Fin L → ℚ, (∀ i, x i ∈ A) ∧ MvPolynomial.aeval x P ≠ 0 := by
  intro L
  induction L with
  | zero =>
    intro P A hP _
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    have haeval : MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) P = P.coeff 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      have hsupp : P.support ⊆ {0} := by
        intro m _
        rw [mem_singleton]
        ext i
        exact Fin.elim0 i
      have hsum : ∑ d ∈ P.support, (algebraMap ℚ ℚ) (P.coeff d) * ∏ i : Fin 0, (Fin.elim0 i : ℚ) ^ d i =
          ∑ d ∈ ({0} : Finset (Fin 0 →₀ ℕ)),
            (algebraMap ℚ ℚ) (P.coeff d) * ∏ i : Fin 0, (Fin.elim0 i : ℚ) ^ d i := by
        refine Finset.sum_subset hsupp fun m _ hm ↦ ?_
        rw [MvPolynomial.notMem_support_iff.mp hm, _root_.map_zero, zero_mul]
      rw [hsum, Finset.sum_singleton]
      simp
    rw [haeval]
    intro h0
    apply hP
    ext m
    have hm0 : m = 0 := by ext i; exact Fin.elim0 i
    rw [hm0, h0]
    simp
  | succ L ih =>
    intro P A hP hdeg
    set Q : Polynomial (MvPolynomial (Fin L) ℚ) := MvPolynomial.finSuccEquiv ℚ L P
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℚ L).injective (by simpa [Q] using h0))
    set m : ℕ := Q.natDegree
    have hcm_ne : Q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hdeg_le : (Q.coeff m).totalDegree + m ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P m hcm_ne
    have hcm_deg : (Q.coeff m).totalDegree < A.card := by omega
    have hm_lt : m < A.card := by omega
    obtain ⟨s, hsA, hs_ne⟩ := ih (Q.coeff m) A hcm_ne hcm_deg
    have heval_eq_aeval : ∀ (f : MvPolynomial (Fin L) ℚ),
        MvPolynomial.eval s f = MvPolynomial.aeval s f := fun f ↦ by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    set q : Polynomial ℚ := Polynomial.map (MvPolynomial.eval s) Q
    have hqm_ne : q.coeff m ≠ 0 := by
      rw [Polynomial.coeff_map, heval_eq_aeval]
      exact hs_ne
    have hq_ne : q ≠ 0 := fun h0 ↦ hqm_ne (by rw [h0, Polynomial.coeff_zero])
    have hq_deg : q.natDegree ≤ m := Polynomial.natDegree_map_le
    have hex_y : ∃ y ∈ A, q.eval y ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub : A.val ⊆ q.roots := by
        intro y hy
        exact (Polynomial.mem_roots hq_ne).mpr (hno y hy)
      have hcard_le : A.card ≤ Multiset.card q.roots :=
        Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      have hroots_le : Multiset.card q.roots ≤ q.natDegree := Polynomial.card_roots' q
      omega
    obtain ⟨y, hyA, hy_ne⟩ := hex_y
    refine ⟨Fin.cons y s, fun i ↦ Fin.cases hyA hsA i, ?_⟩
    have haeval_cons : MvPolynomial.aeval (Fin.cons y s) P = MvPolynomial.eval (Fin.cons y s) P := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [haeval_cons, MvPolynomial.eval_eq_eval_mv_eval']
    exact hy_ne

/-- Unconditional `(k, V)`-restrained modular support decomposition (`F2A-1`):
for any OPN `n` with `n.factorization 3 ≤ V` and at most `k` non-Euler prime factors of
exponent `≥ 4`, `|M₁^(1)| ≤ V`, `|T| ≤ k + V + 1`, and every `q ∈ M₁^(2)` has
`(q² + q + 1).primeFactors ⊆ T`. -/
private lemma k_restrained_mod3_support_decomp_orc
    {n k V : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hv3 : n.factorization 3 ≤ V)
    (hk : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ k) :
    let Sge2 := n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q)
    let M11 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ n.factorization q = 2 ∧ q % 3 = 1)
    let M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ n.factorization q = 2 ∧ q % 3 = 2)
    let T := (insert P.p (Sge2 ∪ M11)).filter (fun r ↦ r % 3 = 1)
    n.primeFactors ⊆ insert P.p (insert 3 (Sge2 ∪ (M11 ∪ M12))) ∧
    M11.card ≤ V ∧
    T.card ≤ k + V + 1 ∧
    (∀ r ∈ T, r.Prime) ∧
    (∀ q ∈ M12, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ T) := by
  intro Sge2 M11 M12 T
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨_, _, hq_fact⟩ := params_factorization_orc P
  have hcover : n.primeFactors ⊆ insert P.p (insert 3 (Sge2 ∪ (M11 ∪ M12))) := by
    intro q hq
    simp only [mem_insert, mem_union, Sge2, M11, M12, mem_filter]
    by_cases hqp : q = P.p
    · exact Or.inl hqp
    · by_cases hq3 : q = 3
      · exact Or.inr (Or.inl hq3)
      · right; right
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hq_pos : 1 ≤ n.factorization q :=
          (hq_pr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
        have hq_ev : Even (n.factorization q) := ⟨P.m.factorization q, by have := hq_fact q hqp; omega⟩
        by_cases h4 : 4 ≤ n.factorization q
        · exact Or.inl ⟨hq, hq_ev, h4⟩
        · right
          rcases hq_ev with ⟨j, hj⟩
          have hq_v2 : n.factorization q = 2 := by omega
          have hndvd3 : ¬ 3 ∣ q := fun hd ↦
            hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq_pr).mp hd).symm
          have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases hmod with h1 | h2
          · exact Or.inl ⟨hq, hqp, hq_v2, h1⟩
          · exact Or.inr ⟨hq, hqp, hq_v2, h2⟩
  have hM11_le_V : M11.card ≤ V := by
    have hσ_eq : 2 * n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
      rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
      exact ((Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf).symm
    have h1 : M11.card ≤ ∑ q ∈ M11, (σ 1 (q ^ n.factorization q)).factorization 3 := by
      calc M11.card = ∑ _q ∈ M11, 1 := by simp
        _ ≤ ∑ q ∈ M11, (σ 1 (q ^ n.factorization q)).factorization 3 := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases mem_filter.mp hq with ⟨hqm, _, hqv2, hq1⟩
          rw [hqv2, sigma_prime_sq_eq_orc (Nat.prime_of_mem_primeFactors hqm),
            factorization_three_phi3_orc, ite_eq_left hq1]
    have hsub : M11 ⊆ n.primeFactors := fun q hq ↦ (mem_filter.mp hq).1
    have h2 : ∑ q ∈ M11, (σ 1 (q ^ n.factorization q)).factorization 3 ≤
        ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization 3 :=
      Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization 3 =
        n.factorization 3 := by
      rw [← factorization_prod_apply_orc (fun q hq ↦
        (sigma_prime_pow_pos_orc (Nat.prime_of_mem_primeFactors hq) _).ne'), ← hσ_eq,
        Nat.factorization_mul (by decide : 2 ≠ 0) hn0, add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
    omega
  have hT_card : T.card ≤ k + V + 1 := by
    have hSge2_le : Sge2.card ≤ k := hk
    calc T.card ≤ (insert P.p (Sge2 ∪ M11)).card := Finset.card_filter_le _ _
      _ ≤ (Sge2 ∪ M11).card + 1 := Finset.card_insert_le _ _
      _ ≤ Sge2.card + M11.card + 1 := by have := Finset.card_union_le Sge2 M11; omega
      _ ≤ k + V + 1 := by omega
  have hT_pr : ∀ r ∈ T, r.Prime := by
    intro r hr
    have hrm := (mem_filter.mp hr).1
    simp only [mem_insert, mem_union, Sge2, M11, mem_filter] at hrm
    rcases hrm with rfl | ⟨hm, _⟩ | ⟨hm, _⟩
    · exact P.hp_prime
    · exact Nat.prime_of_mem_primeFactors hm
    · exact Nat.prime_of_mem_primeFactors hm
  have hM12_props : ∀ q ∈ M12, q.Prime ∧ 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ T := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqm, _, hqv2, hq2⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqm
    have hq_odd := odd_of_dvd_odd_orc hodd (Nat.dvd_of_mem_primeFactors hqm)
    have hq5 : 5 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
    refine ⟨hq_pr, hq5, hq2, fun r hr ↦ ?_⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hr_ne3 : r ≠ 3 := by
      intro h3
      rw [h3] at hr_dvd
      have := (three_dvd_phi3_iff q).mp hr_dvd
      omega
    have hr1 : r % 3 = 1 := (phi3_prime_factor_mod_three hr_pr hr_dvd).resolve_left hr_ne3
    have hr_odd := odd_of_dvd_odd_orc (phi3_odd q) hr_dvd
    have hr_dvd_2n : r ∣ 2 * n := by
      have hσ : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hqm)
      rw [hqv2, sigma_prime_sq_eq_orc hq_pr]
      exact hr_dvd
    have hr_dvd_n : r ∣ n :=
      (Nat.Coprime.symm (Nat.coprime_two_left.mpr hr_odd)).dvd_of_dvd_mul_left hr_dvd_2n
    have hr_n : r ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hr_pr, hr_dvd_n⟩
    have hr_cov := hcover hr_n
    simp only [mem_insert, mem_union] at hr_cov
    refine mem_filter.mpr ⟨?_, hr1⟩
    simp only [mem_insert, mem_union]
    rcases hr_cov with hrp | hr3 | hrS | hr11 | hr12
    · exact Or.inl hrp
    · exact absurd hr3 hr_ne3
    · exact Or.inr (Or.inl hrS)
    · exact Or.inr (Or.inr hr11)
    · exfalso; have := (mem_filter.mp hr12).2.2.2; omega
  exact ⟨hcover, hM11_le_V, hT_card, hT_pr, hM12_props⟩

private lemma phi3_rat_inj_orc :
    Function.Injective (fun q : ℕ ↦ (3 : ℚ) / (4 * ((q : ℚ) ^ 2 + (q : ℚ) + 1))) := by
  intro q₁ q₂ h
  have h1 : (0 : ℚ) < 4 * ((q₁ : ℚ) ^ 2 + (q₁ : ℚ) + 1) := by positivity
  have h2 : (0 : ℚ) < 4 * ((q₂ : ℚ) ^ 2 + (q₂ : ℚ) + 1) := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne'] at h
  have hq_eq : (q₁ : ℚ) ^ 2 + (q₁ : ℚ) + 1 = (q₂ : ℚ) ^ 2 + (q₂ : ℚ) + 1 := by linarith
  have hnat : q₁ ^ 2 + q₁ + 1 = q₂ ^ 2 + q₂ + 1 := by exact_mod_cast hq_eq
  exact phi3_inj hnat

/-- Core bucket cardinality bound under `JointRadicalBoundStmt` alone (ZERO `Poly = 0` exception):
for every `m₀ ≥ 1`, there exists `B_bucket : ℕ` (depending only on `hJ, m₀`) such that every
bucket `S` of primes/integers `q ≥ 5, q % 3 = 2` whose `q² + q + 1` is supported on `T_j`
(`|T_j| ≤ m₀`, all elements prime and `≤ t_j`) and divisible by `t_j` satisfies `S.card ≤ B_bucket`. -/
private lemma jrb_bucket_card_le_orc
    (hJ : JointRadicalBoundStmt) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ B_bucket : ℕ,
      ∀ (S T_j : Finset ℕ) (t_j : ℕ),
        T_j.card ≤ m₀ → (∀ r ∈ T_j, r.Prime ∧ r ≤ t_j) →
        (∀ q ∈ S, 5 ≤ q ∧ q % 3 = 2 ∧ (q ^ 2 + q + 1).primeFactors ⊆ T_j ∧ t_j ∣ q ^ 2 + q + 1) →
        S.card ≤ B_bucket := by
  classical
  set L : ℕ := 2 * m₀ + 2
  have hL_pos : 0 < L := by omega
  set η : ℝ := 1 / (4 * (L : ℝ))
  have hη_pos : 0 < η := by positivity
  obtain ⟨P_L, C_L, hPL_ne, hCL_pos, hJ_L⟩ := hJ L η hη_pos
  obtain ⟨P_1, C_1, hP1_ne, hC1_pos, hJ_1⟩ := hJ 1 (1 / 4) (by norm_num)
  set D_L : ℕ := P_L.totalDegree
  set D_1 : ℕ := P_1.totalDegree
  set B_1 : ℝ := 6 * (3 : ℝ) ^ L * (2 : ℝ) ^ m₀ * C_L
  have hB1_pos : 0 < B_1 := by positivity
  set B_R : ℝ := (2 : ℝ) ^ m₀ * B_1 ^ ((4 * (m₀ : ℝ)) / 3)
  have hBR_pos : 0 < B_R := by positivity
  set B_Q : ℝ := (18 * C_1 * B_R) ^ 2
  set B_bucket : ℕ := max D_L (D_1 + Nat.ceil B_Q + 1)
  refine ⟨B_bucket, fun S T_j t_j hTj_card hTj_props hS_props ↦ ?_⟩
  by_cases hDL : S.card ≤ D_L
  · exact le_trans hDL (le_max_left _ _)
  · have hDL_lt : D_L < S.card := by omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set q_min := S.min' hS_ne
    have hqmin_mem : q_min ∈ S := Finset.min'_mem S hS_ne
    have hqmin_le : ∀ q ∈ S, q_min ≤ q := fun q hq ↦ Finset.min'_le S q hq
    obtain ⟨hqmin5, _, _, ht_dvd_min⟩ := hS_props q_min hqmin_mem
    have hqmin_pos : (0 : ℝ) < (q_min : ℝ) := by positivity
    set R_j : ℕ := ∏ r ∈ T_j, r
    have hRj_pos : 0 < R_j := Finset.prod_pos fun r hr ↦ (hTj_props r hr).1.pos
    have hRj_le : (R_j : ℝ) ≤ (2 : ℝ) ^ m₀ * (q_min : ℝ) ^ (2 * m₀) := by
      have ht_le_phi : t_j ≤ q_min ^ 2 + q_min + 1 := Nat.le_of_dvd (by positivity) ht_dvd_min
      have ht_le_2sq : t_j ≤ 2 * q_min ^ 2 := by nlinarith
      have hRj_nat : R_j ≤ (2 * q_min ^ 2) ^ m₀ := by
        have ht1 : 1 ≤ 2 * q_min ^ 2 := by nlinarith
        calc R_j = ∏ r ∈ T_j, r := rfl
          _ ≤ ∏ _r ∈ T_j, (2 * q_min ^ 2) :=
              Finset.prod_le_prod fun r hr ↦ le_trans (hTj_props r hr).2 ht_le_2sq
          _ = (2 * q_min ^ 2) ^ T_j.card := Finset.prod_const _
          _ ≤ (2 * q_min ^ 2) ^ m₀ := Nat.pow_le_pow_right ht1 hTj_card
      have hR_r : (R_j : ℝ) ≤ ((2 * q_min ^ 2 : ℕ) : ℝ) ^ m₀ := by exact_mod_cast hRj_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul] using hR_r
    -- Step 1: pick `q : Fin L → ℕ` in `S` avoiding `P_L = 0`
    set f : ℕ → ℚ := fun q ↦ (3 : ℚ) / (4 * ((q : ℚ) ^ 2 + (q : ℚ) + 1))
    set A : Finset ℚ := S.image f
    have hA_card : A.card = S.card := Finset.card_image_of_injective S phi3_rat_inj_orc
    obtain ⟨x, hxA, hx_ne⟩ :=
      mvPolynomial_exists_ne_zero_on_finset_orc L P_L A hPL_ne (by omega)
    have hchoose : ∀ i : Fin L, ∃ q ∈ S, f q = x i := fun i ↦ Finset.mem_image.mp (hxA i)
    choose q hqS hqf using hchoose
    -- Step 2: apply `hJ_L` to `a i = 3, b i = (2 * q i + 1)^2, c i = 4 * (q i^2 + q i + 1)`
    set a_fn : Fin L → ℕ := fun _ ↦ 3
    set b_fn : Fin L → ℕ := fun i ↦ (2 * q i + 1) ^ 2
    set c_fn : Fin L → ℕ := fun i ↦ 4 * (q i ^ 2 + q i + 1)
    have hrat_eq : (fun i : Fin L ↦ (a_fn i : ℚ) / (c_fn i : ℚ)) = x := by
      funext i
      rw [← hqf i]
      dsimp only [a_fn, c_fn, f]
      push_cast
      ring
    have hJL_app := hJ_L a_fn b_fn c_fn
      (fun _ ↦ by decide)
      (fun _ ↦ by positivity)
      (fun i ↦ by dsimp only [a_fn, b_fn, c_fn]; ring)
      (fun i ↦ by
        dsimp only [a_fn, b_fn]
        have hq2 := (hS_props (q i) (hqS i)).2.1
        exact Nat.Coprime.pow_right 2 (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)))
      (by rwa [hrat_eq])
    -- Step 3: radical upper bound `rad(∏ i, a i * b i * c i) ≤ 6 * 3^L * (∏ i, q i) * R_j`
    have hrad_le : (radical (∏ i : Fin L, a_fn i * b_fn i * c_fn i) : ℝ) ≤
        6 * (3 : ℝ) ^ L * (∏ i : Fin L, (q i : ℝ)) * (R_j : ℝ) := by
      have hprod_eq : ∏ i : Fin L, a_fn i * b_fn i * c_fn i =
          (2 ^ (2 * L) * 3 ^ L) * ((∏ i : Fin L, (2 * q i + 1)) ^ 2 *
            (∏ i : Fin L, (q i ^ 2 + q i + 1))) := by
        have h1 : ∏ i : Fin L, a_fn i * b_fn i * c_fn i =
            ∏ i : Fin L, (12 * ((2 * q i + 1) ^ 2 * (q i ^ 2 + q i + 1))) :=
          Finset.prod_congr rfl fun i _ ↦ by dsimp only [a_fn, b_fn, c_fn]; ring
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_mul_distrib, Finset.prod_pow]
        have h12 : (12 : ℕ) ^ L = 2 ^ (2 * L) * 3 ^ L := by
          rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, mul_pow, ← pow_mul, mul_comm 2 L]
        rw [h12]
      have hrad_const : radical (2 ^ (2 * L) * 3 ^ L) ≤ 6 := by
        calc radical (2 ^ (2 * L) * 3 ^ L)
            ≤ radical (2 ^ (2 * L)) * radical (3 ^ L) := radical_mul_le_orc _ _
          _ = 2 * 3 := by
              rw [radical_prime_pow_eq_orc Nat.prime_two (by omega),
                radical_prime_pow_eq_orc Nat.prime_three (by omega)]
          _ = 6 := by decide
      have hrad_b : radical ((∏ i : Fin L, (2 * q i + 1)) ^ 2) ≤ ∏ i : Fin L, (2 * q i + 1) :=
        radical_pow_le_orc (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by omega) 2
      have hrad_phi : radical (∏ i : Fin L, (q i ^ 2 + q i + 1)) ≤ R_j := by
        unfold radical
        refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun r hr _ ↦ (hTj_props r hr).1.one_le
        intro r hr
        have hr_pr := Nat.prime_of_mem_primeFactors hr
        have hr_dvd := Nat.dvd_of_mem_primeFactors hr
        obtain ⟨i, _, hr_i⟩ := prime_dvd_finset_prod_orc Finset.univ (fun i ↦ q i ^ 2 + q i + 1) hr_pr hr_dvd
        have hr_in : r ∈ (q i ^ 2 + q i + 1).primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr ⟨hr_pr, hr_i⟩
        exact (hS_props (q i) (hqS i)).2.2.1 hr_in
      have h2q1_le : ∏ i : Fin L, (2 * q i + 1) ≤ 3 ^ L * ∏ i : Fin L, q i := by
        calc ∏ i : Fin L, (2 * q i + 1)
            ≤ ∏ i : Fin L, (3 * q i) :=
              Finset.prod_le_prod fun i _ ↦ by have := (hS_props (q i) (hqS i)).1; omega
          _ = 3 ^ L * ∏ i : Fin L, q i := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnat_rad : radical (∏ i : Fin L, a_fn i * b_fn i * c_fn i) ≤
          6 * 3 ^ L * (∏ i : Fin L, q i) * R_j := by
        rw [hprod_eq]
        calc radical ((2 ^ (2 * L) * 3 ^ L) *
                ((∏ i : Fin L, (2 * q i + 1)) ^ 2 * (∏ i : Fin L, (q i ^ 2 + q i + 1))))
            ≤ radical (2 ^ (2 * L) * 3 ^ L) *
                (radical ((∏ i : Fin L, (2 * q i + 1)) ^ 2) *
                  radical (∏ i : Fin L, (q i ^ 2 + q i + 1))) :=
              le_trans (radical_mul_le_orc _ _) (Nat.mul_le_mul_left _ (radical_mul_le_orc _ _))
          _ ≤ 6 * ((∏ i : Fin L, (2 * q i + 1)) * R_j) :=
              Nat.mul_le_mul hrad_const (Nat.mul_le_mul hrad_b hrad_phi)
          _ ≤ 6 * ((3 ^ L * ∏ i : Fin L, q i) * R_j) :=
              Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right R_j h2q1_le)
          _ = 6 * 3 ^ L * (∏ i : Fin L, q i) * R_j := by ring
      have hr : (radical (∏ i : Fin L, a_fn i * b_fn i * c_fn i) : ℝ) ≤
          ((6 * 3 ^ L * (∏ i : Fin L, q i) * R_j : ℕ) : ℝ) := by exact_mod_cast hnat_rad
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] using hr
    -- Step 4: bound `q_min ^ (3 / 2) ≤ B_1` and hence `R_j ≤ B_R`
    set Qprod : ℝ := ∏ i : Fin L, (q i : ℝ)
    have hQprod_pos : 0 < Qprod :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := (hS_props (q i) (hqS i)).1; omega)
    have h1mη_pos : 0 < 1 - η := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have : η ≤ 1 / 4 := by
        dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h1m2η_pos : 0 < 1 - 2 * η := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have : η ≤ 1 / 4 := by
        dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlhs_ge : Qprod ^ (2 * (1 - η)) ≤ (∏ i : Fin L, (c_fn i : ℝ)) ^ (1 - η) := by
      have hsq_le : Qprod ^ 2 ≤ ∏ i : Fin L, (c_fn i : ℝ) := by
        rw [← Finset.prod_pow]
        refine prod_le_prod_nonneg_orc Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have hnat : q i ^ 2 ≤ c_fn i := by dsimp only [c_fn]; nlinarith
        exact_mod_cast hnat
      have hpow := Real.rpow_le_rpow (by positivity) hsq_le h1mη_pos.le
      rw [← Real.rpow_natCast Qprod 2, ← Real.rpow_mul hQprod_pos.le] at hpow
      simpa only [Nat.cast_ofNat] using hpow
    have hQ_bound : Qprod ^ (1 - 2 * η) ≤ 6 * (3 : ℝ) ^ L * C_L * (R_j : ℝ) := by
      have hcomb : Qprod ^ (2 * (1 - η)) ≤ (6 * (3 : ℝ) ^ L * C_L * (R_j : ℝ)) * Qprod := by
        calc Qprod ^ (2 * (1 - η))
            ≤ C_L * (radical (∏ i : Fin L, a_fn i * b_fn i * c_fn i) : ℝ) := le_trans hlhs_ge hJL_app
          _ ≤ C_L * (6 * (3 : ℝ) ^ L * Qprod * (R_j : ℝ)) :=
              mul_le_mul_of_nonneg_left hrad_le hCL_pos.le
          _ = (6 * (3 : ℝ) ^ L * C_L * (R_j : ℝ)) * Qprod := by ring
      have hsplit : Qprod ^ (2 * (1 - η)) = Qprod ^ (1 - 2 * η) * Qprod := by
        calc Qprod ^ (2 * (1 - η)) = Qprod ^ ((1 - 2 * η) + 1) := by congr 1; ring
          _ = Qprod ^ (1 - 2 * η) * Qprod ^ (1 : ℝ) := Real.rpow_add hQprod_pos _ _
          _ = Qprod ^ (1 - 2 * η) * Qprod := by rw [Real.rpow_one]
      rw [hsplit] at hcomb
      exact le_of_mul_le_mul_right hcomb hQprod_pos
    have hqmin_32 : (q_min : ℝ) ^ (3 / 2 : ℝ) ≤ B_1 := by
      have hqminL_le : (q_min : ℝ) ^ L ≤ Qprod := by
        have h1 : (q_min : ℝ) ^ L = ∏ _i : Fin L, (q_min : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [h1]
        exact prod_le_prod_nonneg_orc Finset.univ _ _ (fun _ _ ↦ by positivity) fun i _ ↦
          Nat.cast_le.mpr (hqmin_le (q i) (hqS i))
      have hL_pow := Real.rpow_le_rpow (by positivity) hqminL_le h1m2η_pos.le
      rw [← Real.rpow_natCast (q_min : ℝ) L, ← Real.rpow_mul hqmin_pos.le] at hL_pow
      have hexp_eq : (L : ℝ) * (1 - 2 * η) = 3 / 2 + (2 * m₀ : ℕ) := by
        have hL_r : (L : ℝ) = 2 * (m₀ : ℝ) + 2 := by dsimp only [L]; push_cast; ring
        have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
        dsimp only [η]
        field_simp [hL_ne]
        push_cast
        linarith
      rw [hexp_eq, Real.rpow_add hqmin_pos, Real.rpow_natCast] at hL_pow
      have hchain : (q_min : ℝ) ^ (3 / 2 : ℝ) * (q_min : ℝ) ^ (2 * m₀) ≤
          B_1 * (q_min : ℝ) ^ (2 * m₀) := by
        calc (q_min : ℝ) ^ (3 / 2 : ℝ) * (q_min : ℝ) ^ (2 * m₀)
            ≤ 6 * (3 : ℝ) ^ L * C_L * (R_j : ℝ) := le_trans hL_pow hQ_bound
          _ ≤ 6 * (3 : ℝ) ^ L * C_L * ((2 : ℝ) ^ m₀ * (q_min : ℝ) ^ (2 * m₀)) :=
              mul_le_mul_of_nonneg_left hRj_le (by positivity)
          _ = B_1 * (q_min : ℝ) ^ (2 * m₀) := by dsimp only [B_1]; ring
      exact le_of_mul_le_mul_right hchain (pow_pos hqmin_pos (2 * m₀))
    have hRj_le_BR : (R_j : ℝ) ≤ B_R := by
      have hqmin_2m0 : (q_min : ℝ) ^ (2 * m₀) ≤ B_1 ^ ((4 * (m₀ : ℝ)) / 3) := by
        have hpow := Real.rpow_le_rpow (by positivity) hqmin_32 (by positivity : (0 : ℝ) ≤ (4 * (m₀ : ℝ)) / 3)
        rw [← Real.rpow_mul hqmin_pos.le,
          show (3 / 2 : ℝ) * (4 * (m₀ : ℝ) / 3) = ((2 * m₀ : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast] at hpow
        exact hpow
      exact le_trans hRj_le (mul_le_mul_of_nonneg_left hqmin_2m0 (by positivity))
    -- Step 5: split `S` using `(P_1, C_1)` at `(1, 1 / 4)` into `S_bad` (`card ≤ D_1`) and `S_good` (`≤ ceil B_Q + 1`)
    set S_bad := S.filter (fun q ↦ MvPolynomial.aeval (fun _ : Fin 1 ↦ f q) P_1 = 0)
    set S_good := S.filter (fun q ↦ MvPolynomial.aeval (fun _ : Fin 1 ↦ f q) P_1 ≠ 0)
    have hSbad_le : S_bad.card ≤ D_1 := by
      by_contra hgt
      have hcard_img : (S_bad.image f).card = S_bad.card :=
        Finset.card_image_of_injective S_bad phi3_rat_inj_orc
      obtain ⟨x1, hx1_mem, hx1_ne⟩ :=
        mvPolynomial_exists_ne_zero_on_finset_orc 1 P_1 (S_bad.image f) hP1_ne (by omega)
      obtain ⟨q, hq_bad, hfq⟩ := Finset.mem_image.mp (hx1_mem 0)
      have hx1_eq : x1 = fun _ : Fin 1 ↦ f q := by
        funext i; rw [Fin.eq_zero i, hfq]
      rw [hx1_eq] at hx1_ne
      exact hx1_ne (mem_filter.mp hq_bad).2
    have hSgood_sub : S_good ⊆ Finset.range (Nat.ceil B_Q + 1) := by
      intro q hq
      have hq_in := (mem_filter.mp hq).1
      have hq_ne := (mem_filter.mp hq).2
      obtain ⟨hq5, hq2, hq_pf, _⟩ := hS_props q hq_in
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hJ1_app := hJ_1 (fun _ ↦ 3) (fun _ ↦ (2 * q + 1) ^ 2) (fun _ ↦ 4 * (q ^ 2 + q + 1))
        (fun _ ↦ by decide)
        (fun _ ↦ by positivity)
        (fun _ ↦ by ring)
        (fun _ ↦ Nat.Coprime.pow_right 2 (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)))
        (by
          have hfun : (fun _ : Fin 1 ↦ ((3 : ℕ) : ℚ) / ((4 * (q ^ 2 + q + 1) : ℕ) : ℚ)) =
              (fun _ : Fin 1 ↦ f q) := by
            funext _
            dsimp only [f]
            push_cast
            ring
          rwa [hfun])
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hJ1_app
      have hrad1 : radical (3 * (2 * q + 1) ^ 2 * (4 * (q ^ 2 + q + 1))) ≤ 18 * q * R_j := by
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        have h3 : radical 3 = 3 := by unfold radical; rw [Nat.prime_three.primeFactors, Finset.prod_singleton]
        have h2 : radical (2 ^ 2) = 2 := radical_prime_pow_eq_orc Nat.prime_two (by decide)
        have hphi : radical (q ^ 2 + q + 1) ≤ R_j := by
          unfold radical
          exact Finset.prod_le_prod_of_subset_of_one_le hq_pf fun r hr _ ↦ (hTj_props r hr).1.one_le
        calc radical (3 * (2 * q + 1) ^ 2 * (4 * (q ^ 2 + q + 1)))
            = radical ((3 * 2 ^ 2) * ((2 * q + 1) ^ 2 * (q ^ 2 + q + 1))) := by rw [← h4]; ring_nf
          _ ≤ (radical 3 * radical (2 ^ 2)) * (radical ((2 * q + 1) ^ 2) * radical (q ^ 2 + q + 1)) :=
              le_trans (radical_mul_le_orc _ _) (Nat.mul_le_mul (radical_mul_le_orc _ _) (radical_mul_le_orc _ _))
          _ ≤ (3 * 2) * ((2 * q + 1) * R_j) := by
              rw [h3, h2]
              exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul (radical_pow_le_orc (by omega) 2) hphi)
          _ ≤ 6 * ((3 * q) * R_j) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right R_j (by omega))
          _ = 18 * q * R_j := by ring
      have hq32_le : (q : ℝ) ^ (3 / 2 : ℝ) ≤ (18 * C_1 * B_R) * (q : ℝ) := by
        have hlhs : (q : ℝ) ^ (3 / 2 : ℝ) ≤ ((4 * (q ^ 2 + q + 1) : ℕ) : ℝ) ^ (1 - 1 / 4 : ℝ) := by
          have hsq : (q : ℝ) ^ 2 ≤ ((4 * (q ^ 2 + q + 1) : ℕ) : ℝ) := by
            have : q ^ 2 ≤ 4 * (q ^ 2 + q + 1) := by nlinarith
            exact_mod_cast this
          have hp := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4)
          rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le] at hp
          simpa only [Nat.cast_ofNat, show (2 : ℝ) * (1 - 1 / 4) = 3 / 2 by norm_num] using hp
        have hrhs : C_1 * (radical (3 * (2 * q + 1) ^ 2 * (4 * (q ^ 2 + q + 1))) : ℝ) ≤
            (18 * C_1 * B_R) * (q : ℝ) := by
          have hrr : (radical (3 * (2 * q + 1) ^ 2 * (4 * (q ^ 2 + q + 1))) : ℝ) ≤
              18 * (q : ℝ) * (R_j : ℝ) := by exact_mod_cast hrad1
          calc C_1 * (radical (3 * (2 * q + 1) ^ 2 * (4 * (q ^ 2 + q + 1))) : ℝ)
              ≤ C_1 * (18 * (q : ℝ) * (R_j : ℝ)) := mul_le_mul_of_nonneg_left hrr hC1_pos.le
            _ ≤ C_1 * (18 * (q : ℝ) * B_R) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRj_le_BR (by positivity)) hC1_pos.le
            _ = (18 * C_1 * B_R) * (q : ℝ) := by ring
        exact le_trans hlhs (le_trans hJ1_app hrhs)
      have hq_le_BQ : (q : ℝ) ≤ B_Q := by
        have hsplit : (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) := by
          calc (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) ^ ((1 / 2 : ℝ) + 1) := by congr 1; norm_num
            _ = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 : ℝ) := Real.rpow_add hq_pos _ _
            _ = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) := by rw [Real.rpow_one]
        rw [hsplit] at hq32_le
        have hq12 := le_of_mul_le_mul_right hq32_le hq_pos
        have hsq := pow_le_pow_left₀ (by positivity) hq12 2
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le,
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
        exact hsq
      have hq_le_nat : q ≤ Nat.ceil B_Q := by
        have : (q : ℝ) ≤ (Nat.ceil B_Q : ℝ) := le_trans hq_le_BQ (Nat.le_ceil _)
        exact_mod_cast this
      exact Finset.mem_range.mpr (by omega)
    have hSgood_le : S_good.card ≤ Nat.ceil B_Q + 1 := by
      calc S_good.card ≤ (Finset.range (Nat.ceil B_Q + 1)).card := Finset.card_le_card hSgood_sub
        _ = Nat.ceil B_Q + 1 := Finset.card_range _
    have hS_sub : S ⊆ S_bad ∪ S_good := by
      intro q hq
      simp only [S_bad, S_good, mem_union, mem_filter]
      by_cases h0 : MvPolynomial.aeval (fun _ : Fin 1 ↦ f q) P_1 = 0
      · exact Or.inl ⟨hq, h0⟩
      · exact Or.inr ⟨hq, h0⟩
    have hcard_le : S.card ≤ D_1 + Nat.ceil B_Q + 1 := by
      calc S.card ≤ (S_bad ∪ S_good).card := Finset.card_le_card hS_sub
        _ ≤ S_bad.card + S_good.card := Finset.card_union_le _ _
        _ ≤ D_1 + Nat.ceil B_Q + 1 := by omega
    exact le_trans hcard_le (le_max_right _ _)

/-- **Pure-Mathlib `(k, V)`-Restrained Finiteness under `JointRadicalBoundStmt` ALONE
(ZERO `Poly = 0` exception, ALL `α ≥ 1`, handles `3 ∣ n` with bounded `v₃(n) ≤ V`!)**: -/
theorem finite_k_restrained_bounded_v3_of_jrb
    (hJ : JointRadicalBoundStmt) (k V : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n.factorization 3 ≤ V ∧
      (n.primeFactors.filter fun q ↦
        Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ k}.Finite := by
  classical
  set m₀ : ℕ := k + V + 1
  obtain ⟨B_bucket, hB_bucket⟩ := jrb_bucket_card_le_orc hJ m₀ (by omega)
  set Ω₀ : ℕ := 2 + k + V + m₀ * B_bucket
  refine (Set.finite_Iio (2 ^ (4 ^ Ω₀))).subset ?_
  rintro n ⟨hodd, hperf, hv3_le, hk_le⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  set Sge2 := n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q)
  set M11 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ n.factorization q = 2 ∧ q % 3 = 1)
  set M12 := n.primeFactors.filter (fun q ↦ q ≠ P.p ∧ n.factorization q = 2 ∧ q % 3 = 2)
  set T := (insert P.p (Sge2 ∪ M11)).filter (fun r ↦ r % 3 = 1)
  obtain ⟨hcover, hM11_le, hT_card, hT_pr, hM12_props⟩ :=
    k_restrained_mod3_support_decomp_orc P hodd hperf hv3_le hk_le
  -- Partition `M12` into buckets indexed by the largest prime factor `t ∈ T` of `q² + q + 1`
  set bucket : ℕ → Finset ℕ := fun t ↦
    M12.filter (fun q ↦ t ∣ q ^ 2 + q + 1 ∧ ∀ r ∈ (q ^ 2 + q + 1).primeFactors, r ≤ t)
  have hM12_sub : M12 ⊆ T.biUnion bucket := by
    intro q hq
    obtain ⟨_, hq5, _, hq_pf⟩ := hM12_props q hq
    have hphi_gt1 : 1 < q ^ 2 + q + 1 := by nlinarith
    have hpf_ne : (q ^ 2 + q + 1).primeFactors.Nonempty := by
      refine ⟨(q ^ 2 + q + 1).minFac, ?_⟩
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
    set t := (q ^ 2 + q + 1).primeFactors.max' hpf_ne
    have ht_mem_pf : t ∈ (q ^ 2 + q + 1).primeFactors := Finset.max'_mem _ hpf_ne
    have ht_T : t ∈ T := hq_pf ht_mem_pf
    have ht_dvd : t ∣ q ^ 2 + q + 1 := Nat.dvd_of_mem_primeFactors ht_mem_pf
    have ht_max : ∀ r ∈ (q ^ 2 + q + 1).primeFactors, r ≤ t := fun r hr ↦ Finset.le_max' _ r hr
    exact Finset.mem_biUnion.mpr ⟨t, ht_T, mem_filter.mpr ⟨hq, ht_dvd, ht_max⟩⟩
  have hbucket_le : ∀ t ∈ T, (bucket t).card ≤ B_bucket := by
    intro t ht
    set T_t := T.filter (fun r ↦ r ≤ t)
    refine hB_bucket (bucket t) T_t t (le_trans (Finset.card_filter_le _ _) hT_card)
      (fun r hr ↦ ⟨hT_pr r (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩) fun q hq ↦ ?_
    have hq12 := (mem_filter.mp hq).1
    have ht_dvd := (mem_filter.mp hq).2.1
    have ht_max := (mem_filter.mp hq).2.2
    obtain ⟨_, hq5, hq2, hq_pf⟩ := hM12_props q hq12
    refine ⟨hq5, hq2, fun r hr ↦ mem_filter.mpr ⟨hq_pf hr, ht_max r hr⟩, ht_dvd⟩
  have hM12_le : M12.card ≤ m₀ * B_bucket := by
    calc M12.card ≤ (T.biUnion bucket).card := Finset.card_le_card hM12_sub
      _ ≤ ∑ t ∈ T, (bucket t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, B_bucket := Finset.sum_le_sum hbucket_le
      _ = T.card * B_bucket := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m₀ * B_bucket := Nat.mul_le_mul_right B_bucket hT_card
  have homega_le : omega n ≤ Ω₀ := by
    have hSge2_le : Sge2.card ≤ k := hk_le
    have hM11_le' : M11.card ≤ V := hM11_le
    unfold omega
    calc n.primeFactors.card
        ≤ (insert P.p (insert 3 (Sge2 ∪ (M11 ∪ M12)))).card := Finset.card_le_card hcover
      _ ≤ (insert 3 (Sge2 ∪ (M11 ∪ M12))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Sge2 ∪ (M11 ∪ M12)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ Sge2.card + (M11 ∪ M12).card + 2 := by have := Finset.card_union_le Sge2 (M11 ∪ M12); omega
      _ ≤ Sge2.card + M11.card + M12.card + 2 := by have := Finset.card_union_le M11 M12; omega
      _ ≤ Ω₀ := by dsimp only [Ω₀]; omega
  have hnielsen := nielsen_upper_bound n hodd hperf
  have hpow : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ Ω₀) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) homega_le)
  exact lt_of_lt_of_le hnielsen hpow

/-! ### Block 5 — Mandatory Anti-Spoof Filter (`descartesSpoof`, True Radical `3480477`) -/

/-- Anti-spoof filter on `descartesSpoof = 198585576189 = 3²·7²·11²·13²·19²·61`:
true radical is `3480477` (Oracle-1 verified!), `v₃ = 2 < 4` (violates `3 ^ 4 ∣ n`),
and `|M₁^(1)| = |{7, 13, 19}| = 3 ∉ {v₃ - 1, v₃} = {1, 2}` (violates `one_restrained_three_not_dvd_v`). -/
theorem descartesSpoof_one_restrained_attack_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect 198585576189 ∧
    radical 198585576189 = 3480477 ∧
    (198585576189 : ℕ).factorization 3 = 2 ∧
    ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card = 3 := by
  have hval : spoofValue descartesSpoof = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  have hrad_np := descartesSpoof_true_radical_eq_and_not_perfect
  have hval_nat : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    rw [hval]; decide
  rw [hval_nat] at hrad_np
  obtain ⟨hv3, hcons, _⟩ := descartes_spoof_fails_three_adic_conservation
  have hcard : ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card = 3 := by
    have hpf : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
      rw [← descartesSpoofNat_eq]
      exact descartesSpoofNat_primeFactors
    rw [hpf]
    decide
  exact ⟨descartesSpoof_isSpoofPerfect, hval, by norm_num, hrad_np.2, hrad_np.1, hv3, hcard⟩

end Strategy.Proofs
