module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.BakerWigertAndReducedTauCriticalWall
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.TwoZoneSelbergStretchedExpSuperNorton
import Strategy.Proofs.UnconditionalSelbergSieveSuperNorton
import Strategy.Proofs.UniformAndBoundedExpFiniteness
import Strategy.Proofs.ZeroPolyKColorCascadeAndBeyondQuadModelM1

/-!
# Elementary Selberg Brun–Titchmarsh (`κ = 1`), `log Y`-Free `reducedTau` Splitting, & Effective-`abc` Breakthroughs on Models M1 and M2/M3

Standalone Lean `v4.37.0` + pure Mathlib formalization (ZERO `sorry`, ZERO `axiom`,
ZERO `admit`, ZERO `unsafe`, ZERO `native_decide`, ZERO new global `instance`,
ZERO direct `Complex`/`MeasureTheory` imports, ZERO GRH, ZERO `JRB`, ZERO `Poly = 0`):

1. **Block 1 (`brun_titchmarsh_mod_one_elementary`)**: unconditional elementary Selberg
   Brun–Titchmarsh inequality in the progression `p ≡ 1 (mod d)` (`κ = 1`) with explicit
   constants `9` (all `2 * d ≤ Y`) and `36` (`16 ≤ Y`, `d ≤ Y^(3/4)`), plus the `≤ 1` cap for
   `Y < 2 * d`, built directly on `selberg_sieve_upper_bound`.
2. **Block 2 (`log_abs_eval_cyclotomic_le_two_totient_log`,
   `log_radical_sigma_prime_pow_le_reduced_tau_bt`, `opn_prime_exp_bt_cap_of_abc`)**:
   pure-real Möbius-inversion cyclotomic bound `log |Φ_d(q)| ≤ 2 φ(d) log q` (zero `ℂ`),
   `log Y`-free `reducedTau` radical splitting
   `log rad(σ₁(q^{L-1})) ≤ log L + 51 * reducedTau L * √(Y log q)`, and the prime-exponent
   cap `v_q(n) + 1 ≤ A₁ + 15 √(P₁(n) / log q)` under `EffectiveABCConjectureStmt`.
3. **Block 3 (`opn_subquartic_spread_bt_prime_cap_of_abc`,
   `opn_quad_spread_shrinking_rough_empty_of_abc`,
   `opn_model_m1_superquad_log_total_finiteness_of_abc`)**:
   Model M1 beyond-`D = 2` breakthrough under `EffectiveABCConjectureStmt` ALONE:
   exact `16 √C p₁^{D/2} / √(log p₁)` prime-exponent cap for `2 ≤ D < 4`, empty shrinking-rough
   set at `D = 2` (crushing `opn_quad_spread_c0_p1_rough_crush_of_jointRadical` with zero `JRB`),
   and total finiteness of Model M1 up to super-quadratic spread `(1/256) p₁² log p₁`.
4. **Block 4 (`opn_reduced_tau_bt_three_halves_div_sqrt_log_of_abc`,
   `finite_reduced_tau_beyond_two_thirds_loglog_of_abc`)**:
   Models M2/M3 beyond-`θ = 2/3` breakthrough by `(log log n)^{1/3}` under
   `EffectiveABCConjectureStmt` ALONE, including exact `(log log n)^{1/3}` finiteness for bounded
   `reducedTau` and all-`c > 0` finiteness for `3 * β + 2 * α < 1` with unbounded
   `reducedTau ≤ C₀ (log P₁)^α` and sublinear exception sets `|S_high| ≤ C₁ P₁^γ` (`γ < 1`).
5. **Block 5 (`descartes_voight_bt_m1_m3_antispoof_filter`)**:
   dual anti-spoof certification on Descartes (`198585576189`, `127 ∣ σ₁(19²)`, `61 < 127`)
   and Voight (`-127`), together with concrete cyclotomic, Brun–Titchmarsh, and `reducedTau`
   witnesses.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Block 0 — Private Elementary Analytic & Arithmetic Helpers (`_sbt`) -/

private theorem exp_one_lt_three_sbt : Real.exp 1 < 3 := by
  have h1 : (44 / 45 : ℝ) ≤ Real.exp (-(1 / 45 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 45 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 45 : ℝ) := Real.exp_pos _
  have hmul : (44 / 45 : ℝ) * Real.exp (1 / 45 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at h
  have hle : Real.exp (1 / 45 : ℝ) ≤ 45 / 44 := by linarith
  have hpow : Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h45 : (45 / 44 : ℝ) ^ (45 : ℕ) < 3 := by norm_num
  calc
    Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := hpow
    _ ≤ (45 / 44 : ℝ) ^ (45 : ℕ) := pow_le_pow_left₀ hexp_pos.le hle 45
    _ < 3 := h45

private theorem one_lt_log_three_sbt : (1 : ℝ) < Real.log 3 := by
  have h := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three_sbt
  rwa [Real.log_exp] at h

private theorem log_two_le_one_sbt : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := Real.log_le_log (by norm_num) h2
  rwa [Real.log_exp] at h

private theorem log_le_half_self_sbt {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hu.ne' (by norm_num)] at h
  linarith [log_two_le_one_sbt]

private theorem log_add_one_le_harmonic_sbt (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.log_one, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1),
      Finset.sum_empty, le_refl]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hdiff : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have heq : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1_pos.ne']; ring
      rwa [heq] at hle
    linarith

private theorem sum_inv_pow_le_div_pred_sbt {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((p : ℝ) ^ k) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h1sub_pos : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    rw [sub_pos, div_lt_one hp_pos]; linarith
  have hgeom : (1 - (1 : ℝ) / (p : ℝ)) *
      ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ k =
      1 - ((1 : ℝ) / (p : ℝ)) ^ (K + 1) := by
    have h := mul_neg_geom_sum ((1 : ℝ) / (p : ℝ)) (K + 1)
    linarith [h]
  have hsum_eq : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((p : ℝ) ^ k) =
      ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]
  rw [hsum_eq]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (K + 1) := by positivity
  have hmul : (1 - (1 : ℝ) / (p : ℝ)) *
      ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ 1 := by linarith
  have hdiv : ∑ k ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤
      1 / (1 - (1 : ℝ) / (p : ℝ)) := (le_div_iff₀' h1sub_pos).mpr hmul
  have heq : 1 / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  rwa [heq] at hdiv

private theorem sum_image_le_of_nonneg_sbt {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.image_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hg (f a)]
    · rw [Finset.sum_insert hmem]
      linarith

private theorem sum_inv_smooth_le_euler_prod_sbt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (K : ℕ) :
    ∑ a ∈ (Finset.Icc 1 K).filter (fun a ↦ a.primeFactors ⊆ S), (1 : ℝ) / (a : ℝ) ≤
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 K).filter (fun a ↦ a.primeFactors ⊆ ∅) ⊆ {1} := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hpf⟩
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
      have ha_eq1 : a = 1 := by
        by_contra hne
        obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < a)
        exact Finset.notMem_empty p (hpf hp)
      exact Finset.mem_singleton.mpr ha_eq1
    calc
      ∑ a ∈ (Finset.Icc 1 K).filter (fun a ↦ a.primeFactors ⊆ ∅), (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp only [Finset.sum_singleton, Nat.cast_one, div_one]
  | insert p S hp ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    set A_S := (Finset.Icc 1 K).filter (fun b ↦ b.primeFactors ⊆ S)
    set A_pS := (Finset.Icc 1 K).filter (fun a ↦ a.primeFactors ⊆ insert p S)
    have hsub : A_pS ⊆ (Finset.range (K + 1) ×ˢ A_S).image (fun kb ↦ p ^ kb.1 * kb.2) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hpf⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨ha1, haK⟩
      set k : ℕ := a.factorization p
      have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      set b : ℕ := a / p ^ k
      have ha_eq : p ^ k * b = a := Nat.mul_div_cancel' hpk_dvd
      have hpk_pos : 0 < p ^ k := pow_pos hp_pr.pos k
      have hb1 : 1 ≤ b :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at ha_eq; omega
      have hbK : b ≤ K := le_trans (Nat.div_le_self a _) haK
      have hk_le : k ≤ K := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_pr.two_le k
        have h3 : p ^ k ≤ a := Nat.le_of_dvd (by omega) hpk_dvd
        omega
      have hb_pf : b.primeFactors ⊆ S := by
        intro q hq
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_b : q ∣ b := Nat.dvd_of_mem_primeFactors hq
        have hq_dvd_a : q ∣ a := dvd_trans hq_dvd_b ⟨p ^ k, by rw [mul_comm, ha_eq]⟩
        have hq_mem_a : q ∈ a.primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hq_pr, hq_dvd_a⟩
        have hq_ne_p : q ≠ p := by
          intro hqp
          subst hqp
          have hpow1 : q ^ (k + 1) ∣ a := by
            rw [← ha_eq, pow_succ]
            exact mul_dvd_mul_left (q ^ k) hq_dvd_b
          have hle := (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hpow1
          omega
        exact (Finset.mem_insert.mp (hpf hq_mem_a)).resolve_left hq_ne_p
      exact Finset.mem_image.mpr
        ⟨(k, b), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbK⟩, hb_pf⟩⟩,
          ha_eq⟩
    calc
      ∑ a ∈ A_pS, (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ (Finset.range (K + 1) ×ˢ A_S).image (fun kb : ℕ × ℕ ↦ p ^ kb.1 * kb.2),
              (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ kb ∈ Finset.range (K + 1) ×ˢ A_S, (1 : ℝ) / ((p ^ kb.1 * kb.2 : ℕ) : ℝ) :=
            sum_image_le_of_nonneg_sbt _ (fun kb : ℕ × ℕ ↦ p ^ kb.1 * kb.2)
              (fun x : ℕ ↦ (1 : ℝ) / (x : ℝ)) fun _ ↦ by positivity
      _ = ∑ k ∈ Finset.range (K + 1), ∑ b ∈ A_S,
            ((1 : ℝ) / ((p : ℝ) ^ k)) * ((1 : ℝ) / (b : ℝ)) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Nat.cast_mul, Nat.cast_pow, one_div_mul_one_div]
      _ = (∑ k ∈ Finset.range (K + 1), (1 : ℝ) / ((p : ℝ) ^ k)) *
            (∑ b ∈ A_S, (1 : ℝ) / (b : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) := by
            refine mul_le_mul (sum_inv_pow_le_div_pred_sbt hp_pr.two_le K) (ih hS_pr)
              (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
      _ = ∏ q ∈ insert p S, ((q : ℝ) / ((q : ℝ) - 1)) := by rw [Finset.prod_insert hp]

private theorem prod_div_pred_eq_div_totient_sbt {d : ℕ} (hd : 1 ≤ d) :
    ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) = (d : ℝ) / (d.totient : ℝ) := by
  have hnat := Nat.totient_mul_prod_primeFactors d
  have hcast : (d.totient : ℝ) * (∏ p ∈ d.primeFactors, (p : ℝ)) =
      (d : ℝ) * (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℝ)) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at h
    have hpred : ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) :=
      Finset.prod_congr rfl fun p hp ↦ by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    rwa [hpred] at h
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hpred_pos : (0 : ℝ) < ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hpred_pos.ne' htot_pos.ne']
  linarith

private theorem prime_prod_pos_sbt {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    0 < ∏ ℓ ∈ S, ℓ :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).pos

private theorem squarefree_prod_primes_sbt {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    Squarefree (∏ ℓ ∈ S, ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact squarefree_one
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ S, ℓ) :=
      Nat.Coprime.prod_right fun ℓ hℓ ↦
        (Nat.coprime_primes hp_pr (hS_pr ℓ hℓ)).mpr fun heq ↦ hp (heq ▸ hℓ)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, ih hS_pr⟩

private theorem primeFactors_prod_primes_sbt {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.primeFactors_one]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp,
      Nat.primeFactors_mul hp_pr.ne_zero (prime_prod_pos_sbt hS_pr).ne',
      hp_pr.primeFactors, ih hS_pr, Finset.singleton_union]

private theorem prod_primeFactors_eq_self_of_dvd_prod_primes_sbt {P_set : Finset ℕ}
    (hP : ∀ ℓ ∈ P_set, ℓ.Prime) {m : ℕ} (hm : m ∣ ∏ ℓ ∈ P_set, ℓ) :
    0 < m ∧ m.primeFactors ⊆ P_set ∧ ∏ ℓ ∈ m.primeFactors, ℓ = m := by
  have hP_pos := prime_prod_pos_sbt hP
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hP_pos
  have hm_sf : Squarefree m := (squarefree_prod_primes_sbt hP).squarefree_of_dvd hm
  have hsub : m.primeFactors ⊆ P_set := by
    rw [← primeFactors_prod_primes_sbt hP]
    exact Nat.primeFactors_mono hm hP_pos.ne'
  have hprod : ∏ ℓ ∈ m.primeFactors, ℓ = m := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have h1 : 1 ≤ m.factorization ℓ :=
      (hℓ_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ)
    have hle1 : m.factorization ℓ ≤ 1 := by
      by_contra hgt
      have hsq : ℓ * ℓ ∣ m := by
        rw [← sq]
        exact (hℓ_pr.pow_dvd_iff_le_factorization hm_pos.ne').mpr (by omega)
      exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hm_sf ℓ hsq))
    have heq : m.factorization ℓ = 1 := by omega
    rw [heq, pow_one]
  exact ⟨hm_pos, hsub, hprod⟩

private theorem prime_dvd_finset_prod_exists_sbt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private theorem selberg_L_mod_one_lower_sbt {d z : ℕ} (hd : 1 ≤ d) (_hz : 1 ≤ z) :
    let P_set := (Finset.Icc 2 z).filter (fun ℓ ↦ ℓ.Prime ∧ ¬ ℓ ∣ d)
    let D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    ((d.totient : ℝ) / (d : ℝ)) * Real.log ((z : ℝ) + 1) ≤
      ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
  classical
  dsimp only
  set P_set := (Finset.Icc 2 z).filter (fun ℓ ↦ ℓ.Prime ∧ ¬ ℓ ∣ d)
  set P := ∏ ℓ ∈ P_set, ℓ
  set D := P.divisors.filter (· ≤ z)
  have hP_pr : ∀ ℓ ∈ P_set, ℓ.Prime := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1
  have hP_pos : 0 < P := prime_prod_pos_sbt hP_pr
  set A := (Finset.Icc 1 z).filter (fun a ↦ a.primeFactors ⊆ d.primeFactors)
  set B := (Finset.Icc 1 z).filter (fun b ↦ Nat.Coprime b d)
  -- Step 1: every `n ∈ Icc 1 z` factors as `a * b` with `a ∈ A, b ∈ B`
  have hIcc_sub : Finset.Icc 1 z ⊆ (A ×ˢ B).image (fun ab ↦ ab.1 * ab.2) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnz⟩
    set S₁ := n.primeFactors.filter (fun p ↦ p ∣ d)
    set S₂ := n.primeFactors.filter (fun p ↦ ¬ p ∣ d)
    set a := ∏ p ∈ S₁, p ^ n.factorization p
    set b := ∏ p ∈ S₂, p ^ n.factorization p
    have hab : a * b = n := by
      dsimp only [a, b, S₁, S₂]
      rw [Finset.prod_filter_mul_prod_filter_not]
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    have ha_pos : 0 < a := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hb_pos : 0 < b := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have ha_le : a ≤ z := le_trans (Nat.le_of_dvd (by omega) ⟨b, hab.symm⟩) hnz
    have hb_le : b ≤ z := le_trans (Nat.le_of_dvd (by omega) ⟨a, by rw [mul_comm, hab]⟩) hnz
    have ha_pf : a.primeFactors ⊆ d.primeFactors := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_a := Nat.dvd_of_mem_primeFactors hp
      have hex : ∃ q ∈ S₁, p ∣ q ^ n.factorization q :=
        prime_dvd_finset_prod_exists_sbt S₁ _ hp_pr hp_dvd_a
      rcases hex with ⟨q, hqS₁, hpq⟩
      have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS₁).1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpq)
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr
        ⟨hp_pr, hpeq ▸ (Finset.mem_filter.mp hqS₁).2⟩
    have hb_cop : Nat.Coprime b d := by
      refine Nat.coprime_of_dvd fun p hp hpb hpd ↦ ?_
      have hex : ∃ q ∈ S₂, p ∣ q ^ n.factorization q :=
        prime_dvd_finset_prod_exists_sbt S₂ _ hp hpb
      rcases hex with ⟨q, hqS₂, hpq⟩
      have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS₂).1
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpq)
      exact (Finset.mem_filter.mp hqS₂).2 (hpeq ▸ hpd)
    exact Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_pf⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le⟩, hb_cop⟩⟩, hab⟩
  have hharm_le : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := by
    calc
      ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ (A ×ˢ B).image (fun ab : ℕ × ℕ ↦ ab.1 * ab.2), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ ab ∈ A ×ˢ B, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) :=
            sum_image_le_of_nonneg_sbt _ (fun ab : ℕ × ℕ ↦ ab.1 * ab.2)
              (fun x : ℕ ↦ (1 : ℝ) / (x : ℝ)) fun _ ↦ by positivity
      _ = ∑ a ∈ A, ∑ b ∈ B, ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Nat.cast_mul, one_div_mul_one_div]
      _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
  -- Step 2: bound `∑ a ∈ A, 1 / a ≤ d / d.totient`
  have hA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ (d : ℝ) / (d.totient : ℝ) := by
    rw [← prod_div_pred_eq_div_totient_sbt hd]
    exact sum_inv_smooth_le_euler_prod_sbt d.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z
  -- Step 3: bound `∑ b ∈ B, 1 / b ≤ ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, 1 / (ℓ - 1)`
  have hmaps_B : ∀ b ∈ B, radical b ∈ D := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbIcc, hbcop⟩
    rcases Finset.mem_Icc.mp hbIcc with ⟨hb1, hbz⟩
    have hsub_P : b.primeFactors ⊆ P_set := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_dvd_b := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_le : ℓ ≤ z := le_trans (Nat.le_of_dvd (by omega) hℓ_dvd_b) hbz
      have hℓ_ndvd : ¬ ℓ ∣ d := fun hℓd ↦
        hℓ_pr.not_dvd_one (hbcop.gcd_eq_one ▸ Nat.dvd_gcd hℓ_dvd_b hℓd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_pr.two_le, hℓ_le⟩, hℓ_pr, hℓ_ndvd⟩
    have hrad_dvd_P : radical b ∣ P := by
      unfold radical
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub_P
    have hrad_le_z : radical b ≤ z :=
      le_trans (Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1) hbz
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, hP_pos.ne'⟩, hrad_le_z⟩
  have hB_le : ∑ b ∈ B, (1 : ℝ) / (b : ℝ) ≤
      ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_B]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_dvd : m ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
    obtain ⟨hm_pos, hm_sub, hm_prod⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_sbt hP_pr hm_dvd
    have hm_pf_pr : ∀ ℓ ∈ m.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ hP_pr ℓ (hm_sub hℓ)
    set B_m := B.filter (fun b ↦ radical b = m)
    set C_m := (Finset.Icc 1 z).filter (fun c ↦ c.primeFactors ⊆ m.primeFactors)
    have hBm_sub : B_m ⊆ C_m.image (fun c ↦ m * c) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hrad_eq⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hbB).1 with ⟨hb1, hbz⟩
      have hm_dvd_b : m ∣ b := hrad_eq ▸ (radical_dvd_self (by omega)).1
      set c := b / m
      have hmc : m * c = b := Nat.mul_div_cancel' hm_dvd_b
      have hc1 : 1 ≤ c :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmc; omega
      have hc_le : c ≤ z := le_trans (Nat.div_le_self b m) hbz
      have hc_pf : c.primeFactors ⊆ m.primeFactors := by
        intro ℓ hℓ
        have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
        have hℓ_dvd_b : ℓ ∣ b := dvd_trans (Nat.dvd_of_mem_primeFactors hℓ) ⟨m, by rw [mul_comm, hmc]⟩
        have hℓ_in_b : ℓ ∈ b.primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hℓ_pr, hℓ_dvd_b⟩
        have hℓ_dvd_m : ℓ ∣ m := by
          rw [← hrad_eq]; unfold radical
          exact Finset.dvd_prod_of_mem (fun x ↦ x) hℓ_in_b
        exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hℓ_pr, hℓ_dvd_m⟩
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hc_le⟩, hc_pf⟩, hmc⟩
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    calc
      ∑ b ∈ B_m, (1 : ℝ) / (b : ℝ)
          ≤ ∑ b ∈ C_m.image (fun c ↦ m * c), (1 : ℝ) / (b : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hBm_sub fun _ _ _ ↦ by positivity
      _ ≤ ∑ c ∈ C_m, (1 : ℝ) / ((m * c : ℕ) : ℝ) :=
            sum_image_le_of_nonneg_sbt C_m (fun c : ℕ ↦ m * c)
              (fun x : ℕ ↦ (1 : ℝ) / (x : ℝ)) fun _ ↦ by positivity
      _ = ((1 : ℝ) / (m : ℝ)) * ∑ c ∈ C_m, (1 : ℝ) / (c : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Nat.cast_mul, one_div_mul_one_div]
      _ ≤ ((1 : ℝ) / (m : ℝ)) * ∏ ℓ ∈ m.primeFactors, ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_smooth_le_euler_prod_sbt m.primeFactors hm_pf_pr z)
              (by positivity)
      _ = ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
            have hm_cast : (m : ℝ) = ∏ ℓ ∈ m.primeFactors, (ℓ : ℝ) := by
              rw [← Nat.cast_prod, hm_prod]
            rw [hm_cast, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
            have hnum_ne : (∏ ℓ ∈ m.primeFactors, (ℓ : ℝ)) ≠ 0 := by
              rw [← hm_cast]; exact hm_posR.ne'
            have hden_ne : (∏ ℓ ∈ m.primeFactors, ((ℓ : ℝ) - 1)) ≠ 0 := by
              refine (Finset.prod_pos fun ℓ hℓ ↦ ?_).ne'
              have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (hm_pf_pr ℓ hℓ).two_le
              linarith
            field_simp [hnum_ne, hden_ne]
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_nn : (0 : ℝ) ≤ ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
    refine Finset.sum_nonneg fun m hm ↦ Finset.prod_nonneg fun ℓ hℓ ↦ ?_
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
    have : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    positivity
  have hprod_le : Real.log ((z : ℝ) + 1) ≤
      ((d : ℝ) / (d.totient : ℝ)) *
        ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
    calc
      Real.log ((z : ℝ) + 1)
          ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := log_add_one_le_harmonic_sbt z
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := hharm_le
      _ ≤ ((d : ℝ) / (d.totient : ℝ)) *
            ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) :=
            mul_le_mul hA_le hB_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod_le (div_nonneg htot_pos.le hd_pos.le)
  have hcancel : ((d.totient : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) = 1 := by
    field_simp [hd_pos.ne', htot_pos.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

private theorem card_forbid_linear_eq_one_sbt {d ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ d) :
    ((Finset.range ℓ).filter (fun r ↦ (d * r + 1) % ℓ = 0)).card = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hd0 : (d : ZMod ℓ) ≠ 0 := fun h ↦ hndvd ((ZMod.natCast_eq_zero_iff d ℓ).mp h)
  let r₀ : ℕ := (-(d : ZMod ℓ)⁻¹).val
  have hr₀_lt : r₀ < ℓ := ZMod.val_lt _
  have hset : (Finset.range ℓ).filter (fun r ↦ (d * r + 1) % ℓ = 0) = {r₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr_lt, hmod⟩
      have hzero : ((d * r + 1 : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff (d * r + 1) ℓ).mpr (Nat.dvd_of_mod_eq_zero hmod)
      push_cast at hzero
      have hr_eq : (r : ZMod ℓ) = -(d : ZMod ℓ)⁻¹ := by
        have h1 : (d : ZMod ℓ) * (r : ZMod ℓ) = -1 := eq_neg_of_add_eq_zero_left hzero
        calc
          (r : ZMod ℓ) = (d : ZMod ℓ)⁻¹ * ((d : ZMod ℓ) * (r : ZMod ℓ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
          _ = (d : ZMod ℓ)⁻¹ * (-1) := by rw [h1]
          _ = -(d : ZMod ℓ)⁻¹ := by ring
      have hval := congrArg ZMod.val hr_eq
      rwa [ZMod.val_natCast_of_lt hr_lt] at hval
    · rintro rfl
      refine ⟨hr₀_lt, ?_⟩
      have hzero : ((d * r₀ + 1 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        have hr₀_cast : (r₀ : ZMod ℓ) = -(d : ZMod ℓ)⁻¹ := ZMod.natCast_zmod_val _
        rw [hr₀_cast, mul_neg, mul_inv_cancel₀ hd0, neg_add_cancel]
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (d * r₀ + 1) ℓ).mp hzero)
  rw [hset, Finset.card_singleton]

/-! ### Block 1 — Elementary Selberg Brun–Titchmarsh (`κ = 1`, 0 GRH, 0 `ℂ`, 0 `MeasureTheory`) -/

/-- **Elementary Selberg Brun–Titchmarsh Inequality (`p ≡ 1 (mod d)`, `κ = 1`)**:
100% unconditional, built directly on `selberg_sieve_upper_bound` with zero `GRH`, zero `ℂ`,
and zero `MeasureTheory`. For all `d ≥ 1` and `Y : ℕ`:
- `2 * d ≤ Y → π(Y; d, 1) ≤ 9 * Y / (φ(d) * log (Y / d))`;
- `Y < 2 * d → π(Y; d, 1) ≤ 1`;
- `16 ≤ Y → d ≤ Y^(3/4) → π(Y; d, 1) ≤ 36 * Y / (φ(d) * log Y)`. -/
theorem brun_titchmarsh_mod_one_elementary (d Y : ℕ) (hd : 1 ≤ d) :
    (2 * d ≤ Y →
      (((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card : ℝ) ≤
        9 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / d))) ∧
    (Y < 2 * d →
      ((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card ≤ 1) ∧
    (16 ≤ Y → (d : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4) →
      (((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card : ℝ) ≤
        36 * (Y : ℝ) / ((d.totient : ℝ) * Real.log (Y : ℝ))) := by
  have hpart1 : 2 * d ≤ Y →
      (((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card : ℝ) ≤
        9 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / d)) := by
    intro h2dY
    set X : ℕ := Y / d
    have hX2 : 2 ≤ X := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    set z : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 3))
    have hz1 : 1 ≤ z := by
      refine Nat.le_floor ?_
      rw [Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      exact Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz3_le_X : z ^ 3 ≤ X := by
      have hle : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg z) hle 3
      have hr : ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]
        norm_num
      rw [hr] at hpow
      exact_mod_cast hpow
    have hX_lt_z13 : X < (z + 1) ^ 3 := by
      have hlt : (X : ℝ) ^ ((1 : ℝ) / 3) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hX_posR.le _) (by decide : 3 ≠ 0)
      have hr : ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]
        norm_num
      rw [hr] at hpow
      have hpow' : (X : ℝ) < (((z + 1) ^ 3 : ℕ) : ℝ) := by push_cast; exact hpow
      exact_mod_cast hpow'
    have hYd_lt : (Y : ℝ) / (d : ℝ) < ((z : ℝ) + 1) ^ 3 := by
      have hY_lt : Y < d * (X + 1) := by
        have := Nat.lt_div_mul_add (a := Y) (b := d) (by omega)
        dsimp only [X]; linarith
      have hY_le : Y < d * (z + 1) ^ 3 := lt_of_lt_of_le hY_lt (Nat.mul_le_mul_left d hX_lt_z13)
      have hY_R : (Y : ℝ) < (d : ℝ) * ((z : ℝ) + 1) ^ 3 := by
        have : (Y : ℝ) < ((d * (z + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hY_le
        push_cast at this; exact this
      exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < d))).mpr (by linarith)
    have hYd_ge2 : (2 : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < d))]
      exact_mod_cast h2dY
    have hlogYd_pos : 0 < Real.log ((Y : ℝ) / (d : ℝ)) := Real.log_pos (by linarith)
    have hlogz1_pos : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
    have hlogYd_lt : Real.log ((Y : ℝ) / (d : ℝ)) < 3 * Real.log ((z : ℝ) + 1) := by
      have h := Real.log_lt_log (by linarith) hYd_lt
      rw [Real.log_pow] at h
      push_cast at h; exact h
    have hlogz1_le_z : Real.log ((z : ℝ) + 1) ≤ (z : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (z : ℝ) + 1)]
    set S := (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)
    set S_small := S.filter (fun p ↦ p ≤ z)
    set S_large := S.filter (fun p ↦ ¬ p ≤ z)
    have hcard_split : S.card = S_small.card + S_large.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p ≤ z)).symm
    have hS_small_le : S_small.card ≤ z := by
      have hsub : S_small ⊆ Finset.Icc 1 z := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpz⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).1, hpz⟩
      calc S_small.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
        _ = z := by rw [Nat.card_Icc]; omega
    set P_set := (Finset.Icc 2 z).filter (fun ℓ ↦ ℓ.Prime ∧ ¬ ℓ ∣ d)
    have hP_pr : ∀ ℓ ∈ P_set, ℓ.Prime := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1
    let P_forbid : ℕ → ℕ → Prop := fun ℓ r ↦ (d * r + 1) % ℓ = 0
    set A_sift := (Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid ℓ (m % ℓ))
    have hS_large_le : S_large.card ≤ A_sift.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ (p - 1) / d) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpS, hp_gt_z⟩
        rcases Finset.mem_filter.mp hpS with ⟨hpIcc, hp_pr, hd_dvd⟩
        have hpY : p ≤ Y := (Finset.mem_Icc.mp hpIcc).2
        have hp2 : 2 ≤ p := hp_pr.two_le
        have hm1 : 1 ≤ (p - 1) / d :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
        have hmX : (p - 1) / d ≤ X := Nat.div_le_div_right (by omega)
        have hdm1 : d * ((p - 1) / d) + 1 = p := by
          rw [Nat.mul_div_cancel' hd_dvd]; omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmX⟩, ?_⟩)
        intro ℓ hℓ hforb
        rcases Finset.mem_filter.mp hℓ with ⟨hℓIcc, hℓ_pr, _⟩
        have hℓz : ℓ ≤ z := (Finset.mem_Icc.mp hℓIcc).2
        have hmod_eq : (d * (((p - 1) / d) % ℓ) + 1) % ℓ = p % ℓ := by
          conv_rhs => rw [← hdm1]
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hℓ_dvd_p : ℓ ∣ p := Nat.dvd_of_mod_eq_zero (hmod_eq ▸ hforb)
        have hpeq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ_pr hp_pr).mp hℓ_dvd_p
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1 with ⟨_, hp₁_pr, hd₁⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1 with ⟨_, hp₂_pr, hd₂⟩
        have h1 : d * ((p₁ - 1) / d) = p₁ - 1 := Nat.mul_div_cancel' hd₁
        have h2 : d * ((p₂ - 1) / d) = p₂ - 1 := Nat.mul_div_cancel' hd₂
        dsimp only at heq
        have hsub : p₁ - 1 = p₂ - 1 := by rw [← h1, ← h2, heq]
        have := hp₁_pr.two_le; have := hp₂_pr.two_le; omega
    have hω_one : ∀ ℓ ∈ P_set, ((Finset.range ℓ).filter (P_forbid ℓ)).card = 1 := fun ℓ hℓ ↦
      card_forbid_linear_eq_one_sbt (Finset.mem_filter.mp hℓ).2.1 (Finset.mem_filter.mp hℓ).2.2
    have hω_cond : ∀ ℓ ∈ P_set,
        0 < ((Finset.range ℓ).filter (P_forbid ℓ)).card ∧
        ((Finset.range ℓ).filter (P_forbid ℓ)).card < ℓ := fun ℓ hℓ ↦ by
      rw [hω_one ℓ hℓ]
      exact ⟨Nat.one_pos, (hP_pr ℓ hℓ).one_lt⟩
    have hsieve := selberg_sieve_upper_bound P_forbid P_set hP_pr X z hz1 hω_cond
    dsimp only at hsieve
    set D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    have hL_eq :
        ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors,
            ((((Finset.range ℓ).filter (P_forbid ℓ)).card : ℝ) /
              ((ℓ : ℝ) - (((Finset.range ℓ).filter (P_forbid ℓ)).card : ℝ))) =
          ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hm_dvd : m ∣ ∏ r ∈ P_set, r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
      have hℓ_in : ℓ ∈ P_set := (prod_primeFactors_eq_self_of_dvd_prod_primes_sbt hP_pr hm_dvd).2.1 hℓ
      rw [hω_one ℓ hℓ_in, Nat.cast_one]
    have herr_eq :
        ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (((Finset.range ℓ).filter (P_forbid ℓ)).card : ℝ) =
          (D.card : ℝ) := by
      calc
        ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (((Finset.range ℓ).filter (P_forbid ℓ)).card : ℝ)
            = ∑ _m ∈ D, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm_dvd : m ∣ ∏ r ∈ P_set, r := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
              have hsub := (prod_primeFactors_eq_self_of_dvd_prod_primes_sbt hP_pr hm_dvd).2.1
              have h1 : ∏ ℓ ∈ m.primeFactors, (((Finset.range ℓ).filter (P_forbid ℓ)).card : ℝ) =
                  ∏ _ℓ ∈ m.primeFactors, (1 : ℝ) :=
                Finset.prod_congr rfl fun ℓ hℓ ↦ by rw [hω_one ℓ (hsub hℓ), Nat.cast_one]
              rw [h1, Finset.prod_const_one]
        _ = (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hD_card_le : D.card ≤ z := by
      have hsub : D ⊆ Finset.Icc 1 z := fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hm_div, hmz⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm_div, hmz⟩
      calc D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
        _ = z := by rw [Nat.card_Icc]; omega
    rw [hL_eq, herr_eq] at hsieve
    set L_val : ℝ := ∑ m ∈ D, ∏ ℓ ∈ m.primeFactors, (1 : ℝ) / ((ℓ : ℝ) - 1)
    have hL_lb : ((d.totient : ℝ) / (d : ℝ)) * Real.log ((z : ℝ) + 1) ≤ L_val :=
      selberg_L_mod_one_lower_sbt hd hz1
    have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_lb_pos : 0 < ((d.totient : ℝ) / (d : ℝ)) * Real.log ((z : ℝ) + 1) := by positivity
    have hXd_le_Y : (X : ℝ) * (d : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast (show X * d ≤ Y by dsimp only [X]; rw [mul_comm]; exact Nat.mul_div_le Y d)
    have hXtot_le_Y : (X : ℝ) * (d.totient : ℝ) ≤ (Y : ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le d) hX_posR.le).trans hXd_le_Y
    have hmain : (X : ℝ) / L_val ≤
        3 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) := by
      calc
        (X : ℝ) / L_val
            ≤ (X : ℝ) / (((d.totient : ℝ) / (d : ℝ)) * Real.log ((z : ℝ) + 1)) :=
              div_le_div_of_nonneg_left hX_posR.le hL_lb_pos hL_lb
        _ = ((X : ℝ) * (d : ℝ)) / ((d.totient : ℝ) * Real.log ((z : ℝ) + 1)) := by
              field_simp [hd_pos.ne', htot_pos.ne', hlogz1_pos.ne']
        _ ≤ (Y : ℝ) / ((d.totient : ℝ) * Real.log ((z : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hXd_le_Y (by positivity)
        _ ≤ (Y : ℝ) / ((d.totient : ℝ) * (Real.log ((Y : ℝ) / (d : ℝ)) / 3)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity)
                (mul_le_mul_of_nonneg_left (by linarith) htot_pos.le)
        _ = 3 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) := by
              field_simp [htot_pos.ne', hlogYd_pos.ne']
    have herr : (z : ℝ) + (D.card : ℝ) ^ 2 ≤
        6 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) := by
      have hD_sq : (D.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hD_card_le) 2
      have hz_le_sq : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        nlinarith
      have hz3_le_XR : (z : ℝ) ^ 3 ≤ (X : ℝ) := by exact_mod_cast hz3_le_X
      rw [le_div_iff₀ (mul_pos htot_pos hlogYd_pos)]
      calc
        ((z : ℝ) + (D.card : ℝ) ^ 2) * ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ)))
            ≤ (2 * (z : ℝ) ^ 2) * ((d.totient : ℝ) * (3 * (z : ℝ))) := by
              refine mul_le_mul (by linarith)
                (mul_le_mul_of_nonneg_left (by linarith) htot_pos.le) (by positivity) (by positivity)
        _ = 6 * (z : ℝ) ^ 3 * (d.totient : ℝ) := by ring
        _ ≤ 6 * (X : ℝ) * (d.totient : ℝ) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz3_le_XR (by norm_num : (0 : ℝ) ≤ 6))
                htot_pos.le
              linarith
        _ ≤ 6 * (Y : ℝ) := by linarith
    have hS_R : (S.card : ℝ) ≤ (z : ℝ) + (A_sift.card : ℝ) := by
      have hnat : S.card ≤ z + A_sift.card := by omega
      exact_mod_cast hnat
    have hsieve' : (A_sift.card : ℝ) ≤ (X : ℝ) / L_val + (D.card : ℝ) ^ 2 := hsieve
    have hsum9 :
        3 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) +
        6 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) =
        9 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) := by ring
    linarith
  have hpart2 : Y < 2 * d →
      ((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card ≤ 1 := by
    intro hY_lt
    refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁Icc, hp₁_pr, hd₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂Icc, hp₂_pr, hd₂⟩
    have hp₁Y : p₁ ≤ Y := (Finset.mem_Icc.mp hp₁Icc).2
    have hp₂Y : p₂ ≤ Y := (Finset.mem_Icc.mp hp₂Icc).2
    rcases hd₁ with ⟨k₁, hk₁⟩
    rcases hd₂ with ⟨k₂, hk₂⟩
    have hp₁2 : 2 ≤ p₁ := hp₁_pr.two_le
    have hp₂2 : 2 ≤ p₂ := hp₂_pr.two_le
    have hk₁_eq : k₁ = 1 := by
      have hge1 : 1 ≤ k₁ := by
        by_contra h0; have : k₁ = 0 := by omega
        rw [this, mul_zero] at hk₁; omega
      have hlt2 : k₁ < 2 := by
        by_contra hge2; push Not at hge2
        have : 2 * d ≤ d * k₁ := by nlinarith
        omega
      omega
    have hk₂_eq : k₂ = 1 := by
      have hge1 : 1 ≤ k₂ := by
        by_contra h0; have : k₂ = 0 := by omega
        rw [this, mul_zero] at hk₂; omega
      have hlt2 : k₂ < 2 := by
        by_contra hge2; push Not at hge2
        have : 2 * d ≤ d * k₂ := by nlinarith
        omega
      omega
    rw [hk₁_eq, mul_one] at hk₁
    rw [hk₂_eq, mul_one] at hk₂
    omega
  refine ⟨hpart1, hpart2, fun hY16 hd_le ↦ ?_⟩
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hY14_ge2 : (2 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) := by
    have h16 : ((16 : ℝ)) ^ ((1 : ℝ) / 4) = 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h16]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hY16) (by norm_num)
  have h2dY : 2 * d ≤ Y := by
    have hR : (2 : ℝ) * (d : ℝ) ≤ (Y : ℝ) := calc
      (2 : ℝ) * (d : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((3 : ℝ) / 4) :=
        mul_le_mul hY14_ge2 hd_le hd_pos.le (by positivity)
      _ = (Y : ℝ) ^ ((1 : ℝ) / 4 + 3 / 4) := (Real.rpow_add hY_pos _ _).symm
      _ = (Y : ℝ) := by norm_num
    exact_mod_cast hR
  have hYd_ge : (Y : ℝ) ^ ((1 : ℝ) / 4) ≤ (Y : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc
      (Y : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ)
          ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((3 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (Y : ℝ) ^ ((1 : ℝ) / 4 + 3 / 4) := (Real.rpow_add hY_pos _ _).symm
      _ = (Y : ℝ) := by norm_num
  have hlog_ge : (1 / 4 : ℝ) * Real.log (Y : ℝ) ≤ Real.log ((Y : ℝ) / (d : ℝ)) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hYd_ge
    rw [Real.log_rpow hY_pos] at h
    linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  calc
    (((Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1)).card : ℝ)
        ≤ 9 * (Y : ℝ) / ((d.totient : ℝ) * Real.log ((Y : ℝ) / (d : ℝ))) := hpart1 h2dY
    _ ≤ 9 * (Y : ℝ) / ((d.totient : ℝ) * ((1 / 4 : ℝ) * Real.log (Y : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge htot_pos.le)
    _ = 36 * (Y : ℝ) / ((d.totient : ℝ) * Real.log (Y : ℝ)) := by
          field_simp [htot_pos.ne', hlogY_pos.ne']; ring

/-! ### Block 2 — Pure-Real Cyclotomic Bound & `log Y`-Free `reducedTau` Radical Splitting -/

private theorem eval_cyclotomic_prod_sbt {n q : ℕ} (hn : 0 < n) :
    ∏ c ∈ n.divisors, (Polynomial.cyclotomic c ℤ).eval (q : ℤ) = (q : ℤ) ^ n - 1 := by
  have hpoly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  have heval := congrArg (Polynomial.evalRingHom (q : ℤ)) hpoly
  simp only [map_prod, map_sub, map_pow, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X] at heval
  exact heval

private theorem sum_inv_three_pow_Icc_le_half_sbt (d : ℕ) :
    ∑ c ∈ Finset.Icc 1 d, ((1 : ℝ) / 3) ^ c ≤ (1 : ℝ) / 2 := by
  have hid : ∀ m : ℕ,
      (∑ c ∈ Finset.Icc 1 m, ((1 : ℝ) / 3) ^ c) + ((1 : ℝ) / 2) * ((1 : ℝ) / 3) ^ m = (1 : ℝ) / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, zero_add,
        pow_zero, mul_one]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, pow_succ]
      linarith
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) * ((1 : ℝ) / 3) ^ d := by positivity
  linarith [hid d]

/-- **Pure-real cyclotomic bound (ZERO `ℂ`, pure Möbius inversion on `log |·|`)**:
for all `1 ≤ d` and `3 ≤ q`,
`(Polynomial.cyclotomic d ℤ).eval (q : ℤ) ≠ 0` and
`Real.log (|(Polynomial.cyclotomic d ℤ).eval (q : ℤ)| : ℝ) ≤ 2 * φ(d) * log q`. -/
theorem log_abs_eval_cyclotomic_le_two_totient_log {d q : ℕ} (hd : 1 ≤ d) (hq : 3 ≤ q) :
    (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ≠ 0 ∧
    Real.log |(((Polynomial.cyclotomic d ℤ).eval (q : ℤ) : ℤ) : ℝ)| ≤
      2 * (d.totient : ℝ) * Real.log (q : ℝ) := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_posR : (0 : ℝ) < (q : ℝ) := by linarith
  have hphi_ne0 : ∀ c : ℕ, 0 < c → (Polynomial.cyclotomic c ℤ).eval (q : ℤ) ≠ 0 := by
    intro c hc hzero
    have hprod := eval_cyclotomic_prod_sbt (n := c) (q := q) hc
    have hmem : c ∈ c.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hc.ne'⟩
    have h0 : ∏ k ∈ c.divisors, (Polynomial.cyclotomic k ℤ).eval (q : ℤ) = 0 :=
      Finset.prod_eq_zero hmem hzero
    rw [h0] at hprod
    have hpow : (3 : ℤ) ≤ (q : ℤ) ^ c := by
      have hnat : 3 ≤ q ^ c := le_trans hq (Nat.le_self_pow hc.ne' q)
      exact_mod_cast hnat
    omega
  refine ⟨hphi_ne0 d (by omega), ?_⟩
  let f : ℕ → ℝ := fun c ↦ Real.log |(((Polynomial.cyclotomic c ℤ).eval (q : ℤ) : ℤ) : ℝ)|
  let g : ℕ → ℝ := fun n ↦ Real.log ((q : ℝ) ^ n - 1)
  have hsum_fg : ∀ n : ℕ, n > 0 → ∑ c ∈ n.divisors, f c = g n := by
    intro n hn
    have hprod := eval_cyclotomic_prod_sbt (n := n) (q := q) hn
    have hprodR : ∏ c ∈ n.divisors, |(((Polynomial.cyclotomic c ℤ).eval (q : ℤ) : ℤ) : ℝ)| =
        (q : ℝ) ^ n - 1 := by
      have hcast : ∏ c ∈ n.divisors, (((Polynomial.cyclotomic c ℤ).eval (q : ℤ) : ℤ) : ℝ) =
          (q : ℝ) ^ n - 1 := by
        have h := congrArg (fun x : ℤ ↦ (x : ℝ)) hprod
        simpa only [Int.cast_prod, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one] using h
      have habs := congrArg abs hcast
      rw [Finset.abs_prod] at habs
      have hpos : (0 : ℝ) < (q : ℝ) ^ n - 1 := by
        have h3 : (3 : ℝ) ≤ (q : ℝ) ^ n := by
          have : 3 ≤ q ^ n := le_trans hq (Nat.le_self_pow hn.ne' q)
          exact_mod_cast this
        linarith
      rw [abs_of_pos hpos] at habs
      exact habs
    dsimp only [f, g]
    rw [← hprodR, Real.log_prod]
    intro c hc
    have hc_pos : 0 < c := Nat.pos_of_mem_divisors hc
    have hne : (((Polynomial.cyclotomic c ℤ).eval (q : ℤ) : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (hphi_ne0 c hc_pos)
    exact abs_ne_zero.mpr hne
  have hmob_f := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum_fg) d (by omega)
  have hsum_tot : ∀ n : ℕ, n > 0 → ∑ c ∈ n.divisors, (c.totient : ℝ) = (n : ℝ) := by
    intro n _
    have h := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.sum_totient n)
    simpa only [Nat.cast_sum] using h
  have hmob_tot := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum_tot) d (by omega)
  have hsplit_g : ∀ x ∈ d.divisorsAntidiagonal,
      g x.2 = (x.2 : ℝ) * Real.log (q : ℝ) + Real.log (1 - 1 / (q : ℝ) ^ x.2) := by
    intro x hx
    have hx2_pos : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hqpow_ge3 : (3 : ℝ) ≤ (q : ℝ) ^ x.2 := by
      have : 3 ≤ q ^ x.2 := le_trans hq (Nat.le_self_pow hx2_pos.ne' q)
      exact_mod_cast this
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ x.2 := by linarith
    have hsub_pos : (0 : ℝ) < 1 - 1 / (q : ℝ) ^ x.2 := by
      rw [sub_pos, div_lt_one hqpow_pos]; linarith
    have hfact : (q : ℝ) ^ x.2 - 1 = (q : ℝ) ^ x.2 * (1 - 1 / (q : ℝ) ^ x.2) := by
      field_simp [hqpow_pos.ne']
    dsimp only [g]
    rw [hfact, Real.log_mul hqpow_pos.ne' hsub_pos.ne', Real.log_pow]
  have hfd_eq : f d = (d.totient : ℝ) * Real.log (q : ℝ) +
      ∑ x ∈ d.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2) := by
    rw [← hmob_f]
    have h1 : ∑ x ∈ d.divisorsAntidiagonal,
        ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * g x.2 =
      ∑ x ∈ d.divisorsAntidiagonal,
        (((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (x.2 : ℝ) * Real.log (q : ℝ) +
          ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hsplit_g x hx]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hmob_tot]
  have herr_term : ∀ x ∈ d.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2) ≤
        ((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ x.2 := by
    intro x hx
    have hx2_pos : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hqpow_ge3 : (3 : ℝ) ≤ (q : ℝ) ^ x.2 := by
      have : 3 ≤ q ^ x.2 := le_trans hq (Nat.le_self_pow hx2_pos.ne' q)
      exact_mod_cast this
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ x.2 := by linarith
    have hqsub_pos : (0 : ℝ) < (q : ℝ) ^ x.2 - 1 := by linarith
    have h1sub_pos : (0 : ℝ) < 1 - 1 / (q : ℝ) ^ x.2 := by
      rw [sub_pos, div_lt_one hqpow_pos]; linarith
    have hlog_neg : Real.log (1 - 1 / (q : ℝ) ^ x.2) ≤ 0 := by
      have h0 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ x.2 := by positivity
      exact Real.log_nonpos h1sub_pos.le (by linarith)
    have hmob_ge : (-1 : ℝ) ≤ ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) := by
      have habs : |((ArithmeticFunction.moebius x.1 : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := x.1)
      exact (abs_le.mp habs).1
    have hstep1 : ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2) ≤
        -Real.log (1 - 1 / (q : ℝ) ^ x.2) := by nlinarith
    have hstep2 : -Real.log (1 - 1 / (q : ℝ) ^ x.2) ≤ 1 / ((q : ℝ) ^ x.2 - 1) := by
      rw [← Real.log_inv]
      have hinv : (1 - 1 / (q : ℝ) ^ x.2)⁻¹ = 1 + 1 / ((q : ℝ) ^ x.2 - 1) := by
        field_simp [hqpow_pos.ne', hqsub_pos.ne']; ring
      rw [hinv]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((q : ℝ) ^ x.2 - 1))]
    have hstep3 : 1 / ((q : ℝ) ^ x.2 - 1) ≤ ((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ x.2 := by
      have h3pow : (3 : ℝ) ^ x.2 ≤ (q : ℝ) ^ x.2 := pow_le_pow_left₀ (by norm_num) hq3R x.2
      have h23 : ((2 : ℝ) / 3) * (3 : ℝ) ^ x.2 ≤ (q : ℝ) ^ x.2 - 1 := by linarith
      have h1 : 1 / ((q : ℝ) ^ x.2 - 1) ≤ 1 / (((2 : ℝ) / 3) * (3 : ℝ) ^ x.2) :=
        one_div_le_one_div_of_le (by positivity) h23
      have h2 : 1 / (((2 : ℝ) / 3) * (3 : ℝ) ^ x.2) = ((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ x.2 := by
        rw [one_div_pow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 3) x.2).ne']
      linarith
    linarith
  have herr_sum : ∑ x ∈ d.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2) ≤ (3 : ℝ) / 4 := by
    have hinj : Set.InjOn Prod.snd (d.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      intro x hx y hy heq
      have hx' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hx)
      have hy' := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_coe.mp hy)
      have hpos : 0 < x.2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
      have hfst : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos (by rw [hx'.1, ← hy'.1, heq])
      exact Prod.ext hfst heq
    have himg_sub : d.divisorsAntidiagonal.image Prod.snd ⊆ Finset.Icc 1 d := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
      have hdiv := Nat.snd_mem_divisors_of_mem_antidiagonal hx
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv,
        Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hdiv).1⟩
    calc
      ∑ x ∈ d.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * Real.log (1 - 1 / (q : ℝ) ^ x.2)
          ≤ ∑ x ∈ d.divisorsAntidiagonal, (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ x.2) :=
            Finset.sum_le_sum herr_term
      _ = ∑ c ∈ d.divisorsAntidiagonal.image Prod.snd, (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ c) := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ c ∈ Finset.Icc 1 d, (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ c) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
      _ = ((3 : ℝ) / 2) * ∑ c ∈ Finset.Icc 1 d, ((1 : ℝ) / 3) ^ c := (Finset.mul_sum ..).symm
      _ ≤ ((3 : ℝ) / 2) * ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (sum_inv_three_pow_Icc_le_half_sbt d) (by norm_num)
      _ = (3 : ℝ) / 4 := by norm_num
  have hphi_ge1 : (1 : ℝ) ≤ (d.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < d))
  have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) hq3R)
  have h34_le : (3 : ℝ) / 4 ≤ (d.totient : ℝ) * Real.log (q : ℝ) := by nlinarith
  change f d ≤ 2 * (d.totient : ℝ) * Real.log (q : ℝ)
  linarith

private theorem prime_dvd_finset_prod_int_exists_sbt {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {r : ℕ} (hr : r.Prime) (hdvd : (r : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (r : ℤ) ∣ f i := by
  classical
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd (fun h ↦ hr_int.not_isUnit (isUnit_of_dvd_one h))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr_int.dvd_or_dvd hdvd with hra | hrs
    · exact ⟨a, Finset.mem_insert_self a s, hra⟩
    · rcases ih hrs with ⟨i, hi, hri⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem prod_primes_dvd_of_dvd_sbt {S : Finset ℕ} {M : ℕ}
    (hp : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ∣ M) : (∏ r ∈ S, r) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp r (Finset.mem_insert_of_mem hr))).mpr (fun h ↦ ha (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun r hr ↦ hp r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr)))

private theorem bucket_log_prod_bt_bounds_sbt {q L Y d : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : 2 ≤ L) (hY16 : 16 ≤ Y) (hd1 : 1 ≤ d)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    let T_d := (σ 1 (q ^ (L - 1))).primeFactors.filter
      (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = d)
    let P_d := ∏ r ∈ T_d, r
    Real.log (P_d : ℝ) ≤ 2 * (d.totient : ℝ) * Real.log (q : ℝ) ∧
    Real.log (P_d : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) ∧
    ((d : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4) →
      Real.log (P_d : ℝ) ≤ 36 * (Y : ℝ) / (d.totient : ℝ)) := by
  dsimp only
  set T_d := (σ 1 (q ^ (L - 1))).primeFactors.filter
    (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = d)
  set P_d := ∏ r ∈ T_d, r
  have hP_pos : 0 < P_d := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  -- Bound 1: `P_d ∣ |(Polynomial.cyclotomic d ℤ).eval (q : ℤ)|`
  have hcyc_ne0 : (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ≠ 0 :=
    (log_abs_eval_cyclotomic_le_two_totient_log hd1 hq3).1
  have hP_dvd_cyc : P_d ∣ ((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs := by
    refine prod_primes_dvd_of_dvd_sbt
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hndvd, hord⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_σ := Nat.dvd_of_mem_primeFactors hr_mem
    have hres := prime_mem_order_bucket_of_dvd_sigma hq hL hr_pr hr_dvd_σ hndvd
    have hr_dvd_qd : r ∣ q ^ d - 1 := hord ▸ hres.2.2.2.2.2
    have h1_le_qd : 1 ≤ q ^ d := Nat.one_le_pow d q hq.pos
    have hr_dvd_Z : (r : ℤ) ∣ (q : ℤ) ^ d - 1 := by
      have h := Int.natCast_dvd_natCast.mpr hr_dvd_qd
      simpa only [Nat.cast_sub h1_le_qd, Nat.cast_pow, Nat.cast_one] using h
    rw [← eval_cyclotomic_prod_sbt (by omega : 0 < d)] at hr_dvd_Z
    obtain ⟨c, hc_div, hr_dvd_c⟩ := prime_dvd_finset_prod_int_exists_sbt d.divisors _ hr_pr hr_dvd_Z
    have hc_pos : 0 < c := Nat.pos_of_mem_divisors hc_div
    have hc_le : c ≤ d := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hc_div).1
    have hc_eq_d : c = d := by
      by_contra hne
      have hc_lt : c < d := lt_of_le_of_ne hc_le hne
      have hphi_dvd : (Polynomial.cyclotomic c ℤ).eval (q : ℤ) ∣ (q : ℤ) ^ c - 1 := by
        rw [← eval_cyclotomic_prod_sbt hc_pos]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hc_pos.ne'⟩)
      have hr_dvd_qcZ : (r : ℤ) ∣ (q : ℤ) ^ c - 1 := dvd_trans hr_dvd_c hphi_dvd
      have h1_le_qc : 1 ≤ q ^ c := Nat.one_le_pow c q hq.pos
      have hr_dvd_qc : r ∣ q ^ c - 1 := by
        have h : (r : ℤ) ∣ ((q ^ c - 1 : ℕ) : ℤ) := by
          simpa only [Nat.cast_sub h1_le_qc, Nat.cast_pow, Nat.cast_one] using hr_dvd_qcZ
        exact Int.natCast_dvd_natCast.mp h
      have hpow1 : (q : ZMod r) ^ c = 1 := by
        have h0 : ((q ^ c - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd_qc
        rw [Nat.cast_sub h1_le_qc, Nat.cast_pow, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      have hd_dvd_c : d ∣ c := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
      have := Nat.le_of_dvd hc_pos hd_dvd_c
      omega
    subst hc_eq_d
    exact Int.natCast_dvd.mp hr_dvd_c
  have hbound1 : Real.log (P_d : ℝ) ≤ 2 * (d.totient : ℝ) * Real.log (q : ℝ) := by
    have hnat_pos : 0 < ((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs :=
      Int.natAbs_pos.mpr hcyc_ne0
    have hle : P_d ≤ ((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs :=
      Nat.le_of_dvd hnat_pos hP_dvd_cyc
    have hcast_abs : (((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs : ℝ) =
        |(((Polynomial.cyclotomic d ℤ).eval (q : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    calc
      Real.log (P_d : ℝ)
          ≤ Real.log ((((Polynomial.cyclotomic d ℤ).eval (q : ℤ)).natAbs : ℝ)) :=
            Real.log_le_log (Nat.cast_pos.mpr hP_pos) (by exact_mod_cast hle)
      _ = Real.log |(((Polynomial.cyclotomic d ℤ).eval (q : ℤ) : ℤ) : ℝ)| := by rw [hcast_abs]
      _ ≤ 2 * (d.totient : ℝ) * Real.log (q : ℝ) :=
            (log_abs_eval_cyclotomic_le_two_totient_log hd1 hq3).2
  -- Common subset `T_d ⊆ {p ∈ Icc 1 Y | p.Prime ∧ d ∣ p - 1}`
  have hT_sub : T_d ⊆ (Finset.Icc 1 Y).filter (fun p ↦ p.Prime ∧ d ∣ p - 1) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hndvd, hord⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
    have hres := prime_mem_order_bucket_of_dvd_sigma hq hL hr_pr (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hr_pr.one_le, hSmooth r hr_mem⟩, hr_pr, hord ▸ hres.2.2.2.2.1⟩
  have hP_le_Ypow : P_d ≤ Y ^ T_d.card := by
    calc
      P_d = ∏ r ∈ T_d, r := rfl
      _ ≤ ∏ _r ∈ T_d, Y := Finset.prod_le_prod fun r hr ↦ hSmooth r (Finset.mem_filter.mp hr).1
      _ = Y ^ T_d.card := Finset.prod_const Y
  have hlogP_le_card : Real.log (P_d : ℝ) ≤ (T_d.card : ℝ) * Real.log (Y : ℝ) := by
    calc
      Real.log (P_d : ℝ) ≤ Real.log ((Y ^ T_d.card : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hP_pos) (by exact_mod_cast hP_le_Ypow)
      _ = (T_d.card : ℝ) * Real.log (Y : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
  -- Bound 2 (trivial counting): `T_d.card ≤ Y / d`
  have hcard_triv : T_d.card ≤ Y / d := by
    have hinj : T_d.card ≤ (Finset.Icc 1 (Y / d)).card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ (r - 1) / d) ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp (hT_sub (Finset.mem_coe.mp hr)) with ⟨hrIcc, hr_pr, hd_dvd⟩
        have hr2 := hr_pr.two_le
        have hrY := (Finset.mem_Icc.mp hrIcc).2
        have h1 : 1 ≤ (r - 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
        have h2 : (r - 1) / d ≤ Y / d := Nat.div_le_div_right (by omega)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
      · intro r₁ hr₁ r₂ hr₂ heq
        rcases Finset.mem_filter.mp (hT_sub (Finset.mem_coe.mp hr₁)) with ⟨_, hr₁_pr, hd₁⟩
        rcases Finset.mem_filter.mp (hT_sub (Finset.mem_coe.mp hr₂)) with ⟨_, hr₂_pr, hd₂⟩
        have h1 : d * ((r₁ - 1) / d) = r₁ - 1 := Nat.mul_div_cancel' hd₁
        have h2 : d * ((r₂ - 1) / d) = r₂ - 1 := Nat.mul_div_cancel' hd₂
        dsimp only at heq
        have hsub : r₁ - 1 = r₂ - 1 := by rw [← h1, ← h2, heq]
        have := hr₁_pr.two_le; have := hr₂_pr.two_le; omega
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hinj
  have hbound2 : Real.log (P_d : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) := by
    have hcardR : (T_d.card : ℝ) ≤ (Y : ℝ) / (d : ℝ) :=
      le_trans (by exact_mod_cast hcard_triv) Nat.cast_div_le
    exact hlogP_le_card.trans (mul_le_mul_of_nonneg_right hcardR hlogY_pos.le)
  -- Bound 3 (Brun–Titchmarsh): for `d ≤ Y^(3/4)`
  refine ⟨hbound1, hbound2, fun hd_le ↦ ?_⟩
  have hbt := (brun_titchmarsh_mod_one_elementary d Y hd1).2.2 hY16 hd_le
  have hcard_bt : (T_d.card : ℝ) ≤ 36 * (Y : ℝ) / ((d.totient : ℝ) * Real.log (Y : ℝ)) :=
    le_trans (by exact_mod_cast Finset.card_le_card hT_sub) hbt
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  calc
    Real.log (P_d : ℝ) ≤ (T_d.card : ℝ) * Real.log (Y : ℝ) := hlogP_le_card
    _ ≤ (36 * (Y : ℝ) / ((d.totient : ℝ) * Real.log (Y : ℝ))) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_bt hlogY_pos.le
    _ = 36 * (Y : ℝ) / (d.totient : ℝ) := by field_simp [htot_pos.ne', hlogY_pos.ne']

private theorem reducedTau_factorization_sbt {L : ℕ} (hL : 2 ≤ L) :
    ∃ p₀ a M : ℕ, p₀.Prime ∧ 1 ≤ a ∧ 1 ≤ M ∧ Nat.Coprime M p₀ ∧
      L = M * p₀ ^ a ∧ M.divisors.card = reducedTau L ∧
      ∀ d ∈ L.divisors, ∃ m ∈ M.divisors, ∃ j ∈ Finset.range (a + 1), d = m * p₀ ^ j := by
  have hL0 : L ≠ 0 := by omega
  have hne : L.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p₀, hp₀_mem, hp₀_sup⟩ :=
    Finset.exists_mem_eq_sup L.primeFactors hne (fun p ↦ L.factorization p)
  set a : ℕ := L.factorization p₀
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have ha1 : 1 ≤ a :=
    (hp₀_pr.dvd_iff_one_le_factorization hL0).mp (Nat.dvd_of_mem_primeFactors hp₀_mem)
  set M : ℕ := ∏ p ∈ L.primeFactors.erase p₀, p ^ L.factorization p
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  have hL_eq : L = M * p₀ ^ a := by
    have hprod : L = ∏ p ∈ L.primeFactors, p ^ L.factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hL0).symm
    rw [hprod, ← Finset.mul_prod_erase L.primeFactors (fun p ↦ p ^ L.factorization p) hp₀_mem,
      mul_comm]
  have hcop_M_p₀ : Nat.Coprime M p₀ := by
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    have hp_ne : p ≠ p₀ := Finset.ne_of_mem_erase hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact ((Nat.coprime_primes hp_pr hp₀_pr).mpr hp_ne).pow_left _
  have hM_pf : M.primeFactors = L.primeFactors.erase p₀ := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero hM_pos.ne', Finset.mem_erase,
      Nat.mem_primeFactors_of_ne_zero hL0]
    constructor
    · rintro ⟨hq_pr, hq_dvd_M⟩
      have hq_ne : q ≠ p₀ := fun h ↦ hp₀_pr.not_dvd_one
        (by rw [← hcop_M_p₀.gcd_eq_one]; exact Nat.dvd_gcd (h ▸ hq_dvd_M) dvd_rfl)
      exact ⟨hq_ne, hq_pr, dvd_trans hq_dvd_M ⟨p₀ ^ a, hL_eq⟩⟩
    · rintro ⟨hq_ne, hq_pr, hq_dvd_L⟩
      rw [hL_eq] at hq_dvd_L
      have hcop_q : Nat.Coprime q (p₀ ^ a) :=
        ((Nat.coprime_primes hq_pr hp₀_pr).mpr hq_ne).pow_right a
      exact ⟨hq_pr, hcop_q.dvd_of_dvd_mul_right hq_dvd_L⟩
  have hM_fact : ∀ q ∈ L.primeFactors.erase p₀, M.factorization q = L.factorization q := by
    intro q hq
    have hq_ne : q ≠ p₀ := Finset.ne_of_mem_erase hq
    have h1 := congrArg (fun x ↦ x.factorization q) hL_eq
    rw [Nat.factorization_mul hM_pos.ne' (pow_ne_zero a hp₀_pr.ne_zero), add_apply,
      hp₀_pr.factorization_pow, Finsupp.single_apply] at h1
    split_ifs at h1 with h
    · exact absurd h hq_ne
    · omega
  have hL_card : L.divisors.card = (a + 1) * M.divisors.card := by
    rw [Nat.card_divisors hL0, Nat.card_divisors hM_pos.ne',
      ← Finset.mul_prod_erase L.primeFactors (fun p ↦ L.factorization p + 1) hp₀_mem, hM_pf]
    congr 1
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hM_fact q hq]
  have hM_card : M.divisors.card = reducedTau L := by
    unfold reducedTau
    split_ifs with h
    · omega
    · rw [hp₀_sup, hL_card, mul_comm, Nat.mul_div_cancel _ (Nat.succ_pos a)]
  refine ⟨p₀, a, M, hp₀_pr, ha1, hM_pos, hcop_M_p₀, hL_eq, hM_card, fun d hd ↦ ?_⟩
  obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : d ≠ 0 := fun h0 ↦ hL0 (zero_dvd_iff.mp (h0 ▸ hd_dvd))
  set j : ℕ := d.factorization p₀
  have hj_le : j ≤ a := (Nat.factorization_le_iff_dvd hd0 hL0).mpr hd_dvd p₀
  have hpj_dvd : p₀ ^ j ∣ d := Nat.ordProj_dvd d p₀
  set m : ℕ := d / p₀ ^ j
  have hd_eq : d = m * p₀ ^ j := (Nat.div_mul_cancel hpj_dvd).symm
  have hm0 : m ≠ 0 := fun h0 ↦ hd0 (by rw [hd_eq, h0, zero_mul])
  have hp₀_ndvd_m : ¬ p₀ ∣ m := by
    intro hdvd
    have h1 : p₀ ^ (j + 1) ∣ d := by
      rw [hd_eq, pow_succ]
      rcases hdvd with ⟨w, hw⟩
      exact ⟨w, by rw [hw]; ring⟩
    have h2 := (hp₀_pr.pow_dvd_iff_le_factorization hd0).mp h1
    omega
  have hcop_m : Nat.Coprime m (p₀ ^ a) :=
    (hp₀_pr.coprime_iff_not_dvd.mpr hp₀_ndvd_m).symm.pow_right a
  have hm_dvd_M : m ∣ M :=
    hcop_m.dvd_of_dvd_mul_right (hL_eq ▸ dvd_trans ⟨p₀ ^ j, hd_eq⟩ hd_dvd)
  exact ⟨m, Nat.mem_divisors.mpr ⟨hm_dvd_M, hM_pos.ne'⟩, j, Finset.mem_range.mpr (by omega), hd_eq⟩

private theorem sum_biUnion_le_of_nonneg_sbt {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, g b ≤ (∑ b ∈ t a, g b) + ∑ b ∈ s.biUnion t, g b := by
      have hadd := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, g b := Finset.sum_nonneg fun b _ ↦ hg b
      linarith
    linarith

private theorem prod_biUnion_le_prod_sbt {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) (hf : ∀ a ∈ s, ∀ b ∈ t a, 1 ≤ f b) :
    ∏ b ∈ s.biUnion t, f b ≤ ∏ a ∈ s, ∏ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hs_one : ∀ x ∈ s, ∀ b ∈ t x, 1 ≤ f b := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hinter_ge1 : 1 ≤ ∏ b ∈ t a ∩ s.biUnion t, f b :=
      Finset.one_le_prod fun b hb ↦ hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1
    have hunion : ∏ b ∈ t a ∪ s.biUnion t, f b ≤ (∏ b ∈ t a, f b) * ∏ b ∈ s.biUnion t, f b := by
      have hmul := Finset.prod_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      calc
        ∏ b ∈ t a ∪ s.biUnion t, f b
            ≤ (∏ b ∈ t a ∪ s.biUnion t, f b) * ∏ b ∈ t a ∩ s.biUnion t, f b :=
              Nat.le_mul_of_pos_right _ hinter_ge1
        _ = (∏ b ∈ t a, f b) * ∏ b ∈ s.biUnion t, f b := hmul
    exact hunion.trans (Nat.mul_le_mul_left _ (ih hs_one))

private theorem geom_sum_inv_pow_le_two_sbt {r : ℝ} (hr : 2 ≤ r) (m : ℕ) :
    ∑ t ∈ Finset.range m, ((1 : ℝ) / r) ^ t ≤ 2 := by
  have hhalf : ∀ k : ℕ, (∑ t ∈ Finset.range k, ((1 : ℝ) / 2) ^ t) + 2 * ((1 : ℝ) / 2) ^ k = 2 := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  have hinv_le : (1 : ℝ) / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
  have hsum_le : ∑ t ∈ Finset.range m, ((1 : ℝ) / r) ^ t ≤
      ∑ t ∈ Finset.range m, ((1 : ℝ) / 2) ^ t :=
    Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (by positivity) hinv_le t
  have hnn : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ m := by positivity
  linarith [hhalf m]

/-- **`log Y`-Free `reducedTau` Radical Splitting via Selberg Brun–Titchmarsh**:
for every prime `q ≥ 3`, `2 ≤ L`, `16 ≤ Y`, `q ≤ Y`, and `Y`-smooth `σ 1 (q ^ (L - 1))`,
`log rad(σ₁(q^{L-1})) ≤ log L + 51 * reducedTau L * √(Y * log q)`. -/
theorem log_radical_sigma_prime_pow_le_reduced_tau_bt {q L Y : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : 2 ≤ L) (hY16 : 16 ≤ Y) (_hqY : q ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  set S := (σ 1 (q ^ (L - 1))).primeFactors
  set S_bad := S.filter (fun r ↦ r ∣ L)
  set S_good := S.filter (fun r ↦ ¬ r ∣ L)
  have hrad_split : radical (σ 1 (q ^ (L - 1))) = (∏ r ∈ S_bad, r) * (∏ r ∈ S_good, r) := by
    unfold radical
    exact (Finset.prod_filter_mul_prod_filter_not S (fun r ↦ r ∣ L) id).symm
  have hbad_pos : 0 < ∏ r ∈ S_bad, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hgood_pos : 0 < ∏ r ∈ S_good, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hbad_le_L : ∏ r ∈ S_bad, r ≤ L := by
    have hsub : S_bad ⊆ L.primeFactors := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_dvd⟩
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr
        ⟨Nat.prime_of_mem_primeFactors hr_mem, hr_dvd⟩
    have hle_rad : ∏ r ∈ S_bad, r ≤ radical L :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact hle_rad.trans (Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1)
  have hlog_bad : Real.log ((∏ r ∈ S_bad, r : ℕ) : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hbad_pos) (by exact_mod_cast hbad_le_L)
  let T : ℕ → Finset ℕ := fun d ↦
    S.filter (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = d)
  have hcover : S_good ⊆ L.divisors.biUnion T := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_mem, hndvd⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
    have hres := prime_mem_order_bucket_of_dvd_sigma hq hL hr_pr (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
    exact Finset.mem_biUnion.mpr ⟨orderOf (q : ZMod r),
      Nat.mem_divisors.mpr ⟨hres.2.2.2.1, by omega⟩,
      Finset.mem_filter.mpr ⟨hr_mem, hndvd, rfl⟩⟩
  have hgood_le_prod : ∏ r ∈ S_good, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r := by
    have h1 : ∏ r ∈ S_good, r ≤ ∏ r ∈ L.divisors.biUnion T, r :=
      Finset.prod_le_prod_of_subset_of_one_le hcover fun r hr _ ↦ by
        rcases Finset.mem_biUnion.mp hr with ⟨_, _, hrT⟩
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrT).1).one_le
    have h2 : ∏ r ∈ L.divisors.biUnion T, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r :=
      prod_biUnion_le_prod_sbt L.divisors T id fun _ _ r hr ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).one_le
    exact h1.trans h2
  have hbucket_pos : ∀ d : ℕ, 0 < ∏ r ∈ T d, r := fun d ↦
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  -- Per-bucket bound `g d` split into Zone 1 (`d ≤ Y^(3/4)`) and Zone 2 (`d > Y^(3/4)`)
  let g : ℕ → ℝ := fun d ↦
    if (d : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4) then
      min (2 * (d.totient : ℝ) * Real.log (q : ℝ)) (36 * (Y : ℝ) / (d.totient : ℝ))
    else
      ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ)
  have hg_nn : ∀ d : ℕ, 0 ≤ g d := fun d ↦ by
    dsimp only [g]; split_ifs
    · exact le_min (by positivity) (by positivity)
    · positivity
  have hlog_bucket_le : ∀ d ∈ L.divisors, Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) ≤ g d := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    obtain ⟨hb1, hb2, hb3⟩ := bucket_log_prod_bt_bounds_sbt hq hq3 hL hY16 hd1 hSmooth
    dsimp only [g]
    split_ifs with hle
    · exact le_min hb1 (hb3 hle)
    · exact hb2
  -- Factor `L = M * p₀ ^ a` and bound each `m ∈ M.divisors` fiber by `51 * √(Y * log q)`
  obtain ⟨p₀, a, M, hp₀_pr, ha1, _, hcop_M_p₀, _, hM_card, hdecomp⟩ := reducedTau_factorization_sbt hL
  have hsub_div : L.divisors ⊆
      M.divisors.biUnion (fun m ↦ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j)) := by
    intro d hd
    obtain ⟨m, hm, j, hj, hd_eq⟩ := hdecomp d hd
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨j, hj, hd_eq.symm⟩⟩
  have hsqrt72_le : Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) ≤
      (17 / 2 : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    have h72 : (72 : ℝ) ≤ (17 / 2 : ℝ) ^ 2 := by norm_num
    have hmul : 72 * (Y : ℝ) * Real.log (q : ℝ) ≤
        ((17 / 2 : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul_of_nonneg_right h72 (mul_nonneg hY_pos.le hlogq_pos.le)
      linarith
    calc
      Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ))
          ≤ Real.sqrt (((17 / 2 : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hmul
      _ = (17 / 2 : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) :=
            Real.sqrt_sq (by positivity)
  have hzone2_cap : 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) * Real.log (Y : ℝ) ≤
      4 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    have hY14_pos : (0 : ℝ) < (Y : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hY_pos _
    have hlog_Y14 : Real.log (Y : ℝ) ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := log_le_half_self_sbt hY14_pos
      rw [Real.log_rpow hY_pos] at h1
      linarith
    have hY12 : (Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (Y : ℝ) := by
      rw [← Real.rpow_add hY_pos, Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hsqrtY_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hY_pos.le hlogq_gt1.le)
    calc
      2 * (Y : ℝ) ^ ((1 : ℝ) / 4) * Real.log (Y : ℝ)
          ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) * (2 * (Y : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlog_Y14 (by positivity)
      _ = 4 * ((Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 4 * Real.sqrt (Y : ℝ) := by rw [hY12]
      _ ≤ 4 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrtY_le (by norm_num)
  have hfiber_le : ∀ m ∈ M.divisors,
      ∑ j ∈ Finset.range (a + 1), g (m * p₀ ^ j) ≤
        51 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    intro m hm
    have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
    have hm_dvd_M : m ∣ M := (Nat.mem_divisors.mp hm).1
    have hcop_m_p₀ : Nat.Coprime m p₀ := hcop_M_p₀.coprime_dvd_left hm_dvd_M
    have hmtot_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
    set J := Finset.range (a + 1)
    set J₁ := J.filter (fun j ↦ ((m * p₀ ^ j : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4))
    set J₂ := J.filter (fun j ↦ ¬ ((m * p₀ ^ j : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4))
    have hJ_split : ∑ j ∈ J, g (m * p₀ ^ j) =
        (∑ j ∈ J₁, g (m * p₀ ^ j)) + (∑ j ∈ J₂, g (m * p₀ ^ j)) :=
      (Finset.sum_filter_add_sum_filter_not J _ (fun j ↦ g (m * p₀ ^ j))).symm
    -- Zone 1 (`j ∈ J₁`): `j = 0` term plus `j = t + 1` geometric sum via `geom_sum_min_prime_pow_le_four_sqrt`
    have hJ₁_le : ∑ j ∈ J₁, g (m * p₀ ^ j) ≤
        5 * Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) := by
      let h1 : ℕ → ℝ := fun j ↦
        min (2 * ((m * p₀ ^ j).totient : ℝ) * Real.log (q : ℝ))
          (36 * (Y : ℝ) / ((m * p₀ ^ j).totient : ℝ))
      have hh1_nn : ∀ j : ℕ, 0 ≤ h1 j := fun j ↦ le_min (by positivity) (by positivity)
      have hJ₁_eq : ∑ j ∈ J₁, g (m * p₀ ^ j) = ∑ j ∈ J₁, h1 j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [g, h1]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_filter.mp hj).2 h
      have hJ₁_sub_J : J₁ ⊆ J := Finset.filter_subset _ _
      have hsum_J : ∑ j ∈ J, h1 j ≤ 5 * Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) := by
        rw [Finset.sum_range_succ']
        -- Term `j = 0`:
        have h0_le : h1 0 ≤ Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) := by
          dsimp only [h1]
          rw [pow_zero, mul_one]
          have ha_pos : 0 < 2 * (m.totient : ℝ) * Real.log (q : ℝ) := by positivity
          have hb_pos : 0 < 36 * (Y : ℝ) / (m.totient : ℝ) := by positivity
          have hsq : (min (2 * (m.totient : ℝ) * Real.log (q : ℝ))
              (36 * (Y : ℝ) / (m.totient : ℝ))) ^ 2 ≤ 72 * (Y : ℝ) * Real.log (q : ℝ) := by
            have h1' : min (2 * (m.totient : ℝ) * Real.log (q : ℝ))
                (36 * (Y : ℝ) / (m.totient : ℝ)) ≤ 2 * (m.totient : ℝ) * Real.log (q : ℝ) := min_le_left _ _
            have h2' : min (2 * (m.totient : ℝ) * Real.log (q : ℝ))
                (36 * (Y : ℝ) / (m.totient : ℝ)) ≤ 36 * (Y : ℝ) / (m.totient : ℝ) := min_le_right _ _
            have hprod := mul_le_mul h1' h2' (le_min ha_pos.le hb_pos.le) ha_pos.le
            have hcancel : (2 * (m.totient : ℝ) * Real.log (q : ℝ)) *
                (36 * (Y : ℝ) / (m.totient : ℝ)) = 72 * (Y : ℝ) * Real.log (q : ℝ) := by
              field_simp [hmtot_pos.ne']; ring
            rw [sq]; linarith
          exact (Real.le_sqrt (le_min ha_pos.le hb_pos.le) (by positivity)).mpr hsq
        -- Terms `j = t + 1` (`t ∈ range a`):
        have hp₀1_pos : (0 : ℝ) < ((p₀ - 1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp₀_pr.one_lt)
        set A_m : ℝ := 2 * (m.totient : ℝ) * ((p₀ - 1 : ℕ) : ℝ) * Real.log (q : ℝ)
        set B_m : ℝ := 36 * (Y : ℝ) / ((m.totient : ℝ) * ((p₀ - 1 : ℕ) : ℝ))
        have hAm_pos : 0 < A_m := by positivity
        have hBm_pos : 0 < B_m := by positivity
        have hsucc_eq : ∑ t ∈ Finset.range a, h1 (t + 1) =
            ∑ t ∈ Finset.range ((a - 1) + 1),
              min (((p₀ : ℝ) ^ t) * A_m) (B_m / ((p₀ : ℝ) ^ t)) := by
          rw [Nat.sub_add_cancel ha1]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          dsimp only [h1, A_m, B_m]
          have htot_eq : ((m * p₀ ^ (t + 1)).totient : ℝ) =
              (m.totient : ℝ) * ((p₀ - 1 : ℕ) : ℝ) * (p₀ : ℝ) ^ t := by
            rw [Nat.totient_mul (hcop_m_p₀.pow_right (t + 1)),
              Nat.totient_prime_pow_succ hp₀_pr t]
            push_cast; ring
          rw [htot_eq]
          congr 1
          · ring
          · rw [div_div]
        have hsucc_le : ∑ t ∈ Finset.range a, h1 (t + 1) ≤
            4 * Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) := by
          rw [hsucc_eq]
          have hgeom := geom_sum_min_prime_pow_le_four_sqrt hp₀_pr (a - 1) hAm_pos hBm_pos
          have hAB : A_m * B_m = 72 * (Y : ℝ) * Real.log (q : ℝ) := by
            dsimp only [A_m, B_m]
            field_simp [hmtot_pos.ne', hp₀1_pos.ne']; ring
          rw [hAB] at hgeom
          exact hgeom
        linarith
      rw [hJ₁_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hJ₁_sub_J fun j _ _ ↦ hh1_nn j).trans hsum_J
    -- Zone 2 (`j ∈ J₂`): geometric decay bounded by `2 * Y^(1/4) * log Y ≤ 4 * √(Y * log q)`
    have hJ₂_le : ∑ j ∈ J₂, g (m * p₀ ^ j) ≤ 4 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
      by_cases hne : J₂.Nonempty
      · set j₂ := J₂.min' hne
        have hj₂_mem : j₂ ∈ J₂ := Finset.min'_mem J₂ hne
        have hj₂_gt : (Y : ℝ) ^ ((3 : ℝ) / 4) < ((m * p₀ ^ j₂ : ℕ) : ℝ) :=
          lt_of_not_ge (Finset.mem_filter.mp hj₂_mem).2
        have hd₂_pos : (0 : ℝ) < ((m * p₀ ^ j₂ : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hm_pos (pow_pos hp₀_pr.pos j₂))
        have hYdiv_le : (Y : ℝ) / ((m * p₀ ^ j₂ : ℕ) : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : (Y : ℝ) / ((m * p₀ ^ j₂ : ℕ) : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ ((3 : ℝ) / 4) :=
            div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hY_pos _) hj₂_gt.le
          have h2 : (Y : ℝ) / (Y : ℝ) ^ ((3 : ℝ) / 4) = (Y : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [div_eq_iff (Real.rpow_pos_of_pos hY_pos _).ne', ← Real.rpow_add hY_pos]
            norm_num
          linarith
        have hJ₂_sub : J₂ ⊆ (Finset.range (a + 1)).image (fun t ↦ j₂ + t) := by
          intro j hj
          have hj_ge : j₂ ≤ j := Finset.min'_le J₂ j hj
          have hj_lt : j < a + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          exact Finset.mem_image.mpr ⟨j - j₂, Finset.mem_range.mpr (by omega), by omega⟩
        have hinj : Set.InjOn (fun t : ℕ ↦ j₂ + t) (Finset.range (a + 1) : Set ℕ) :=
          fun _ _ _ _ h ↦ Nat.add_left_cancel h
        have hp₀_posR : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_pr.pos
        have hsum_J₂ : ∑ j ∈ J₂, g (m * p₀ ^ j) ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) * Real.log (Y : ℝ) := by
          calc
            ∑ j ∈ J₂, g (m * p₀ ^ j)
                = ∑ j ∈ J₂, (((Y : ℝ) / ((m * p₀ ^ j : ℕ) : ℝ)) * Real.log (Y : ℝ)) := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  dsimp only [g]
                  exact ite_eq_right (fun hle ↦ absurd hle (Finset.mem_filter.mp hj).2)
            _ ≤ ∑ j ∈ (Finset.range (a + 1)).image (fun t ↦ j₂ + t),
                  (((Y : ℝ) / ((m * p₀ ^ j : ℕ) : ℝ)) * Real.log (Y : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hJ₂_sub fun _ _ _ ↦ by positivity
            _ = ∑ t ∈ Finset.range (a + 1),
                  (((Y : ℝ) / ((m * p₀ ^ (j₂ + t) : ℕ) : ℝ)) * Real.log (Y : ℝ)) :=
                  Finset.sum_image hinj
            _ = (((Y : ℝ) / ((m * p₀ ^ j₂ : ℕ) : ℝ)) * Real.log (Y : ℝ)) *
                  ∑ t ∈ Finset.range (a + 1), ((1 : ℝ) / (p₀ : ℝ)) ^ t := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ ↦ ?_
                  rw [pow_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, one_div_pow]
                  have hd₂' : ((m * p₀ ^ j₂ : ℕ) : ℝ) = (m : ℝ) * (p₀ : ℝ) ^ j₂ := by
                    rw [Nat.cast_mul, Nat.cast_pow]
                  rw [hd₂']
                  field_simp [(Nat.cast_pos.mpr hm_pos).ne', (pow_pos hp₀_posR j₂).ne',
                    (pow_pos hp₀_posR t).ne']
            _ ≤ (((Y : ℝ) / ((m * p₀ ^ j₂ : ℕ) : ℝ)) * Real.log (Y : ℝ)) * 2 :=
                  mul_le_mul_of_nonneg_left
                    (geom_sum_inv_pow_le_two_sbt (by exact_mod_cast hp₀_pr.two_le) (a + 1))
                    (by positivity)
            _ ≤ ((Y : ℝ) ^ ((1 : ℝ) / 4) * Real.log (Y : ℝ)) * 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hYdiv_le hlogY_pos.le) (by norm_num)
            _ = 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) * Real.log (Y : ℝ) := by ring
        exact hsum_J₂.trans hzone2_cap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have h46 : 5 * Real.sqrt (72 * (Y : ℝ) * Real.log (q : ℝ)) +
        4 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) ≤
        51 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
      have hnn : 0 ≤ Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := Real.sqrt_nonneg _
      linarith
    linarith
  have hsum_div : ∑ d ∈ L.divisors, g d ≤
      51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    calc
      ∑ d ∈ L.divisors, g d
          ≤ ∑ d ∈ M.divisors.biUnion
              (fun m ↦ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j)), g d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun d _ _ ↦ hg_nn d
      _ ≤ ∑ m ∈ M.divisors, ∑ d ∈ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j), g d :=
            sum_biUnion_le_of_nonneg_sbt M.divisors _ g hg_nn
      _ ≤ ∑ _m ∈ M.divisors, (51 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ))) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
            have hinj : Set.InjOn (fun j : ℕ ↦ m * p₀ ^ j) (Finset.range (a + 1) : Set ℕ) := by
              intro j₁ _ j₂ _ heq
              exact Nat.pow_right_injective hp₀_pr.two_le (Nat.eq_of_mul_eq_mul_left hm_pos heq)
            rw [Finset.sum_image hinj]
            exact hfiber_le m hm
      _ = (M.divisors.card : ℝ) * (51 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
            rw [hM_card]; ring
  have hlog_good : Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ) ≤
      51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    calc
      Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ)
          ≤ Real.log ((∏ d ∈ L.divisors, ∏ r ∈ T d, r : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hgood_pos) (by exact_mod_cast hgood_le_prod)
      _ = ∑ d ∈ L.divisors, Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun d _ ↦ Nat.cast_ne_zero.mpr (hbucket_pos d).ne']
      _ ≤ ∑ d ∈ L.divisors, g d := Finset.sum_le_sum hlog_bucket_le
      _ ≤ 51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := hsum_div
  rw [hrad_split, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hbad_pos.ne') (Nat.cast_ne_zero.mpr hgood_pos.ne')]
  linarith

private theorem opn_smooth_props_sbt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let Y := nthLargestPrimeFactor n 1
    3 ≤ n ∧ 3 ≤ n.minFac ∧ 3 ≤ Y ∧ n.minFac ≤ Y ∧ Y ≤ n ∧
    ∀ q ∈ n.primeFactors,
      q.Prime ∧ 3 ≤ q ∧ n.minFac ≤ q ∧ 1 ≤ n.factorization q ∧ q ≤ Y ∧
      (∀ r ∈ (σ 1 (q ^ n.factorization q)).primeFactors, r ≤ Y) := by
  intro Y
  have hn_pos : 0 < n := hperf.2
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
  have hn_ne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ
    omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hmf_pr, hmf_dvd⟩
  have hodd_ge3 : ∀ q : ℕ, q.Prime → q ∣ n → 3 ≤ q := by
    intro q hq hqd
    have hq_ne2 : q ≠ 2 := by
      intro h2; rw [h2] at hqd
      rcases hodd with ⟨k, hk⟩; rcases hqd with ⟨m, hm⟩; omega
    have := hq.two_le; omega
  have hmf3 : 3 ≤ n.minFac := hodd_ge3 n.minFac hmf_pr hmf_dvd
  have hn3 : 3 ≤ n := le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd)
  have hmf_le_Y : n.minFac ≤ Y := le_nthLargestPrimeFactor_one_of_mem hmf_mem
  have hY3 : 3 ≤ Y := le_trans hmf3 hmf_le_Y
  have hY_le_n : Y ≤ n := by
    dsimp only [Y]; unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    cases hL : n.primeFactors.sort (· ≥ ·) with
    | nil => simp only [List.getD_nil, Nat.zero_le]
    | cons a t =>
      simp only [List.getD_cons_zero]
      have ha_mem : a ∈ n.primeFactors :=
        (Finset.mem_sort (· ≥ ·)).mp (by rw [hL]; exact List.mem_cons_self)
      exact Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors ha_mem)
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  refine ⟨hn3, hmf3, hY3, hmf_le_Y, hY_le_n, fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := hodd_ge3 q hq_pr hq_dvd
  have hmf_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
  have he1 : 1 ≤ n.factorization q := (hq_pr.dvd_iff_one_le_factorization hn_ne0).mp hq_dvd
  have hq_le_Y : q ≤ Y := le_nthLargestPrimeFactor_one_of_mem hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne0]
    exact Finset.dvd_prod_of_mem _ hq
  refine ⟨hq_pr, hq3, hmf_le_q, he1, hq_le_Y, fun r hr ↦ ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_2n : r ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ_dvd
  rcases hr_pr.dvd_mul.mp hr_2n with h2 | hrn
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  · exact le_nthLargestPrimeFactor_one_of_mem
      ((Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hr_pr, hrn⟩)

private theorem component_abc_rad_le_sbt {q e : ℕ} (hq : q.Prime) :
    let b := (q - 1) * σ 1 (q ^ e)
    let c := q ^ (e + 1)
    0 < b ∧ 1 + b = c ∧ Nat.Coprime 1 b ∧
    radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
  intro b c
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
  have hb_pos : 0 < b := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + b = c := one_add_pred_mul_sigma_one_prime_pow hq e
  have hcop : Nat.Coprime 1 b := Nat.coprime_one_left b
  have hrad_le : radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have hrad_bc : radical (b * c) ∣ radical (q - 1) * radical (σ 1 (q ^ e)) * q := by
      have hsub : (b * c).primeFactors ⊆
          (q - 1).primeFactors ∪ (σ 1 (q ^ e)).primeFactors ∪ {q} := by
        intro r hr
        have hr_pr := Nat.prime_of_mem_primeFactors hr
        have hr_dvd := Nat.dvd_of_mem_primeFactors hr
        rcases hr_pr.dvd_mul.mp hr_dvd with hrb | hrc
        · rcases hr_pr.dvd_mul.mp hrb with hrq1 | hrσ
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              ((Nat.mem_primeFactors_of_ne_zero hq1_pos.ne').mpr ⟨hr_pr, hrq1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              ((Nat.mem_primeFactors_of_ne_zero hσ_pos.ne').mpr ⟨hr_pr, hrσ⟩))
        · have hrq : r = q :=
            (Nat.prime_dvd_prime_iff_eq hr_pr hq).mp (hr_pr.dvd_of_dvd_pow hrc)
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hrq)
      refine prod_primes_dvd_of_dvd_sbt (fun r hr ↦ Nat.prime_of_mem_primeFactors hr) fun r hr ↦ ?_
      rcases Finset.mem_union.mp (hsub hr) with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id h1) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h2) _) _
      · rw [Finset.mem_singleton.mp h3]; exact dvd_mul_left q _
    have hprod_pos : 0 < radical (q - 1) * radical (σ 1 (q ^ e)) * q :=
      Nat.mul_pos (Nat.mul_pos (radical_dvd_self hq1_pos.ne').2 (radical_dvd_self hσ_pos.ne').2) hq.pos
    have hrad_q1_le : radical (q - 1) ≤ q :=
      (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le q 1)
    calc
      radical (b * c) ≤ radical (q - 1) * radical (σ 1 (q ^ e)) * q :=
        Nat.le_of_dvd hprod_pos hrad_bc
      _ ≤ q * radical (σ 1 (q ^ e)) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ hrad_q1_le)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  exact ⟨hb_pos, hadd, hcop, hrad_le⟩

private theorem log_radical_sigma_prime_exp_bt_sbt {q L Y : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : L.Prime) (hY16 : 16 ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) + 9 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
  classical
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  set S := (σ 1 (q ^ (L - 1))).primeFactors
  set S_bad := S.filter (fun r ↦ r ∣ L)
  set S_good := S.filter (fun r ↦ ¬ r ∣ L)
  have hrad_split : radical (σ 1 (q ^ (L - 1))) = (∏ r ∈ S_bad, r) * (∏ r ∈ S_good, r) := by
    unfold radical
    exact (Finset.prod_filter_mul_prod_filter_not S (fun r ↦ r ∣ L) id).symm
  have hbad_pos : 0 < ∏ r ∈ S_bad, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hgood_pos : 0 < ∏ r ∈ S_good, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hbad_le_L : ∏ r ∈ S_bad, r ≤ L := by
    have hsub : S_bad ⊆ {L} := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_dvd⟩
      exact Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr_mem) hL).mp hr_dvd)
    calc ∏ r ∈ S_bad, r ≤ ∏ r ∈ ({L} : Finset ℕ), r :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦ by
            rw [Finset.mem_singleton.mp hr]; exact hL.one_le
      _ = L := Finset.prod_singleton _ _
  have hlog_bad : Real.log ((∏ r ∈ S_bad, r : ℕ) : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hbad_pos) (by exact_mod_cast hbad_le_L)
  set T_L := S.filter (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = L)
  have hgood_eq : S_good = T_L := by
    ext r
    simp only [S_good, T_L, Finset.mem_filter]
    refine ⟨fun ⟨hr_mem, hndvd⟩ ↦ ⟨hr_mem, hndvd, ?_⟩, fun ⟨hr_mem, hndvd, _⟩ ↦ ⟨hr_mem, hndvd⟩⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
    have hres := prime_mem_order_bucket_of_dvd_sigma hq hL.two_le hr_pr
      (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
    rcases (Nat.dvd_prime hL).mp hres.2.2.2.1 with h1 | hEq
    · omega
    · exact hEq
  obtain ⟨hb1, hb2, hb3⟩ := bucket_log_prod_bt_bounds_sbt hq hq3 hL.two_le hY16 hL.one_le hSmooth
  have hlog_good : Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ) ≤
      9 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
    rw [hgood_eq]
    by_cases hle : (L : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4)
    · have h3 := hb3 hle
      have htot_pos : (0 : ℝ) < (L.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL.pos)
      have hmin_le : Real.log ((∏ r ∈ T_L, r : ℕ) : ℝ) ≤
          min (2 * (L.totient : ℝ) * Real.log (q : ℝ)) (36 * (Y : ℝ) / (L.totient : ℝ)) :=
        le_min hb1 h3
      have hsq : (min (2 * (L.totient : ℝ) * Real.log (q : ℝ))
          (36 * (Y : ℝ) / (L.totient : ℝ))) ^ 2 ≤
          (9 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ))) ^ 2 := by
        have h1' : min (2 * (L.totient : ℝ) * Real.log (q : ℝ))
            (36 * (Y : ℝ) / (L.totient : ℝ)) ≤ 2 * (L.totient : ℝ) * Real.log (q : ℝ) := min_le_left _ _
        have h2' : min (2 * (L.totient : ℝ) * Real.log (q : ℝ))
            (36 * (Y : ℝ) / (L.totient : ℝ)) ≤ 36 * (Y : ℝ) / (L.totient : ℝ) := min_le_right _ _
        have hprod := mul_le_mul h1' h2'
          (le_min (by positivity) (by positivity)) (by positivity)
        have hcancel : (2 * (L.totient : ℝ) * Real.log (q : ℝ)) *
            (36 * (Y : ℝ) / (L.totient : ℝ)) = 72 * (Y : ℝ) * Real.log (q : ℝ) := by
          field_simp [htot_pos.ne']; ring
        rw [sq, mul_pow, Real.sq_sqrt (by positivity)]
        have hnn : (0 : ℝ) ≤ (Y : ℝ) * Real.log (q : ℝ) := by positivity
        linarith
      have hmin_le9 : min (2 * (L.totient : ℝ) * Real.log (q : ℝ))
          (36 * (Y : ℝ) / (L.totient : ℝ)) ≤ 9 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
        have h := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (le_min (by positivity) (by positivity)),
          Real.sqrt_sq (by positivity)] at h
        exact h
      exact hmin_le.trans hmin_le9
    · push Not at hle
      have hY14_pos : (0 : ℝ) < (Y : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hY_pos _
      have hYdiv : (Y : ℝ) / (L : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (Y : ℝ) / (L : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ ((3 : ℝ) / 4) :=
          div_le_div_of_nonneg_left hY_pos.le (Real.rpow_pos_of_pos hY_pos _) hle.le
        have h2 : (Y : ℝ) / (Y : ℝ) ^ ((3 : ℝ) / 4) = (Y : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hY_pos _).ne', ← Real.rpow_add hY_pos]
          norm_num
        linarith
      have hlogY_le : Real.log (Y : ℝ) ≤ 2 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 := log_le_half_self_sbt hY14_pos
        rw [Real.log_rpow hY_pos] at h1; linarith
      have hY12 : (Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (Y : ℝ) := by
        rw [← Real.rpow_add hY_pos, Real.sqrt_eq_rpow]; congr 1; norm_num
      have hsqrtY_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right hY_pos.le hlogq_gt1.le)
      calc
        Real.log ((∏ r ∈ T_L, r : ℕ) : ℝ)
            ≤ ((Y : ℝ) / (L : ℝ)) * Real.log (Y : ℝ) := hb2
        _ ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) * (2 * (Y : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul hYdiv hlogY_le hlogY_pos.le (by positivity)
        _ = 2 * ((Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 2 * Real.sqrt (Y : ℝ) := by rw [hY12]
        _ ≤ 9 * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
              have : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
              linarith
  rw [hrad_split, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hbad_pos.ne') (Nat.cast_ne_zero.mpr hgood_pos.ne')]
  linarith

/-- **Prime-Exponent Brun–Titchmarsh Cap (`EffectiveABC` Alone, ZERO `JRB`, ZERO GRH)**:
under `EffectiveABCConjectureStmt K`, there exists `A₁ > 0` such that for every odd perfect
number `n` with `16 ≤ P₁(n)` and every `q ∈ n.primeFactors` with `(v_q(n) + 1).Prime`,
`(v_q(n) + 1 : ℝ) ≤ A₁ + 15 * √(P₁(n) / log q)`. -/
theorem opn_prime_exp_bt_cap_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    ∃ A₁ : ℝ, 0 < A₁ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → 16 ≤ nthLargestPrimeFactor n 1 →
        ∀ q ∈ n.primeFactors, (n.factorization q + 1).Prime →
          ((n.factorization q + 1 : ℕ) : ℝ) ≤
            A₁ + 15 * Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) / Real.log (q : ℝ)) := by
  obtain ⟨hK_pos, hK_abc⟩ := hABC ((1 : ℝ) / 5) (by norm_num)
  let K₀ : ℝ := K ((1 : ℝ) / 5)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  let A₁ : ℝ := (5 / 4 : ℝ) * (max 0 (Real.log K₀) + 12 / 5 + (6 / 5) * Real.log 6)
  have hA₁_pos : 0 < A₁ := by
    have : (0 : ℝ) ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]; linarith
  refine ⟨A₁, hA₁_pos, fun n hodd hperf hY16 q hq hL_pr ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, _, _, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
  obtain ⟨hq_pr, hq3, _, _, _, hSmooth⟩ := hq_props q hq
  set e : ℕ := n.factorization q
  set L : ℕ := e + 1
  have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pr.pos
  have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) hqR3)
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_sbt (e := e) hq_pr
  have habc_lt := hK_abc 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hadd hcop
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have : L - 1 = e := by omega
    rw [this]; exact_mod_cast hrad_le
  have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
      K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((6 : ℝ) / 5) := by
    have hrad_rpow : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ^ (1 + (1 : ℝ) / 5) ≤
        ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((6 : ℝ) / 5) := by
      rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)
    exact habc_lt.le.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
  have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
      Real.log K₀ + (12 / 5 : ℝ) * Real.log (q : ℝ) +
        (6 / 5 : ℝ) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
    rw [Nat.cast_pow, Real.log_pow,
      Real.log_mul hK_pos.ne'
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
      Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
      Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
      Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    have : L - 1 = e := by omega
    rwa [this]
  have hrad_bt := log_radical_sigma_prime_exp_bt_sbt hq_pr hq3 hL_pr hY16 hSmooth'
  have hlogL_le : (6 / 5 : ℝ) * Real.log (L : ℝ) ≤
      ((1 / 5 : ℝ) * (L : ℝ) + (6 / 5 : ℝ) * Real.log 6) * Real.log (q : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
    have h2 : (6 / 5 : ℝ) * Real.log (L : ℝ) ≤ (1 / 5 : ℝ) * (L : ℝ) + (6 / 5 : ℝ) * Real.log 6 := by
      linarith
    exact h2.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
  have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
    (le_max_right 0 (Real.log K₀)).trans
      (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
  have h45 : (4 / 5 : ℝ) * (L : ℝ) * Real.log (q : ℝ) ≤
      (max 0 (Real.log K₀) + 12 / 5 + (6 / 5) * Real.log 6) * Real.log (q : ℝ) +
        (54 / 5 : ℝ) * Real.sqrt (Y * Real.log (q : ℝ)) := by
    dsimp only [Y] at hrad_bt ⊢
    linarith
  have hdiv_sqrt : Real.sqrt (Y * Real.log (q : ℝ)) / Real.log (q : ℝ) =
      Real.sqrt (Y / Real.log (q : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg Y_nat), Real.sqrt_div (Nat.cast_nonneg Y_nat)]
    have hsq : Real.sqrt (Real.log (q : ℝ)) * Real.sqrt (Real.log (q : ℝ)) = Real.log (q : ℝ) :=
      Real.mul_self_sqrt hlogq_pos.le
    have hne : Real.sqrt (Real.log (q : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogq_pos).ne'
    conv_lhs => arg 2; rw [← hsq]
    field_simp [hne]
  have hdiv := (div_le_div_iff_of_pos_right (mul_pos (by norm_num : (0 : ℝ) < 4 / 5) hlogq_pos)).mpr h45
  have hL_le : (L : ℝ) ≤ A₁ + (27 / 2 : ℝ) * Real.sqrt (Y / Real.log (q : ℝ)) := by
    have hlhs : (4 / 5 : ℝ) * (L : ℝ) * Real.log (q : ℝ) / ((4 / 5 : ℝ) * Real.log (q : ℝ)) = (L : ℝ) := by
      field_simp [hlogq_pos.ne']
    have hrhs : ((max 0 (Real.log K₀) + 12 / 5 + (6 / 5) * Real.log 6) * Real.log (q : ℝ) +
        (54 / 5 : ℝ) * Real.sqrt (Y * Real.log (q : ℝ))) / ((4 / 5 : ℝ) * Real.log (q : ℝ)) =
        A₁ + (27 / 2 : ℝ) * Real.sqrt (Y / Real.log (q : ℝ)) := by
      rw [add_div, ← hdiv_sqrt]
      dsimp only [A₁]
      field_simp [hlogq_pos.ne']; ring
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have hnn : 0 ≤ Real.sqrt (Y / Real.log (q : ℝ)) := Real.sqrt_nonneg _
  dsimp only [L, Y] at hL_le hnn ⊢
  linarith

/-! ### Block 3 — Model M1 Beyond-`D = 2` Breakthrough (`EffectiveABC` Alone, 0 `JRB`, 0 GRH, 0 `Poly`) -/

private theorem prime_of_lt_sq_and_rough_sbt {L : ℕ} {U : ℝ}
    (hL2 : 2 ≤ L) (hU_pos : 0 < U) (hL_lt : (L : ℝ) < U ^ 2)
    (hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < U → ¬ (r ∣ L)) : L.Prime := by
  by_contra hnot
  have hmf_pr : L.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : L.minFac ∣ L := Nat.minFac_dvd L
  have hmf_ge : U ≤ (L.minFac : ℝ) := by
    by_contra hlt; push Not at hlt
    exact hrough L.minFac hmf_pr hlt hmf_dvd
  have hsq_nat : L.minFac ^ 2 ≤ L := Nat.minFac_sq_le_self (by omega) hnot
  have hsq_R : (L.minFac : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hsq_nat
  have hU2_le : U ^ 2 ≤ (L.minFac : ℝ) ^ 2 := pow_le_pow_left₀ hU_pos.le hmf_ge 2
  linarith

private theorem rpow_le_exp_rpow_sbt {A c₀ : ℝ} (hA : 0 < A) (hc₀ : 0 < c₀) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → x ^ A ≤ Real.exp (x ^ c₀) := by
  set M : ℝ := max 1 (2 * A / c₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_ge : 2 * A / c₀ ≤ M := le_max_right _ _
  set X₀ : ℝ := M ^ (2 / c₀)
  have hX₀1 : 1 ≤ X₀ := Real.one_le_rpow hM1 (by positivity)
  refine ⟨X₀, hX₀1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hX₀1.trans hx)
  have hM_le : M ≤ x ^ (c₀ / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hx (by positivity : (0 : ℝ) ≤ c₀ / 2)
    rw [show X₀ ^ (c₀ / 2) = M by
      dsimp only [X₀]; rw [← Real.rpow_mul (by positivity)]
      have hc0_ne : c₀ ≠ 0 := hc₀.ne'
      rw [show (2 / c₀) * (c₀ / 2) = 1 by field_simp [hc0_ne], Real.rpow_one]] at hpow
    exact hpow
  have hlog_le : Real.log x ≤ (2 / c₀) * x ^ (c₀ / 2) := by
    have h1 : Real.log (x ^ (c₀ / 2)) ≤ x ^ (c₀ / 2) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (c₀ / 2))]
    rw [Real.log_rpow hx_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c₀)
    have hcancel : (2 / c₀) * (c₀ / 2 * Real.log x) = Real.log x := by
      field_simp [hc₀.ne']
    linarith
  have hAlog : A * Real.log x ≤ x ^ c₀ := by
    calc
      A * Real.log x ≤ A * ((2 / c₀) * x ^ (c₀ / 2)) := mul_le_mul_of_nonneg_left hlog_le hA.le
      _ = (2 * A / c₀) * x ^ (c₀ / 2) := by ring
      _ ≤ M * x ^ (c₀ / 2) := mul_le_mul_of_nonneg_right hM_ge (by positivity)
      _ ≤ x ^ (c₀ / 2) * x ^ (c₀ / 2) := mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = x ^ c₀ := by rw [← Real.rpow_add hx_pos]; congr 1; ring
  rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  exact Real.exp_le_exp.mpr hAlog

/-- **Sub-Quartic Spread (`2 ≤ D < 4`) Brun–Titchmarsh Prime-Exponent Cap (`EffectiveABC` Alone)**:
for every `2 ≤ D < 4` and `C > 0`, there exists `P₀` such that every OPN `n` with
`P₀ ≤ n.minFac` and `P₁(n) ≤ C * n.minFac ^ D` satisfies: every `p₁`-rough exponent `v_q(n) + 1`
is prime and bounded by `16 * √C * p₁ ^ (D / 2) / √(log p₁)`. -/
theorem opn_subquartic_spread_bt_prime_cap_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {D C : ℝ} (hD2 : 2 ≤ D) (hD4 : D < 4) (hC : 0 < C) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
      ∀ q ∈ n.primeFactors,
        (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1)) →
        (n.factorization q + 1).Prime ∧
        ((n.factorization q + 1 : ℕ) : ℝ) ≤
          16 * Real.sqrt C * (n.minFac : ℝ) ^ (D / 2) / Real.sqrt (Real.log (n.minFac : ℝ)) := by
  obtain ⟨P_sub, _, _, _, _, hsubq⟩ :=
    opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc hABC hD2 hD4 hC (δ := 1) (by norm_num)
  obtain ⟨A₁, hA₁_pos, hbt⟩ := opn_prime_exp_bt_cap_of_abc hABC
  have hsqrtC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  let P_A : ℕ := Nat.ceil ((A₁ / Real.sqrt C) ^ 2) + 1
  let P₀ : ℕ := max 16 (max P_sub P_A)
  refine ⟨P₀, fun n hodd hperf hP₀ hspread q hq hrough ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  obtain ⟨_, hp₁3, _, hmf_le_Y, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
  have hp₁16 : 16 ≤ p₁ := le_trans (le_max_left 16 _) hP₀
  have hY16 : 16 ≤ Y_nat := le_trans hp₁16 hmf_le_Y
  have hPsub_le : P_sub ≤ p₁ := le_trans (le_trans (le_max_left P_sub P_A) (le_max_right 16 _)) hP₀
  have hPA_le : P_A ≤ p₁ := le_trans (le_trans (le_max_right P_sub P_A) (le_max_right 16 _)) hP₀
  have hL_pr : (n.factorization q + 1).Prime :=
    ((hsubq n hodd hperf hPsub_le hspread).1 q hq hrough).1
  refine ⟨hL_pr, ?_⟩
  have hcap := hbt n hodd hperf hY16 q hq hL_pr
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 1 ≤ p₁ by omega)
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_sbt
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3)))
  have hlogp₁_le_q : Real.log (p₁ : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hq).2.2.1)
  have hsqrt_le : Real.sqrt ((Y_nat : ℝ) / Real.log (q : ℝ)) ≤
      Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) := by
    have hdiv_le : (Y_nat : ℝ) / Real.log (q : ℝ) ≤
        (C * (p₁ : ℝ) ^ D) / Real.log (p₁ : ℝ) :=
      div_le_div₀ (by positivity) hspread hlogp₁_pos hlogp₁_le_q
    have hsqrt_eq : Real.sqrt ((C * (p₁ : ℝ) ^ D) / Real.log (p₁ : ℝ)) =
        Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC.le, Real.sqrt_eq_rpow ((p₁ : ℝ) ^ D),
        ← Real.rpow_mul hp₁_pos.le, show D * (1 / 2 : ℝ) = D / 2 by ring]
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt hdiv_le
  have hA₁_le : A₁ ≤ Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) := by
    have hp₁_gt : (A₁ / Real.sqrt C) ^ 2 ≤ (p₁ : ℝ) := by
      have hcast : (P_A : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hPA_le
      have hceil := Nat.le_ceil ((A₁ / Real.sqrt C) ^ 2)
      dsimp only [P_A] at hcast; push_cast at hcast; linarith
    have hA₁_sqrt : A₁ ≤ Real.sqrt C * Real.sqrt (p₁ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hp₁_gt
      rw [Real.sqrt_sq (by positivity)] at h1
      exact (div_le_iff₀ hsqrtC_pos).mp h1 |>.trans (by rw [mul_comm])
    have hsqrt_p1_le : Real.sqrt (p₁ : ℝ) ≤ (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlogp₁_pos)]
      have hlog_le_p1 : Real.log (p₁ : ℝ) ≤ (p₁ : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hp₁_pos]
      have hsqrt_log : Real.sqrt (Real.log (p₁ : ℝ)) ≤ Real.sqrt (p₁ : ℝ) :=
        Real.sqrt_le_sqrt hlog_le_p1
      have hp1_le_D2 : (p₁ : ℝ) ≤ (p₁ : ℝ) ^ (D / 2) := by
        conv_lhs => rw [← Real.rpow_one (p₁ : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hp₁_ge1 (by linarith)
      calc
        Real.sqrt (p₁ : ℝ) * Real.sqrt (Real.log (p₁ : ℝ))
            ≤ Real.sqrt (p₁ : ℝ) * Real.sqrt (p₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_log (Real.sqrt_nonneg _)
        _ = (p₁ : ℝ) := Real.mul_self_sqrt hp₁_pos.le
        _ ≤ (p₁ : ℝ) ^ (D / 2) := hp1_le_D2
    calc
      A₁ ≤ Real.sqrt C * Real.sqrt (p₁ : ℝ) := hA₁_sqrt
      _ ≤ Real.sqrt C * ((p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_p1_le hsqrtC_pos.le
      _ = Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) := by ring
  have h16 : 16 * Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) =
      Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ)) +
        15 * (Real.sqrt C * (p₁ : ℝ) ^ (D / 2) / Real.sqrt (Real.log (p₁ : ℝ))) := by ring
  dsimp only [Y_nat, p₁] at hsqrt_le hA₁_le h16 ⊢
  linarith

open Classical in
/-- **Empty Shrinking-Rough Set at Exact Quadratic Spread `D = 2` (`EffectiveABC` Alone)**:
strictly crushes `opn_quad_spread_c0_p1_rough_crush_of_jointRadical` using `EffectiveABC` ALONE
(ZERO `JRB`, ZERO GRH, ZERO `Poly`): for every `C > 0`, there exists `P₀` such that for every OPN
`n` with `P₀ ≤ n.minFac` and `P₁(n) ≤ C * n.minFac ^ 2`, NO prime factor `q ∣ n` has a
`(16 √C p₁ / √(log p₁))`-rough shifted exponent `v_q(n) + 1`. -/
theorem opn_quad_spread_shrinking_rough_empty_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {C : ℝ} (hC : 0 < C) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 →
      n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime →
          (r : ℝ) < 16 * Real.sqrt C * (n.minFac : ℝ) / Real.sqrt (Real.log (n.minFac : ℝ)) →
          ¬ (r ∣ n.factorization q + 1)) = ∅ := by
  obtain ⟨A₁, hA₁_pos, hbt⟩ := opn_prime_exp_bt_cap_of_abc hABC
  obtain ⟨C_exp, hCexp_pos, hexp⟩ :=
    opn_exponent_and_largest_prime_two_thirds_of_abc hABC (δ := (1 : ℝ) / 4) (by norm_num)
  have hsqrtC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  let P_sq : ℕ := Nat.ceil ((C_exp / (64 * C ^ ((1 : ℝ) / 4))) ^ 4) + 1
  let P_A : ℕ := Nat.ceil ((A₁ / Real.sqrt C) ^ 2) + 1
  let P₀ : ℕ := max 16 (max P_sq P_A)
  refine ⟨P₀, fun n hodd hperf hP₀ hspread ↦ ?_⟩
  rw [Finset.filter_eq_empty_iff]
  intro q hq hrough
  set p₁ : ℕ := n.minFac
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set L : ℕ := n.factorization q + 1
  obtain ⟨_, hp₁3, _, hmf_le_Y, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
  have hp₁16 : 16 ≤ p₁ := le_trans (le_max_left 16 _) hP₀
  have hY16 : 16 ≤ Y_nat := le_trans hp₁16 hmf_le_Y
  have hPsq_le : P_sq ≤ p₁ := le_trans (le_trans (le_max_left P_sq P_A) (le_max_right 16 _)) hP₀
  have hPA_le : P_A ≤ p₁ := le_trans (le_trans (le_max_right P_sq P_A) (le_max_right 16 _)) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL2 : 2 ≤ L := by have := (hq_props q hq).2.2.2.1; omega
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_sbt
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3)))
  set U : ℝ := 16 * Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ))
  have hU_pos : 0 < U := by positivity
  -- Step 1: crude `abc` bound gives `L < U ^ 2`
  have hL_crude : (L : ℝ) ≤ C_exp * C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (L : ℝ) ≤ C_exp * (Y_nat : ℝ) ^ ((3 : ℝ) / 4) := by
      have h := ((hexp n hodd hperf).1 q hq).1
      rw [show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] at h
      exact h
    have hY34 : (Y_nat : ℝ) ^ ((3 : ℝ) / 4) ≤ C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        (Y_nat : ℝ) ^ ((3 : ℝ) / 4)
            ≤ (C * (p₁ : ℝ) ^ 2) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg Y_nat) hspread (by norm_num)
        _ = C ^ ((3 : ℝ) / 4) * ((p₁ : ℝ) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) :=
              Real.mul_rpow hC.le (by positivity)
        _ = C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (p₁ : ℝ) 2, ← Real.rpow_mul hp₁_pos.le]
              congr 2; norm_num
    calc
      (L : ℝ) ≤ C_exp * (Y_nat : ℝ) ^ ((3 : ℝ) / 4) := h1
      _ ≤ C_exp * (C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hY34 hCexp_pos.le
      _ = C_exp * C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have hU_sq : U ^ 2 = 256 * C * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) := by
    dsimp only [U]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hlogp₁_pos.le]
    ring
  have hL_lt_U2 : (L : ℝ) < U ^ 2 := by
    rw [hU_sq, lt_div_iff₀ hlogp₁_pos]
    have hp₁14_pos : 0 < (p₁ : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hp₁_pos _
    have hlog_le : Real.log (p₁ : ℝ) ≤ 4 * (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log ((p₁ : ℝ) ^ ((1 : ℝ) / 4)) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        linarith [Real.log_le_sub_one_of_pos hp₁14_pos]
      rw [Real.log_rpow hp₁_pos] at h1; linarith
    have hC14_pos : 0 < C ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hC _
    have hp₁14_gt : C_exp / (64 * C ^ ((1 : ℝ) / 4)) < (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (C_exp / (64 * C ^ ((1 : ℝ) / 4))) ^ (4 : ℕ) < (p₁ : ℝ) := by
        have hcast : (P_sq : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hPsq_le
        have hceil := Nat.le_ceil ((C_exp / (64 * C ^ ((1 : ℝ) / 4))) ^ (4 : ℕ))
        dsimp only [P_sq] at hcast; push_cast at hcast; linarith
      have hpow := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 4)
      have hlhs : ((C_exp / (64 * C ^ ((1 : ℝ) / 4))) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
          C_exp / (64 * C ^ ((1 : ℝ) / 4)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at hpow
    have hcoeff_lt : 4 * C_exp * C ^ ((3 : ℝ) / 4) < 256 * C * (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ ((1 : ℝ) / 4))).mp hp₁14_gt
      have hC_split : C ^ ((1 : ℝ) / 4) * C ^ ((3 : ℝ) / 4) = C := by
        rw [← Real.rpow_add hC]; norm_num
      have h2 := mul_lt_mul_of_pos_right hmul (by positivity : (0 : ℝ) < 4 * C ^ ((3 : ℝ) / 4))
      calc
        4 * C_exp * C ^ ((3 : ℝ) / 4) = C_exp * (4 * C ^ ((3 : ℝ) / 4)) := by ring
        _ < (p₁ : ℝ) ^ ((1 : ℝ) / 4) * (64 * C ^ ((1 : ℝ) / 4)) * (4 * C ^ ((3 : ℝ) / 4)) := h2
        _ = 256 * (C ^ ((1 : ℝ) / 4) * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ = 256 * C * (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by rw [hC_split]
    have hp₁_pow : (p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((1 : ℝ) / 4) =
        (p₁ : ℝ) ^ 2 := by
      rw [← Real.rpow_add hp₁_pos, ← Real.rpow_add hp₁_pos, ← Real.rpow_two]; congr 1; norm_num
    have hmid_lt : (4 * C_exp * C ^ ((3 : ℝ) / 4)) * ((p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) <
        (256 * C * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) * ((p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) :=
      mul_lt_mul_of_pos_right hcoeff_lt (by positivity)
    have hrhs_eq : (256 * C * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) *
        ((p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) = 256 * C * (p₁ : ℝ) ^ 2 := by
      calc
        _ = 256 * C * ((p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 256 * C * (p₁ : ℝ) ^ 2 := by rw [hp₁_pow]
    calc
      (L : ℝ) * Real.log (p₁ : ℝ)
          ≤ (C_exp * C ^ ((3 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2)) * (4 * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hL_crude hlog_le hlogp₁_pos.le (by positivity)
      _ = (4 * C_exp * C ^ ((3 : ℝ) / 4)) * ((p₁ : ℝ) ^ ((3 : ℝ) / 2) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ < 256 * C * (p₁ : ℝ) ^ 2 := by rwa [hrhs_eq] at hmid_lt
  -- Step 2: `L` is prime, then Theorem 4 forces `L < U`, contradicting `U`-roughness
  have hL_pr : L.Prime := prime_of_lt_sq_and_rough_sbt hL2 hU_pos hL_lt_U2 hrough
  have hcap := hbt n hodd hperf hY16 q hq hL_pr
  have hlogp₁_le_q : Real.log (p₁ : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hq).2.2.1)
  have hsqrt_le : Real.sqrt ((Y_nat : ℝ) / Real.log (q : ℝ)) ≤
      Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) := by
    have hdiv_le : (Y_nat : ℝ) / Real.log (q : ℝ) ≤ (C * (p₁ : ℝ) ^ 2) / Real.log (p₁ : ℝ) :=
      div_le_div₀ (by positivity) hspread hlogp₁_pos hlogp₁_le_q
    have hsqrt_eq : Real.sqrt ((C * (p₁ : ℝ) ^ 2) / Real.log (p₁ : ℝ)) =
        Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC.le, Real.sqrt_sq hp₁_pos.le]
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt hdiv_le
  have hA₁_lt : A₁ < Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) := by
    have hp₁_gt : (A₁ / Real.sqrt C) ^ 2 < (p₁ : ℝ) := by
      have hcast : (P_A : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hPA_le
      have hceil := Nat.le_ceil ((A₁ / Real.sqrt C) ^ 2)
      dsimp only [P_A] at hcast; push_cast at hcast; linarith
    have hA₁_sqrt : A₁ < Real.sqrt C * Real.sqrt (p₁ : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt (by positivity) hp₁_gt
      rw [Real.sqrt_sq (by positivity)] at h1
      have h2 := (div_lt_iff₀ hsqrtC_pos).mp h1
      linarith
    have hsqrt_p1_le : Real.sqrt (p₁ : ℝ) ≤ (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hlogp₁_pos)]
      have hsqrt_log : Real.sqrt (Real.log (p₁ : ℝ)) ≤ Real.sqrt (p₁ : ℝ) :=
        Real.sqrt_le_sqrt (by linarith [Real.log_le_sub_one_of_pos hp₁_pos])
      calc
        Real.sqrt (p₁ : ℝ) * Real.sqrt (Real.log (p₁ : ℝ))
            ≤ Real.sqrt (p₁ : ℝ) * Real.sqrt (p₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_log (Real.sqrt_nonneg _)
        _ = (p₁ : ℝ) := Real.mul_self_sqrt hp₁_pos.le
    calc
      A₁ < Real.sqrt C * Real.sqrt (p₁ : ℝ) := hA₁_sqrt
      _ ≤ Real.sqrt C * ((p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_p1_le hsqrtC_pos.le
      _ = Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) := by ring
  have hL_lt_U : (L : ℝ) < U := by
    have h16 : 16 * Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) =
        Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ)) +
          15 * (Real.sqrt C * (p₁ : ℝ) / Real.sqrt (Real.log (p₁ : ℝ))) := by ring
    dsimp only [U, L, Y_nat] at hcap hsqrt_le hA₁_lt h16 ⊢
    linarith
  exact hrough L hL_pr hL_lt_U dvd_rfl

open Classical in
/-- **Model M1 Total Finiteness Up to Super-Quadratic Spread `(1/256) p₁² log p₁` (`EffectiveABC` Alone)**:
for ANY finite set `PS` of odd primes (ZERO `JRB`, ZERO GRH, ZERO `Poly`):
1. For all sufficiently large `n.minFac ≥ P₀` and `P₁(n) ≤ (1/256) p₁² log p₁`, the `p₁`-rough
   exponent set `{q ∈ n.primeFactors : ∀ r.Prime, r < p₁ → ¬ r ∣ v_q(n) + 1}` is EMPTY;
2. The set of ALL Model M1 OPNs with `P₁(n) ≤ (1/256) p₁² log p₁` is FINITE;
3. Direct corollary: for EVERY `C > 0`, the set of ALL Model M1 OPNs with `P₁(n) ≤ C p₁²` is FINITE. -/
theorem opn_model_m1_superquad_log_total_finiteness_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) :
    (∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) →
      n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1)) = ∅) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) ∧
      ∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
        (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))}.Finite ∧
    (∀ C : ℝ, 0 < C →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 ∧
        ∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))}.Finite) := by
  obtain ⟨A₁, hA₁_pos, hbt⟩ := opn_prime_exp_bt_cap_of_abc hABC
  obtain ⟨C_exp, hCexp_pos, hexp⟩ :=
    opn_exponent_and_largest_prime_two_thirds_of_abc hABC (δ := (1 : ℝ) / 4) (by norm_num)
  let P_c : ℕ := Nat.ceil (C_exp ^ (4 : ℕ)) + 1
  let P_A : ℕ := Nat.ceil (16 * A₁) + 1
  let P₀ : ℕ := max 16 (max P_c P_A)
  -- Part 1: empty `p₁`-rough set for `p₁ ≥ P₀`
  have hpart1 : ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) →
      n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1)) = ∅ := by
    intro n hodd hperf hP₀ hspread
    rw [Finset.filter_eq_empty_iff]
    intro q hq hrough
    set p₁ : ℕ := n.minFac
    set Y_nat : ℕ := nthLargestPrimeFactor n 1
    set L : ℕ := n.factorization q + 1
    obtain ⟨_, hp₁3, _, hmf_le_Y, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
    have hp₁16 : 16 ≤ p₁ := le_trans (le_max_left 16 _) hP₀
    have hY16 : 16 ≤ Y_nat := le_trans hp₁16 hmf_le_Y
    have hPc_le : P_c ≤ p₁ := le_trans (le_trans (le_max_left P_c P_A) (le_max_right 16 _)) hP₀
    have hPA_le : P_A ≤ p₁ := le_trans (le_trans (le_max_right P_c P_A) (le_max_right 16 _)) hP₀
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL2 : 2 ≤ L := by have := (hq_props q hq).2.2.2.1; omega
    have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
      lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_sbt
        (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3)))
    -- Show `L < p₁ ^ 2` so `L` is prime
    have hY_le_p73 : (Y_nat : ℝ) ≤ (p₁ : ℝ) ^ ((7 : ℝ) / 3) := by
      have hlog_le : Real.log (p₁ : ℝ) ≤ 3 * (p₁ : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : Real.log ((p₁ : ℝ) ^ ((1 : ℝ) / 3)) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 3) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp₁_pos ((1 : ℝ) / 3))]
        rw [Real.log_rpow hp₁_pos] at h1; linarith
      have hp73 : (p₁ : ℝ) ^ 2 * (p₁ : ℝ) ^ ((1 : ℝ) / 3) = (p₁ : ℝ) ^ ((7 : ℝ) / 3) := by
        rw [← Real.rpow_two, ← Real.rpow_add hp₁_pos]; congr 1; norm_num
      calc
        (Y_nat : ℝ) ≤ (1 / 256 : ℝ) * (p₁ : ℝ) ^ 2 * Real.log (p₁ : ℝ) := hspread
        _ ≤ (1 / 256 : ℝ) * (p₁ : ℝ) ^ 2 * (3 * (p₁ : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (3 / 256 : ℝ) * ((p₁ : ℝ) ^ 2 * (p₁ : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ 1 * (p₁ : ℝ) ^ ((7 : ℝ) / 3) := by
              rw [hp73]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (p₁ : ℝ) ^ ((7 : ℝ) / 3) := one_mul _
    have hL_lt_p1sq : (L : ℝ) < (p₁ : ℝ) ^ 2 := by
      have h1 : (L : ℝ) ≤ C_exp * (Y_nat : ℝ) ^ ((3 : ℝ) / 4) := by
        have h := ((hexp n hodd hperf).1 q hq).1
        rw [show (1 : ℝ) / 2 + 1 / 4 = 3 / 4 by norm_num] at h
        exact h
      have hY34 : (Y_nat : ℝ) ^ ((3 : ℝ) / 4) ≤ (p₁ : ℝ) ^ ((7 : ℝ) / 4) := by
        calc
          (Y_nat : ℝ) ^ ((3 : ℝ) / 4)
              ≤ ((p₁ : ℝ) ^ ((7 : ℝ) / 3)) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow (Nat.cast_nonneg Y_nat) hY_le_p73 (by norm_num)
          _ = (p₁ : ℝ) ^ ((7 : ℝ) / 4) := by
                rw [← Real.rpow_mul hp₁_pos.le]; congr 1; norm_num
      have hCexp_lt : C_exp < (p₁ : ℝ) ^ ((1 : ℝ) / 4) := by
        have hcast : (P_c : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hPc_le
        have hceil := Nat.le_ceil (C_exp ^ (4 : ℕ))
        have h4 : C_exp ^ (4 : ℕ) < (p₁ : ℝ) := by dsimp only [P_c] at hcast; push_cast at hcast; linarith
        have hpow := Real.rpow_lt_rpow (by positivity) h4 (by norm_num : (0 : ℝ) < 1 / 4)
        have hlhs : (C_exp ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = C_exp := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hCexp_pos.le]; norm_num
        rwa [hlhs] at hpow
      calc
        (L : ℝ) ≤ C_exp * (Y_nat : ℝ) ^ ((3 : ℝ) / 4) := h1
        _ ≤ C_exp * (p₁ : ℝ) ^ ((7 : ℝ) / 4) := mul_le_mul_of_nonneg_left hY34 hCexp_pos.le
        _ < (p₁ : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((7 : ℝ) / 4) :=
              mul_lt_mul_of_pos_right hCexp_lt (by positivity)
        _ = (p₁ : ℝ) ^ 2 := by rw [← Real.rpow_add hp₁_pos, ← Real.rpow_two]; congr 1; norm_num
    have hL_pr : L.Prime := prime_of_lt_sq_and_rough_sbt hL2 hp₁_pos hL_lt_p1sq fun r hr hlt ↦
      hrough r hr (by exact_mod_cast hlt)
    -- Theorem 4 cancels `log p₁` and forces `L < p₁`
    have hcap := hbt n hodd hperf hY16 q hq hL_pr
    have hlogp₁_le_q : Real.log (p₁ : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hq).2.2.1)
    have hsqrt_le : Real.sqrt ((Y_nat : ℝ) / Real.log (q : ℝ)) ≤ (1 / 16 : ℝ) * (p₁ : ℝ) := by
      have hdiv_le : (Y_nat : ℝ) / Real.log (q : ℝ) ≤ ((1 / 16 : ℝ) * (p₁ : ℝ)) ^ 2 := by
        calc
          (Y_nat : ℝ) / Real.log (q : ℝ)
              ≤ ((1 / 256 : ℝ) * (p₁ : ℝ) ^ 2 * Real.log (p₁ : ℝ)) / Real.log (p₁ : ℝ) :=
                div_le_div₀ (by positivity) hspread hlogp₁_pos hlogp₁_le_q
          _ = ((1 / 16 : ℝ) * (p₁ : ℝ)) ^ 2 := by field_simp [hlogp₁_pos.ne']; ring
      have h := Real.sqrt_le_sqrt hdiv_le
      rwa [Real.sqrt_sq (by positivity)] at h
    have hA₁_lt : A₁ < (1 / 16 : ℝ) * (p₁ : ℝ) := by
      have hcast : (P_A : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hPA_le
      have hceil := Nat.le_ceil (16 * A₁)
      dsimp only [P_A] at hcast; push_cast at hcast; linarith
    have hL_lt_p1R : (L : ℝ) < (p₁ : ℝ) := by
      dsimp only [L, Y_nat] at hcap hsqrt_le ⊢
      linarith
    have hL_lt_p1 : L < p₁ := by exact_mod_cast hL_lt_p1R
    exact hrough L hL_pr hL_lt_p1 dvd_rfl
  -- Part 2: finiteness for `P₁(n) ≤ (1/256) p₁² log p₁` via `unconditional_smooth_super_norton_stretched_exp`
  obtain ⟨P_SN, c₀, hc₀_pos, hSN⟩ :=
    unconditional_smooth_super_norton_stretched_exp PS hPS (β := (1 : ℝ)) (by norm_num)
  obtain ⟨X_exp, _, hexp_dom⟩ := rpow_le_exp_rpow_sbt (A := (3 : ℝ)) (by norm_num) hc₀_pos
  let P_thr : ℕ := max P₀ (max P_SN (Nat.ceil X_exp))
  have hpart2 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) ∧
      ∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
        (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))}.Finite := by
    let M : ℕ := max 1 P_thr ^ 3
    refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hspread, hbridge⟩
    obtain ⟨_, hp₁3, _, _, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
    have hmf_lt : n.minFac < P_thr := by
      by_contra hge; push Not at hge
      have hP₀_le : P₀ ≤ n.minFac := le_trans (le_max_left P₀ _) hge
      have hPSN_le : P_SN ≤ n.minFac :=
        le_trans (le_trans (le_max_left P_SN _) (le_max_right P₀ _)) hge
      have hXexp_le : X_exp ≤ (n.minFac : ℝ) := by
        have h1 : Nat.ceil X_exp ≤ n.minFac :=
          le_trans (le_trans (le_max_right P_SN _) (le_max_right P₀ _)) hge
        exact (Nat.le_ceil X_exp).trans (by exact_mod_cast h1)
      have hempty := hpart1 n hodd hperf hP₀_le hspread
      have hHPS_empty : n.primeFactors.filter
          (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hnoPS
        rcases hbridge q hq with ⟨r, hrPS, hdvd⟩ | hrough
        · exact hnoPS r hrPS hdvd
        · have hmem : q ∈ n.primeFactors.filter (fun q ↦
              ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1)) :=
            Finset.mem_filter.mpr ⟨hq, hrough⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty q hmem
      have hcard0 : ((n.primeFactors.filter
          (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤ (n.minFac : ℝ) ^ (1 : ℝ) := by
        rw [hHPS_empty, Finset.card_empty, Nat.cast_zero, Real.rpow_one]
        exact Nat.cast_nonneg _
      have hSN_lt := (hSN n hodd hperf hPSN_le hcard0).1
      have hp₁_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le_p1 : Real.log (n.minFac : ℝ) ≤ (n.minFac : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hp₁_pos]
      have hY_le_cube : (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ (3 : ℝ) := by
        calc
          (nthLargestPrimeFactor n 1 : ℝ)
              ≤ (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) := hspread
          _ ≤ 1 * (n.minFac : ℝ) ^ 2 * (n.minFac : ℝ) := by
                have h1 : (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 ≤ 1 * (n.minFac : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                exact mul_le_mul h1 hlog_le_p1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega)))
                  (by positivity)
          _ = (n.minFac : ℝ) ^ (3 : ℕ) := by ring
          _ = (n.minFac : ℝ) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      have hcube_le_exp := hexp_dom (n.minFac : ℝ) hXexp_le
      linarith
    have hp₁_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le_p1 : Real.log (n.minFac : ℝ) ≤ (n.minFac : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hp₁_pos]
    have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M := by
      have hR : (nthLargestPrimeFactor n 1 : ℝ) ≤ (M : ℝ) := calc
        (nthLargestPrimeFactor n 1 : ℝ)
            ≤ (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) := hspread
        _ ≤ 1 * (n.minFac : ℝ) ^ 2 * (n.minFac : ℝ) := by
              have h1 : (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 ≤ 1 * (n.minFac : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              exact mul_le_mul h1 hlog_le_p1 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega)))
                (by positivity)
        _ = (n.minFac : ℝ) ^ (3 : ℕ) := by ring
        _ ≤ ((max 1 P_thr : ℕ) : ℝ) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast le_trans hmf_lt.le (le_max_right 1 P_thr)) 3
        _ = (M : ℝ) := by dsimp only [M]; push_cast; rfl
      exact_mod_cast hR
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_props q hq).1.one_le, le_trans (hq_props q hq).2.2.2.2.1 hP1_le_M⟩
    have hcard : n.primeFactors.card ≤ M := by
      calc n.primeFactors.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
        _ = M := by rw [Nat.card_Icc]; omega
    exact ⟨hodd, hperf, hcard⟩
  -- Part 3: direct corollary for `P₁(n) ≤ C * p₁²` for all `C > 0`
  refine ⟨⟨P₀, hpart1⟩, hpart2, fun C hC ↦ ?_⟩
  let P_C : ℕ := Nat.ceil (Real.exp (256 * C))
  let M_C : ℕ := Nat.floor (C * (P_C : ℝ) ^ 2)
  have hfin_small : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n.minFac ≤ P_C ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2}.Finite := by
    refine (dickson_odd_perfect_omega_le_finite M_C).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hmf_le, hspread⟩
    obtain ⟨_, _, _, _, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
    have hP1_le : nthLargestPrimeFactor n 1 ≤ M_C := Nat.le_floor <| hspread.trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmf_le) 2) hC.le
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M_C := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_props q hq).1.one_le, le_trans (hq_props q hq).2.2.2.2.1 hP1_le⟩
    have hcard : n.primeFactors.card ≤ M_C := by
      calc n.primeFactors.card ≤ (Finset.Icc 1 M_C).card := Finset.card_le_card hsub
        _ = M_C := by rw [Nat.card_Icc]; omega
    exact ⟨hodd, hperf, hcard⟩
  refine (hfin_small.union hpart2).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hspread, hbridge⟩
  by_cases hle : n.minFac ≤ P_C
  · exact Or.inl ⟨hodd, hperf, hle, hspread⟩
  · push Not at hle
    have hexp_le : Real.exp (256 * C) ≤ (n.minFac : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hle.le)
    have hlog_ge : 256 * C ≤ Real.log (n.minFac : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hspread' : (nthLargestPrimeFactor n 1 : ℝ) ≤
        (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) := calc
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 := hspread
      _ = (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * (256 * C) := by ring
      _ ≤ (1 / 256 : ℝ) * (n.minFac : ℝ) ^ 2 * Real.log (n.minFac : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    exact Or.inr ⟨hodd, hperf, hspread', hbridge⟩

/-! ### Block 4 — Models M2/M3 Beyond-`θ = 2/3` by `(log log n)^{1/3}` (`EffectiveABC` Alone) -/

private theorem one_le_reducedTau_sbt (L : ℕ) : 1 ≤ reducedTau L := by
  by_cases hL : L ≤ 1
  · unfold reducedTau
    simp only [hL, ↓reduceIte, le_refl]
  · obtain ⟨_, _, M, _, _, hM1, _, _, hM_card, _⟩ := reducedTau_factorization_sbt (by omega : 2 ≤ L)
    rw [← hM_card]
    exact Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩

private theorem log_radical_sigma_prime_pow_le_reduced_tau_bt_allY_sbt {q L Y : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : 2 ≤ L) (hqY : q ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
  by_cases hY16 : 16 ≤ Y
  · exact log_radical_sigma_prime_pow_le_reduced_tau_bt hq hq3 hL hY16 hqY hSmooth
  · push Not at hY16
    have hY3 : 3 ≤ Y := le_trans hq3 hqY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogq_pos : 0 < Real.log (q : ℝ) :=
      lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_sbt
        (Real.log_le_log (by norm_num) (by exact_mod_cast hq3)))
    have hlogY_le4 : Real.log (Y : ℝ) ≤ 4 := by
      have hY_le16 : (Y : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        have h : Y ≤ 16 := by omega
        have h' : (Y : ℝ) ≤ 16 := by exact_mod_cast h
        linarith
      have h1 := Real.log_le_log hY_pos hY_le16
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [log_two_le_one_sbt]
    have hsqrt_logY_le2 : Real.sqrt (Real.log (Y : ℝ)) ≤ 2 := by
      have h := Real.sqrt_le_sqrt hlogY_le4
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsplit := log_radical_prod_sigma_same_L_le_reduced_tau_split (k := 1) (by decide)
      (q := fun _ : Fin 1 ↦ q) (fun i j _ ↦ Subsingleton.elim i j)
      (fun _ ↦ ⟨hq, hq3, hqY⟩) hL (fun _ ↦ hSmooth)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_one, one_mul] at hsplit
    have hsqrt_eq : Real.sqrt (Real.log (q : ℝ) * (Y : ℝ) * Real.log (Y : ℝ)) =
        Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) * Real.sqrt (Real.log (Y : ℝ)) := by
      rw [show Real.log (q : ℝ) * (Y : ℝ) * Real.log (Y : ℝ) =
        ((Y : ℝ) * Real.log (q : ℝ)) * Real.log (Y : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hsqrt_eq] at hsplit
    have h4_le : 4 * (reducedTau L : ℝ) *
        (Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) * Real.sqrt (Real.log (Y : ℝ))) ≤
        51 * (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_logY_le2
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (reducedTau L : ℝ))
          (Real.sqrt_nonneg ((Y : ℝ) * Real.log (q : ℝ))))
      have hnn : 0 ≤ (reducedTau L : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (q : ℝ)) := by positivity
      linarith
    linarith

/-- **Sub-`3/2` Wall with `1 / √(log P₁(n))` Gain (`EffectiveABC` Alone, ZERO `JRB`, ZERO GRH)**:
there exists `C > 0` such that for every OPN `n`, every subset `S ⊆ n.primeFactors`, and every
`T₀ ≥ 1` with `∀ q ∈ S, reducedTau (v_q(n) + 1) ≤ T₀`:
`∑ q ∈ S, v_q(n) * log q ≤ C * T₀ * P₁(n)^(3/2) / √(log P₁(n))`. -/
theorem opn_reduced_tau_bt_three_halves_div_sqrt_log_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ∀ S ⊆ n.primeFactors, ∀ T₀ : ℕ, 1 ≤ T₀ →
        (∀ q ∈ S, reducedTau (n.factorization q + 1) ≤ T₀) →
        ∑ q ∈ S, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
          C * (T₀ : ℝ) * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) /
            Real.sqrt (Real.log (nthLargestPrimeFactor n 1 : ℝ)) := by
  obtain ⟨hK_pos, hK_abc⟩ := hABC ((1 : ℝ) / 2) (by norm_num)
  let K₀ : ℝ := K ((1 : ℝ) / 2)
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_sbt
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : (0 : ℝ) ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]; linarith
  let C : ℝ := 9 * (A₁ + 153)
  refine ⟨C, by positivity, fun n hodd hperf S hSsub T₀ hT₀ hRed ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, hY3, _, _, hq_props⟩ := opn_smooth_props_sbt hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hT₀_ge1 : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  have hterm : ∀ q ∈ S,
      (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (A₁ + 153) * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y) := by
    intro q hqS
    have hq : q ∈ n.primeFactors := hSsub hqS
    obtain ⟨hq_pr, hq3, _, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    set e : ℕ := n.factorization q
    set L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) hqR3)
    have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
    have hlogq_le_Y : Real.log (q : ℝ) ≤ Real.log Y :=
      Real.log_le_log hq_pos (by dsimp only [Y]; exact_mod_cast hq_le_Y)
    obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_sbt (e := e) hq_pr
    have habc_lt := hK_abc 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hadd hcop
    have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      unfold radical
      exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
    have hrad_leR : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
        (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have : L - 1 = e := by omega
      rw [this]; exact_mod_cast hrad_le
    have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
        K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hrad_rpow : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
          ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)
      exact habc_lt.le.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
    have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
        Real.log K₀ + 3 * Real.log (q : ℝ) +
          (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
      rw [Nat.cast_pow, Real.log_pow,
        Real.log_mul hK_pos.ne'
          (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
        Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
        Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
        Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
      have : L - 1 = e := by omega
      rwa [this]
    have hsplit := log_radical_sigma_prime_pow_le_reduced_tau_bt_allY_sbt
      hq_pr hq3 hL2 hq_le_Y hSmooth'
    have hlogL_term : (3 / 2 : ℝ) * Real.log (L : ℝ) ≤
        ((1 / 2 : ℝ) * (L : ℝ) + (3 / 2 : ℝ) * Real.log 3) * Real.log (q : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
      have h2 : (3 / 2 : ℝ) * Real.log (L : ℝ) ≤ (1 / 2 : ℝ) * (L : ℝ) + (3 / 2 : ℝ) * Real.log 3 := by
        linarith
      exact h2.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
    have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
      (le_max_right 0 (Real.log K₀)).trans
        (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
    have hsqrt_q_le : Real.sqrt (Y * Real.log (q : ℝ)) ≤ Real.sqrt Y * Real.sqrt (Real.log Y) := by
      rw [Real.sqrt_mul hY_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogq_le_Y) (Real.sqrt_nonneg _)
    have hred_le : (reducedTau L : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hRed q hqS
    have h153_term : (153 / 2 : ℝ) * (reducedTau L : ℝ) * Real.sqrt (Y * Real.log (q : ℝ)) ≤
        (153 / 2 : ℝ) * (T₀ : ℝ) * (Real.sqrt Y * Real.sqrt (Real.log Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hred_le (by norm_num)) hsqrt_q_le
        (Real.sqrt_nonneg _) (by positivity)
    have hLlogq : (L : ℝ) * Real.log (q : ℝ) ≤
        A₁ * Real.log (q : ℝ) + 153 * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y) := by
      dsimp only [A₁, Y] at h153_term hsplit ⊢
      linarith
    have hlogq_le_sqrt : Real.log (q : ℝ) ≤ Real.sqrt Y * Real.sqrt (Real.log Y) := by
      have hlogY_le_Y : Real.log Y ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY_pos]
      have h1 : Real.sqrt (Real.log Y) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hlogY_le_Y
      calc
        Real.log (q : ℝ) ≤ Real.log Y := hlogq_le_Y
        _ = Real.sqrt (Real.log Y) * Real.sqrt (Real.log Y) := (Real.mul_self_sqrt hlogY_pos.le).symm
        _ ≤ Real.sqrt Y * Real.sqrt (Real.log Y) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have hA_term : A₁ * Real.log (q : ℝ) ≤ A₁ * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y) := by
      calc
        A₁ * Real.log (q : ℝ) ≤ A₁ * (Real.sqrt Y * Real.sqrt (Real.log Y)) :=
          mul_le_mul_of_nonneg_left hlogq_le_sqrt hA₁_pos.le
        _ ≤ A₁ * (T₀ : ℝ) * (Real.sqrt Y * Real.sqrt (Real.log Y)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₁_pos.le hT₀_ge1) (by positivity)
        _ = A₁ * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y) := by ring
    have he_le_L : (e : ℝ) * Real.log (q : ℝ) ≤ (L : ℝ) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ e) hlogq_pos.le
    linarith
  have hS_card : (S.card : ℝ) ≤ 9 * Y / Real.log Y := by
    have hsub : S ⊆ (Finset.Icc 1 Y_nat).filter (fun p ↦ p.Prime ∧ 1 ∣ p - 1) := by
      intro q hqS
      obtain ⟨hq_pr, _, _, _, hq_le_Y, _⟩ := hq_props q (hSsub hqS)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr, one_dvd _⟩
    have hbt1 := (brun_titchmarsh_mod_one_elementary 1 Y_nat (by decide)).1 (by omega)
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at hbt1
    exact (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans hbt1
  have hY32 : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one Y]
    rw [← Real.rpow_add hY_pos]; congr 1; norm_num
  have hsqrt_div : Real.sqrt (Real.log Y) / Real.log Y = 1 / Real.sqrt (Real.log Y) := by
    have hsq : Real.sqrt (Real.log Y) * Real.sqrt (Real.log Y) = Real.log Y :=
      Real.mul_self_sqrt hlogY_pos.le
    have hne : Real.sqrt (Real.log Y) ≠ 0 := (Real.sqrt_pos.mpr hlogY_pos).ne'
    conv_lhs => arg 2; rw [← hsq]
    field_simp [hne]
  calc
    ∑ q ∈ S, (n.factorization q : ℝ) * Real.log (q : ℝ)
        ≤ ∑ _q ∈ S, ((A₁ + 153) * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y)) :=
          Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((A₁ + 153) * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * Y / Real.log Y) * ((A₁ + 153) * (T₀ : ℝ) * Real.sqrt Y * Real.sqrt (Real.log Y)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
    _ = C * (T₀ : ℝ) * (Y * Real.sqrt Y) * (Real.sqrt (Real.log Y) / Real.log Y) := by
          dsimp only [C]; ring
    _ = C * (T₀ : ℝ) * Y ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log Y) := by
          rw [hY32, hsqrt_div]; ring

private theorem const_mul_log_rpow_le_rpow_sbt {B M η : ℝ}
    (hB : 0 < B) (_hM : 0 ≤ M) (hη : 0 < η) :
    ∃ Y₀ : ℝ, 3 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → B * (Real.log y) ^ M ≤ y ^ η := by
  set M' : ℝ := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left _ _
  have hM_le_M' : M ≤ M' := le_max_right _ _
  have hM'_pos : 0 < M' := by linarith
  set t : ℝ := η / (2 * M')
  have ht_pos : 0 < t := by positivity
  set K_bnd : ℝ := max 1 (B * (1 / t) ^ M')
  have hKbnd1 : 1 ≤ K_bnd := le_max_left _ _
  set Y₀ : ℝ := max 3 (K_bnd ^ (2 / η))
  refine ⟨Y₀, le_max_left _ _, fun y hy ↦ ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y :=
    lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) hy3)
  have hlogy_le : Real.log y ≤ (1 / t) * y ^ t := by
    have h1 : Real.log (y ^ t) ≤ y ^ t := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos t)]
    rw [Real.log_rpow hy_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / t)
    have hcancel : (1 / t) * (t * Real.log y) = Real.log y := by field_simp [ht_pos.ne']
    linarith
  have hlogy_pow : (Real.log y) ^ M ≤ (1 / t) ^ M' * y ^ (η / 2) := by
    calc
      (Real.log y) ^ M ≤ (Real.log y) ^ M' :=
        Real.rpow_le_rpow_of_exponent_le hlogy_gt1.le hM_le_M'
      _ ≤ ((1 / t) * y ^ t) ^ M' := Real.rpow_le_rpow (by linarith) hlogy_le hM'_pos.le
      _ = (1 / t) ^ M' * (y ^ t) ^ M' := Real.mul_rpow (by positivity) (by positivity)
      _ = (1 / t) ^ M' * y ^ (η / 2) := by
            rw [← Real.rpow_mul hy_pos.le]
            congr 2; dsimp only [t]; field_simp [hM'_pos.ne']
  have hKbnd_le : K_bnd ≤ y ^ (η / 2) := by
    have hy_ge : K_bnd ^ (2 / η) ≤ y := le_trans (le_max_right 3 _) hy
    have hpow := Real.rpow_le_rpow (by positivity) hy_ge (by positivity : (0 : ℝ) ≤ η / 2)
    rw [← Real.rpow_mul (by positivity),
      show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one] at hpow
    exact hpow
  calc
    B * (Real.log y) ^ M
        ≤ B * ((1 / t) ^ M' * y ^ (η / 2)) := mul_le_mul_of_nonneg_left hlogy_pow hB.le
    _ = (B * (1 / t) ^ M') * y ^ (η / 2) := by ring
    _ ≤ K_bnd * y ^ (η / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ y ^ (η / 2) * y ^ (η / 2) := mul_le_mul_of_nonneg_right hKbnd_le (by positivity)
    _ = y ^ η := by rw [← Real.rpow_add hy_pos]; congr 1; ring

open Classical in
/-- **Models M2/M3 Beyond-`θ = 2/3` by `(log log n)^{1/3}` (`EffectiveABC` ALONE, 0 `JRB`, 0 GRH, 0 `Poly`)**:
1. **Exact `(log log n)^{1/3}`**: for every `T₀ ≥ 1`, there exists `c₀ > 0` such that only
   finitely many OPNs satisfy `∀ q ∈ n.primeFactors, reducedTau (v_q + 1) ≤ T₀` and
   `P₁(n) ≤ c₀ * (log n)^{2/3} * (log log n)^{1/3}`;
2. **All `c > 0`, unbounded `reducedTau ≤ C₀ (log P₁)^α`, sublinear exceptions `|S_high| ≤ C₁ P₁^γ`**:
   for all `c > 0`, `C₀ > 0`, `0 ≤ C₁`, `γ < 1`, and `3 * β + 2 * α < 1`, only finitely many
   OPNs satisfy `|S_high| ≤ C₁ * P₁(n)^γ` and `P₁(n) ≤ c * (log n)^{2/3} * (log log n)^β`. -/
theorem finite_reduced_tau_beyond_two_thirds_loglog_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
    (∀ T₀ : ℕ, 1 ≤ T₀ → ∃ c₀ : ℝ, 0 < c₀ ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        (∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀) ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤
          c₀ * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)}.Finite) ∧
    (∀ {c C₀ C₁ α β γ : ℝ}, 0 < c → 0 < C₀ → 0 ≤ C₁ → γ < 1 → 3 * β + 2 * α < 1 →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        ((n.primeFactors.filter (fun q ↦
          C₀ * (Real.log (nthLargestPrimeFactor n 1 : ℝ)) ^ α <
            (reducedTau (n.factorization q + 1) : ℝ))).card : ℝ) ≤
          C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ γ ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤
          c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
            (Real.log (Real.log (n : ℝ))) ^ β}.Finite) := by
  obtain ⟨C, hC_pos, hsum_bt⟩ := opn_reduced_tau_bt_three_halves_div_sqrt_log_of_abc hABC
  constructor
  · -- Part 1: exact `(log log n) ^ (1 / 3)` for bounded `reducedTau ≤ T₀`
    intro T₀ hT₀
    have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    set CT : ℝ := C * (T₀ : ℝ)
    have hCT_pos : 0 < CT := by positivity
    set D_const : ℝ := CT ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3)
    have hD_pos : 0 < D_const := by positivity
    let c₀ : ℝ := 1 / (2 * D_const)
    refine ⟨c₀, by positivity, ?_⟩
    let Y₁ : ℕ := max 3 (Nat.ceil (max 1 CT ^ (2 : ℕ)) + 1)
    refine (dickson_odd_perfect_omega_le_finite Y₁).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hRed, hP1_le⟩
    obtain ⟨hn3, _, hY3, _, hY_le_n, hq_props⟩ := opn_smooth_props_sbt hodd hperf
    set Y_nat : ℕ := nthLargestPrimeFactor n 1
    set Y : ℝ := (Y_nat : ℝ)
    have hY_lt : Y_nat < Y₁ := by
      by_contra hge; push Not at hge
      have hY_pos : 0 < Y := Nat.cast_pos.mpr (by omega)
      have hlogY_gt1 : 1 < Real.log Y :=
        lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by dsimp only [Y]; exact_mod_cast hY3))
      have hlogY_pos : 0 < Real.log Y := by linarith
      have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
        lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hlogn_le : Real.log (n : ℝ) ≤ CT * Y ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log Y) := by
        rw [opn_log_eq_sum_factorization hperf]
        exact hsum_bt n hodd hperf n.primeFactors Finset.Subset.rfl T₀ hT₀ hRed
      have hCT_le_sqrtY : CT ≤ Y ^ ((1 : ℝ) / 2) := by
        have h1 : max 1 CT ^ (2 : ℕ) ≤ Y := by
          have hcast : (Nat.ceil (max 1 CT ^ (2 : ℕ)) + 1 : ℝ) ≤ Y := by
            dsimp only [Y]; exact_mod_cast le_trans (le_max_right 3 _) hge
          have hceil := Nat.le_ceil (max 1 CT ^ (2 : ℕ))
          linarith
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        push_cast at hpow
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
        exact (le_max_right 1 CT).trans hpow
      have hlogn_le_Y2 : Real.log (n : ℝ) ≤ Y ^ (2 : ℝ) := by
        have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log Y) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogY_gt1.le
        calc
          Real.log (n : ℝ) ≤ CT * Y ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log Y) := hlogn_le
          _ ≤ CT * Y ^ ((3 : ℝ) / 2) := div_le_self (by positivity) hsqrt_ge1
          _ ≤ Y ^ ((1 : ℝ) / 2) * Y ^ ((3 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hCT_le_sqrtY (by positivity)
          _ = Y ^ (2 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
      have hloglogn_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log Y := by
        have h := Real.log_le_log hlogn_pos hlogn_le_Y2
        rwa [Real.log_rpow hY_pos] at h
      have hlogn23 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
          CT ^ ((2 : ℝ) / 3) * Y / (Real.log Y) ^ ((1 : ℝ) / 3) := by
        have hpow := Real.rpow_le_rpow hlogn_pos.le hlogn_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
          Real.mul_rpow hCT_pos.le (by positivity),
          ← Real.rpow_mul hY_pos.le,
          show ((3 : ℝ) / 2) * (2 / 3) = 1 by norm_num, Real.rpow_one,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hlogY_pos.le,
          show ((1 : ℝ) / 2) * (2 / 3) = 1 / 3 by norm_num] at hpow
        exact hpow
      have hloglog13 : (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) ≤
          (2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.log Y) ^ ((1 : ℝ) / 3) := by
        have hpow := Real.rpow_le_rpow (Real.log_nonneg hlogn_gt1.le) hloglogn_le
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [Real.mul_rpow (by norm_num) hlogY_pos.le] at hpow
      have hprod_le : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
          (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) ≤ D_const * Y := by
        have hmul := mul_le_mul hlogn23 hloglog13
          (Real.rpow_nonneg (Real.log_nonneg hlogn_gt1.le) _) (by positivity)
        have hcancel : (CT ^ ((2 : ℝ) / 3) * Y / (Real.log Y) ^ ((1 : ℝ) / 3)) *
            ((2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.log Y) ^ ((1 : ℝ) / 3)) = D_const * Y := by
          have hne : (Real.log Y) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hlogY_pos _).ne'
          dsimp only [D_const]; field_simp [hne]
        linarith
      have hhalf : Y ≤ (1 / 2 : ℝ) * Y := by
        calc
          Y ≤ c₀ * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) := hP1_le
          _ = c₀ * ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)) := by ring
          _ ≤ c₀ * (D_const * Y) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (1 / 2 : ℝ) * Y := by dsimp only [c₀]; field_simp [hD_pos.ne']
      linarith
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y₁ := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_props q hq).1.one_le, le_trans (hq_props q hq).2.2.2.2.1 hY_lt.le⟩
    have hcard : n.primeFactors.card ≤ Y₁ := by
      calc n.primeFactors.card ≤ (Finset.Icc 1 Y₁).card := Finset.card_le_card hsub
        _ = Y₁ := by rw [Nat.card_Icc]; omega
    exact ⟨hodd, hperf, hcard⟩
  · -- Part 2: all `c > 0`, unbounded `reducedTau ≤ C₀ (log P₁)^α`, sublinear exceptions `|S_high| ≤ C₁ P₁^γ`
    intro c C₀ C₁ α β γ hc hC₀ hC₁ hγ hβα
    let δ : ℝ := (1 - γ) / 4
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨C_abc, hCabc_pos, habcδ⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ_pos
    set B_high : ℝ := (C₁ * C_abc + 1) / (C * C₀)
    have hBhigh_pos : 0 < B_high := by positivity
    obtain ⟨Y_high, _, hYhigh_dom⟩ :=
      const_mul_log_rpow_le_rpow_sbt hBhigh_pos (le_max_left 0 (3 / 2 - α)) (by positivity : 0 < 3 * δ)
    set K_tot : ℝ := 2 * C * C₀
    have hKtot_pos : 0 < K_tot := by positivity
    obtain ⟨Y_log, _, hYlog_dom⟩ :=
      const_mul_log_rpow_le_rpow_sbt hKtot_pos (le_max_left 0 (α - 1 / 2)) (by norm_num : (0 : ℝ) < 1 / 2)
    set κ : ℝ := (1 - (3 * β + 2 * α)) / 3
    have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
    set M_const : ℝ := c * K_tot ^ ((2 : ℝ) / 3) * max 1 ((2 : ℝ) ^ β)
    have hMconst_pos : 0 < M_const := by
      have : (0 : ℝ) < max 1 ((2 : ℝ) ^ β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    let Y_end : ℝ := max (Real.exp (Real.exp 1))
      (max (Real.exp ((M_const + 1) ^ (1 / κ))) (c ^ (3 : ℕ)))
    let Y_thr : ℕ := max 3 (max (Nat.ceil Y_high) (max (Nat.ceil Y_log) (Nat.ceil Y_end)))
    refine (dickson_odd_perfect_omega_le_finite Y_thr).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hShigh_card, hP1_le⟩
    obtain ⟨hn3, _, hY3, _, hY_le_n, hq_props⟩ := opn_smooth_props_sbt hodd hperf
    set Y_nat : ℕ := nthLargestPrimeFactor n 1
    set Y : ℝ := (Y_nat : ℝ)
    have hY_lt : Y_nat < Y_thr := by
      by_contra hge; push Not at hge
      have hY_pos : 0 < Y := Nat.cast_pos.mpr (by omega)
      have hlogY_gt1 : 1 < Real.log Y :=
        lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by dsimp only [Y]; exact_mod_cast hY3))
      have hlogY_pos : 0 < Real.log Y := by linarith
      have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
        lt_of_lt_of_le one_lt_log_three_sbt (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hY_ge_high : Y_high ≤ Y :=
        (Nat.le_ceil Y_high).trans (by
          dsimp only [Y]
          exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right 3 _)) hge)
      have hY_ge_log : Y_log ≤ Y :=
        (Nat.le_ceil Y_log).trans (by
          dsimp only [Y]
          exact_mod_cast le_trans
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 3 _))) hge)
      have hY_ge_end : Y_end ≤ Y :=
        (Nat.le_ceil Y_end).trans (by
          dsimp only [Y]
          exact_mod_cast le_trans
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 3 _))) hge)
      set S_high := n.primeFactors.filter (fun q ↦
        C₀ * (Real.log Y) ^ α < (reducedTau (n.factorization q + 1) : ℝ))
      set S_low := n.primeFactors.filter (fun q ↦
        ¬ C₀ * (Real.log Y) ^ α < (reducedTau (n.factorization q + 1) : ℝ))
      -- Bound `S_low` via Theorem 8
      have hsum_low : ∑ q ∈ S_low, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
          C * C₀ * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by
        set T₀ : ℕ := Nat.floor (C₀ * (Real.log Y) ^ α)
        by_cases hT0 : T₀ = 0
        · have hSlow_empty : S_low = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro q _ hnot
            push Not at hnot
            have hlt1 : C₀ * (Real.log Y) ^ α < 1 := by
              by_contra hge1; push Not at hge1
              have h1 : 1 ≤ T₀ := Nat.le_floor (by rw [Nat.cast_one]; exact hge1)
              omega
            have hred1 : (1 : ℝ) ≤ (reducedTau (n.factorization q + 1) : ℝ) := by
              exact_mod_cast one_le_reducedTau_sbt (n.factorization q + 1)
            linarith
          rw [hSlow_empty, Finset.sum_empty]
          positivity
        · have hT₀1 : 1 ≤ T₀ := by omega
          have hT₀_le : (T₀ : ℝ) ≤ C₀ * (Real.log Y) ^ α := Nat.floor_le (by positivity)
          have hRed_low : ∀ q ∈ S_low, reducedTau (n.factorization q + 1) ≤ T₀ := fun q hq ↦ by
            have hle : (reducedTau (n.factorization q + 1) : ℝ) ≤ C₀ * (Real.log Y) ^ α :=
              not_lt.mp (Finset.mem_filter.mp hq).2
            exact Nat.le_floor hle
          have hbt_low := hsum_bt n hodd hperf S_low (Finset.filter_subset _ _) T₀ hT₀1 hRed_low
          have hsqrt_rpow : (Real.log Y) ^ α / Real.sqrt (Real.log Y) = (Real.log Y) ^ (α - 1 / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hlogY_pos]
          calc
            ∑ q ∈ S_low, (n.factorization q : ℝ) * Real.log (q : ℝ)
                ≤ C * (T₀ : ℝ) * Y ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log Y) := hbt_low
            _ ≤ C * (C₀ * (Real.log Y) ^ α) * Y ^ ((3 : ℝ) / 2) / Real.sqrt (Real.log Y) := by
                  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₀_le hC_pos.le) (by positivity)
            _ = C * C₀ * Y ^ ((3 : ℝ) / 2) * ((Real.log Y) ^ α / Real.sqrt (Real.log Y)) := by ring
            _ = C * C₀ * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by rw [hsqrt_rpow]
      -- Bound `S_high` via `opn_exponent_and_largest_prime_two_thirds_of_abc`
      have hsum_high : ∑ q ∈ S_high, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
          C * C₀ * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by
        have hterm_h : ∀ q ∈ S_high,
            (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
              C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
          intro q hq
          have hqm := (Finset.mem_filter.mp hq).1
          have h1 := ((habcδ n hodd hperf).1 q hqm).2
          have h2 : (n.factorization q : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ _
          exact (mul_le_mul_of_nonneg_right h2
            (Real.log_nonneg (by exact_mod_cast (hq_props q hqm).1.one_le))).trans h1
        have hsum1 : ∑ q ∈ S_high, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
            (C₁ * C_abc) * Y ^ ((1 : ℝ) / 2 + γ + δ) * Real.log Y := by
          calc
            ∑ q ∈ S_high, (n.factorization q : ℝ) * Real.log (q : ℝ)
                ≤ ∑ _q ∈ S_high, (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
                  Finset.sum_le_sum hterm_h
            _ = (S_high.card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C₁ * Y ^ γ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
                  mul_le_mul_of_nonneg_right hShigh_card (by positivity)
            _ = (C₁ * C_abc) * (Y ^ γ * Y ^ ((1 : ℝ) / 2 + δ)) * Real.log Y := by ring
            _ = (C₁ * C_abc) * Y ^ ((1 : ℝ) / 2 + γ + δ) * Real.log Y := by
                  rw [← Real.rpow_add hY_pos, show γ + ((1 : ℝ) / 2 + δ) = 1 / 2 + γ + δ by ring]
        have hdom : (C₁ * C_abc) * (Real.log Y) ^ (3 / 2 - α) ≤ (C * C₀) * Y ^ (3 * δ) := by
          have h1 := hYhigh_dom Y hY_ge_high
          have hpow_le : (Real.log Y) ^ (3 / 2 - α) ≤ (Real.log Y) ^ (max 0 (3 / 2 - α)) :=
            Real.rpow_le_rpow_of_exponent_le hlogY_gt1.le (le_max_right 0 _)
          have h2 : B_high * (Real.log Y) ^ (3 / 2 - α) ≤ Y ^ (3 * δ) :=
            (mul_le_mul_of_nonneg_left hpow_le hBhigh_pos.le).trans h1
          have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos hC_pos hC₀).le
          have hcancel : (C * C₀) * (B_high * (Real.log Y) ^ (3 / 2 - α)) =
              (C₁ * C_abc + 1) * (Real.log Y) ^ (3 / 2 - α) := by
            dsimp only [B_high]; field_simp [hC_pos.ne', hC₀.ne']
          have hnn : 0 ≤ (Real.log Y) ^ (3 / 2 - α) := by positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdom
          (mul_nonneg (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2 + γ + δ))
            (Real.rpow_nonneg hlogY_pos.le (α - 1 / 2)))
        have hlhs_eq : (C₁ * C_abc) * (Real.log Y) ^ (3 / 2 - α) *
            (Y ^ ((1 : ℝ) / 2 + γ + δ) * (Real.log Y) ^ (α - 1 / 2)) =
            (C₁ * C_abc) * Y ^ ((1 : ℝ) / 2 + γ + δ) * Real.log Y := by
          have hlog_add : (Real.log Y) ^ (3 / 2 - α) * (Real.log Y) ^ (α - 1 / 2) = Real.log Y := by
            rw [← Real.rpow_add hlogY_pos]; norm_num
          calc
            _ = (C₁ * C_abc) * Y ^ ((1 : ℝ) / 2 + γ + δ) *
                  ((Real.log Y) ^ (3 / 2 - α) * (Real.log Y) ^ (α - 1 / 2)) := by ring
            _ = (C₁ * C_abc) * Y ^ ((1 : ℝ) / 2 + γ + δ) * Real.log Y := by rw [hlog_add]
        have hrhs_eq : (C * C₀) * Y ^ (3 * δ) *
            (Y ^ ((1 : ℝ) / 2 + γ + δ) * (Real.log Y) ^ (α - 1 / 2)) =
            C * C₀ * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by
          have hY_add : Y ^ (3 * δ) * Y ^ ((1 : ℝ) / 2 + γ + δ) = Y ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add hY_pos]; congr 1; dsimp only [δ]; ring
          calc
            _ = C * C₀ * (Y ^ (3 * δ) * Y ^ ((1 : ℝ) / 2 + γ + δ)) * (Real.log Y) ^ (α - 1 / 2) := by ring
            _ = C * C₀ * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by rw [hY_add]
        linarith
      have hlogn_le : Real.log (n : ℝ) ≤ K_tot * Y ^ ((3 : ℝ) / 2) * (Real.log Y) ^ (α - 1 / 2) := by
        rw [opn_log_eq_sum_factorization hperf]
        have hsplit := (Finset.sum_filter_add_sum_filter_not n.primeFactors
          (fun q ↦ C₀ * (Real.log Y) ^ α < (reducedTau (n.factorization q + 1) : ℝ))
          (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
        dsimp only [K_tot]
        linarith
      -- Bound `(log log n) ^ β ≤ max 1 (2 ^ β) * (log Y) ^ β` for BOTH `0 ≤ β` and `β < 0`
      have hloglog_pow : (Real.log (Real.log (n : ℝ))) ^ β ≤
          max 1 ((2 : ℝ) ^ β) * (Real.log Y) ^ β := by
        by_cases hβ0 : 0 ≤ β
        · have hlogn_le_Y2 : Real.log (n : ℝ) ≤ Y ^ (2 : ℝ) := by
            have h1 := hYlog_dom Y hY_ge_log
            have hpow_le : (Real.log Y) ^ (α - 1 / 2) ≤ (Real.log Y) ^ (max 0 (α - 1 / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hlogY_gt1.le (le_max_right 0 _)
            have h2 : K_tot * (Real.log Y) ^ (α - 1 / 2) ≤ Y ^ ((1 : ℝ) / 2) :=
              (mul_le_mul_of_nonneg_left hpow_le hKtot_pos.le).trans h1
            calc
              Real.log (n : ℝ) ≤ (K_tot * (Real.log Y) ^ (α - 1 / 2)) * Y ^ ((3 : ℝ) / 2) := by
                linarith
              _ ≤ Y ^ ((1 : ℝ) / 2) * Y ^ ((3 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_right h2 (by positivity)
              _ = Y ^ (2 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
          have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log Y := by
            have h := Real.log_le_log hlogn_pos hlogn_le_Y2
            rwa [Real.log_rpow hY_pos] at h
          have hpow := Real.rpow_le_rpow (Real.log_nonneg hlogn_gt1.le) hloglog_le hβ0
          rw [Real.mul_rpow (by norm_num) hlogY_pos.le] at hpow
          exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
        · push Not at hβ0
          have hee_le_Y : Real.exp (Real.exp 1) ≤ Y := le_trans (le_max_left _ _) hY_ge_end
          have hlogY_ge_e : Real.exp 1 ≤ Real.log Y := by
            have h := Real.log_le_log (Real.exp_pos _) hee_le_Y
            rwa [Real.log_exp] at h
          have hloglogn_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
            have hlogY_le_n : Real.log Y ≤ Real.log (n : ℝ) :=
              Real.log_le_log hY_pos (by dsimp only [Y]; exact_mod_cast hY_le_n)
            have h := Real.log_le_log (Real.exp_pos 1) (hlogY_ge_e.trans hlogY_le_n)
            rwa [Real.log_exp] at h
          have hβ_le1 : (Real.log (Real.log (n : ℝ))) ^ β ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hloglogn_ge1 hβ0.le
          have hY_le_c_logn : Y ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) := by
            calc
              Y ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (n : ℝ))) ^ β := hP1_le
              _ ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * 1 :=
                    mul_le_mul_of_nonneg_left hβ_le1 (by positivity)
              _ = c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) := mul_one _
          have hYc_le : (Y / c) ^ ((3 : ℝ) / 2) ≤ Real.log (n : ℝ) := by
            have hdiv : Y / c ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) := (div_le_iff₀' hc).mpr hY_le_c_logn
            have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 2)
            rw [← Real.rpow_mul hlogn_pos.le,
              show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hpow
            exact hpow
          have hc3_le_Y : c ^ (3 : ℕ) ≤ Y :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY_ge_end
          have hlogc_le : Real.log c ≤ (1 / 3 : ℝ) * Real.log Y := by
            have h := Real.log_le_log (pow_pos hc 3) hc3_le_Y
            rw [Real.log_pow] at h; push_cast at h; linarith
          have hlogY_le_loglogn : Real.log Y ≤ Real.log (Real.log (n : ℝ)) := by
            have h := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hY_pos hc) _) hYc_le
            rw [Real.log_rpow (div_pos hY_pos hc), Real.log_div hY_pos.ne' hc.ne'] at h
            linarith
          have hpow_anti : (Real.log (Real.log (n : ℝ))) ^ β ≤ (Real.log Y) ^ β :=
            Real.rpow_le_rpow_of_nonpos hlogY_pos hlogY_le_loglogn hβ0.le
          exact hpow_anti.trans (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))
      -- Combine with `(log n) ^ (2 / 3)` to contradict `Y ≤ c * (log n)^(2/3) * (log log n)^β`
      have hlogn23 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
          K_tot ^ ((2 : ℝ) / 3) * Y * (Real.log Y) ^ ((2 * α - 1) / 3) := by
        have hpow := Real.rpow_le_rpow hlogn_pos.le hlogn_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hKtot_pos.le (by positivity),
          ← Real.rpow_mul hY_pos.le,
          show ((3 : ℝ) / 2) * (2 / 3) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_mul hlogY_pos.le,
          show (α - 1 / 2) * (2 / 3) = (2 * α - 1) / 3 by ring] at hpow
        exact hpow
      have hM_lt_logκ : M_const < (Real.log Y) ^ κ := by
        have h1 : Real.exp ((M_const + 1) ^ (1 / κ)) ≤ Y :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY_ge_end
        have h2 : (M_const + 1) ^ (1 / κ) ≤ Real.log Y := by
          have h := Real.log_le_log (Real.exp_pos _) h1
          rwa [Real.log_exp] at h
        have h3 := Real.rpow_le_rpow (by positivity) h2 hκ_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at h3
        linarith
      have hY_lt_Y : Y < Y := by
        have h1 : Y ≤ M_const * Y * (Real.log Y) ^ (-κ) := by
          have hmul := mul_le_mul hlogn23 hloglog_pow
            (Real.rpow_nonneg (Real.log_nonneg hlogn_gt1.le) _) (by positivity)
          have hprod_eq : (K_tot ^ ((2 : ℝ) / 3) * Y * (Real.log Y) ^ ((2 * α - 1) / 3)) *
              (max 1 ((2 : ℝ) ^ β) * (Real.log Y) ^ β) =
              (K_tot ^ ((2 : ℝ) / 3) * max 1 ((2 : ℝ) ^ β)) * Y * (Real.log Y) ^ (-κ) := by
            have hexp : (Real.log Y) ^ ((2 * α - 1) / 3) * (Real.log Y) ^ β = (Real.log Y) ^ (-κ) := by
              rw [← Real.rpow_add hlogY_pos]; congr 1; dsimp only [κ]; ring
            calc
              _ = (K_tot ^ ((2 : ℝ) / 3) * max 1 ((2 : ℝ) ^ β)) * Y *
                    ((Real.log Y) ^ ((2 * α - 1) / 3) * (Real.log Y) ^ β) := by ring
              _ = (K_tot ^ ((2 : ℝ) / 3) * max 1 ((2 : ℝ) ^ β)) * Y * (Real.log Y) ^ (-κ) := by
                    rw [hexp]
          have hc_mul := mul_le_mul_of_nonneg_left (hprod_eq ▸ hmul) hc.le
          calc
            Y ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (n : ℝ))) ^ β := hP1_le
            _ = c * ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (Real.log (n : ℝ))) ^ β) := by ring
            _ ≤ c * ((K_tot ^ ((2 : ℝ) / 3) * max 1 ((2 : ℝ) ^ β)) * Y * (Real.log Y) ^ (-κ)) := hc_mul
            _ = M_const * Y * (Real.log Y) ^ (-κ) := by dsimp only [M_const]; ring
        have h2 : M_const * Y * (Real.log Y) ^ (-κ) < Y := by
          have hmul := mul_lt_mul_of_pos_right hM_lt_logκ
            (mul_pos hY_pos (Real.rpow_pos_of_pos hlogY_pos (-κ)))
          have hcancel : (Real.log Y) ^ κ * (Y * (Real.log Y) ^ (-κ)) = Y := by
            calc
              _ = Y * ((Real.log Y) ^ κ * (Real.log Y) ^ (-κ)) := by ring
              _ = Y * (Real.log Y) ^ (κ + -κ) := by rw [← Real.rpow_add hlogY_pos]
              _ = Y := by rw [add_neg_cancel, Real.rpow_zero, mul_one]
          linarith
        linarith
      exact lt_irrefl Y hY_lt_Y
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y_thr := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_props q hq).1.one_le, le_trans (hq_props q hq).2.2.2.2.1 hY_lt.le⟩
    have hcard : n.primeFactors.card ≤ Y_thr := by
      calc n.primeFactors.card ≤ (Finset.Icc 1 Y_thr).card := Finset.card_le_card hsub
        _ = Y_thr := by rw [Nat.card_Icc]; omega
    exact ⟨hodd, hperf, hcard⟩

/-! ### Block 5 — Dual Anti-Spoof & Concrete Witness Filter -/

/-- **Dual Anti-Spoof & Concrete Witness Filter (100% pure kernel)**:
certifies simultaneously:
- Descartes' spoof (`descartesSpoofNat = 198585576189`, `P₁ = 61`, `19 ∈ primeFactors`,
  `v_19 = 2`, `127.Prime`, `127 ∣ σ 1 (19 ^ 2)`, `61 < 127`);
- Voight's signed spoof (`P = -127`, `m = 9 * 7 * 11 * 19`, `(-127) % 4 = 1`, `-127 < 0`);
- Concrete cyclotomic evaluations `Φ_3(19) = 381 = 3 * 127` and `Φ_6(3) = 7`;
- Concrete Brun–Titchmarsh progression count `π(30; 6, 1) = |{7, 13, 19}| = 3`;
- Concrete `reducedTau` collapses `reducedTau (3 ^ 10) = 1` and `reducedTau (2 * 5 ^ 7) ≤ 2`. -/
theorem descartes_voight_bt_m1_m3_antispoof_filter :
    descartesSpoofNat = 198585576189 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    19 ∈ descartesSpoofNat.primeFactors ∧
    descartesSpoofNat.factorization 19 = 2 ∧
    Nat.Prime 127 ∧
    127 ∣ σ 1 (19 ^ 2) ∧
    61 < 127 ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    (-127 : ℤ) % 4 = 1 ∧
    (-127 : ℤ) < 0 ∧
    (Polynomial.cyclotomic 3 ℤ).eval (19 : ℤ) = 381 ∧
    (Polynomial.cyclotomic 6 ℤ).eval (3 : ℤ) = 7 ∧
    ((Finset.Icc 1 30).filter (fun p ↦ p.Prime ∧ 6 ∣ p - 1)).card = 3 ∧
    reducedTau (3 ^ 10) = 1 ∧
    reducedTau (2 * 5 ^ 7) ≤ 2 := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩ := descartesSpoof_joint_radical_critical_anti_spoof
  obtain ⟨hv1, hv2, _, hv4, _⟩ := voight_spoof
  have hphi1 : ∀ q : ℕ, (Polynomial.cyclotomic 1 ℤ).eval (q : ℤ) = (q : ℤ) - 1 := fun q ↦ by
    rw [Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hphi3_19 : (Polynomial.cyclotomic 3 ℤ).eval (19 : ℤ) = 381 := by
    have hprod := eval_cyclotomic_prod_sbt (n := 3) (q := 19) (by decide)
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3), hphi1 19] at hprod
    push_cast at hprod; omega
  have hphi2_3 : (Polynomial.cyclotomic 2 ℤ).eval (3 : ℤ) = 4 := by
    have hprod := eval_cyclotomic_prod_sbt (n := 2) (q := 3) (by decide)
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), hphi1 3] at hprod
    push_cast at hprod; omega
  have hphi3_3 : (Polynomial.cyclotomic 3 ℤ).eval (3 : ℤ) = 13 := by
    have hprod := eval_cyclotomic_prod_sbt (n := 3) (q := 3) (by decide)
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3), hphi1 3] at hprod
    push_cast at hprod; omega
  have hphi6_3 : (Polynomial.cyclotomic 6 ℤ).eval (3 : ℤ) = 7 := by
    have hprod := eval_cyclotomic_prod_sbt (n := 6) (q := 3) (by decide)
    have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 6), hphi1 3] at hprod
    push_cast at hprod
    rw [hphi2_3, hphi3_3] at hprod
    omega
  have hbt30 : ((Finset.Icc 1 30).filter (fun p ↦ p.Prime ∧ 6 ∣ p - 1)).card = 3 := by decide
  exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hv1, hv2, hv4, hphi3_19, hphi6_3, hbt30,
    reducedTau_prime_pow (by norm_num) 10,
    reducedTau_two_mul_prime_pow (by norm_num) 7⟩

end Strategy.Proofs
