module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.AssemblyStatus
-- Target A (Wall 1)
public import Strategy.Proofs.MultiColorOmegaAndMertensMod5Mod13
public import Strategy.Proofs.MonochromaticCoreABCKill
public import Strategy.Proofs.LeakingCascadeAndTopShellKColorKill
public import Strategy.Proofs.ZeroPolyKColorCascadeAndBeyondQuadModelM1
-- Target B (Wall 2 & Lock C)
public import Strategy.Proofs.LockCOmegaThreeTotalZeroPolyClosure
public import Strategy.Proofs.LockCOmegaFourZeroPolyHirzebruch
public import Strategy.Proofs.LockCOmegaFourG1AndE0FourZeroPoly
public import Strategy.Proofs.LockCOmegaFourQminAndQ3ZeroPoly
public import Strategy.Proofs.LockCOmegaFourNuclearZeroPolyClosure
public import Strategy.Proofs.LockCOmegaFourFinalPocketsZeroPolyClosure
public import Strategy.Proofs.LockCAlphaGeFiveOmegaThreeEngine
public import Strategy.Proofs.LockCAlphaGeFiveOmegaThreeZeroPolyClosure
public import Strategy.Proofs.PolyQuadrinomialAndWhiteBoxOPNKill
-- Target C (Lock B)
public import Strategy.Proofs.LockBRecordTelescopingAndStaircaseKill
public import Strategy.Proofs.LockBZeroPolySchwartzZippelJRB
public import Strategy.Proofs.LockBZeroPolyInterWallSynergy
public import Strategy.Proofs.AlphaMod16AndCompositeClosure
public import Strategy.Proofs.UniformMordellAndGRHLittlewoodOPNClosure
-- Target D (Radical Wall 1/2 & Exact Tier C)
public import Strategy.Proofs.TargetDSliceClosureBreakthrough
public import Strategy.Proofs.TargetDRadicalAtlasAndPell7
public import Strategy.Proofs.SliceIIICase1bThreeDvdGapCutoff
public import Strategy.Proofs.TargetDSliceIISharpenedAndAlphaMod8Closure
public import Strategy.Proofs.TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths
-- Target E (Asymptotic m-Smooth)
public import Strategy.Proofs.ModLConservationAndSublinearH2Wall
public import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
public import Strategy.Proofs.UnconditionalSelbergSieveSuperNorton
public import Strategy.Proofs.AllOddPrimeSelbergAndUnconditionalSuperNorton
public import Strategy.Proofs.TwoZoneSelbergStretchedExpSuperNorton
public import Strategy.Proofs.BakerWigertAndReducedTauCriticalWall
public import Strategy.Proofs.ModelM3ExtremalConcentrationAndUnboundedEllPowerWall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Overnight Walls Breakthrough Synthesis (`OvernightWallsBreakthroughSynthesis`)

Capstone master synthesis module (fully verified, kernel-clean, zero new global typeclass
declarations [`IMP-06`], strictly anti-`IMP-12`) unifying all **30** overnight campaign modules across
all **5** research targets (Target A: Wall 1; Target B: Wall 2 & Lock C; Target C: Lock B;
Target D: Radical Wall 1/2 & Exact Tier C; Target E: Asymptotic `m`-Smooth) together with
`AcquaahKonyagin`, `TopPrimeZeroPolyE0TwoAndResidual`, `LockCHirzebruchTruncatedVojta`, and
`AssemblyStatus`.

## 5 Exported Headline Theorems

1. `overnight_global_zero_poly_prime_corridor_three_tenths_and_subpoly_two_thirds` — **Cross-Wall
   Synergy Gem 1** under `EffectiveABCConjectureStmt K` + `TruncatedVojtaSigmaSurfaceStmt` alone
   (ZERO `Poly`, ZERO `JRB`, ZERO `M4`, ZERO GRH): zero-`+δ` sub-polynomial `2/3` lower corridor
   `(log n)^(2/3) * exp(-C₂ log log n / log log log n) ≤ P₁(n)` paired with a **brand-new global
   ALL-OPN `3/10 + δ` upper corridor** `P₁(n) ≤ C · n^(3/10 + δ)` strictly shattering `4/13 + δ`.
2. `overnight_zero_grh_super_norton_and_all_alpha_lock_c_flat_upgrade` — **Cross-Wall Synergy
   Gem 2** under `EffectiveABCConjectureStmt K` + `TruncatedVojtaSigmaSurfaceStmt` alone (ZERO GRH,
   ZERO `Poly`, ZERO `JRB`): 100% unconditional (0-GRH) `SuperNortonConcentrationStmt` + stretched-
   exponential / quasi-polynomial finiteness, paired with 100% zero-`Poly` closure of
   `ω(P.index) ≤ 3` across ALL `P.α ≥ 1`, simultaneous upgrade of all three Lock C flat locks to
   `4 ≤ ω(P.index)`, and the General-`k` Nuclear Two-Unbounded-Exponents Theorem.
3. **Part AA** (`overnight_walls_breakthrough_unconditional_master`) — 100% unconditional
   (`0` conjectures) master synthesis across all 5 Targets A–E.
4. **Part BB** (`overnight_walls_breakthrough_conditional_master`) — Unified conditional master
   synthesis across all 5 Targets A–E under explicit standard literature hypotheses.
5. **Part CC** (`overnight_walls_breakthrough_antispoof_master`) — Unified pure-`ℕ`/`ℤ` anti-spoof
   and concrete-witness certification across all 5 Targets A–E, including `3/10 < 4/13`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma Classical

/-! ### Private Arithmetic Helpers for the Global `3/10 + δ` Upper Corridor -/

private lemma sigma_prime_pow_geom_eq_owbs {q : ℕ} (hq : q.Prime) :
    ∀ k : ℕ, (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1
  | 0 => by rw [sigma_one_prime_pow hq 0]; simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | k + 1 => by
      have ih := sigma_prime_pow_geom_eq_owbs hq k
      have hstep : σ 1 (q ^ (k + 1)) = σ 1 (q ^ k) + q ^ (k + 1) := by
        rw [sigma_one_prime_pow hq (k + 1), sigma_one_prime_pow hq k, Finset.sum_range_succ]
      have hpk1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq.pos
      have hmul_sub : (q - 1) * q ^ (k + 1) = q ^ (k + 2) - q ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul]; congr 1; ring
      have hle : q ^ (k + 1) ≤ q ^ (k + 2) := Nat.pow_le_pow_right hq.pos (by omega)
      rw [hstep, mul_add, ih, hmul_sub, show k + 1 + 1 = k + 2 from rfl]; omega

private lemma prime_pow_lt_sigma_owbs {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq e]
  have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ e), pow_zero] at hsum; omega

private lemma k_exp_le_owbs {ε eR : ℝ} (hε6 : ε ≤ 1 / 6) (heR : 3 ≤ eR) :
    ε + (2 + 3 * ε) / (2 * eR) ≤ (1 + ε) / 2 := by
  have heR_pos : 0 < eR := by linarith
  rw [← sub_nonneg, show (1 + ε) / 2 - (ε + (2 + 3 * ε) / (2 * eR)) =
    (eR - 2 - ε * (eR + 3)) / (2 * eR) by field_simp [heR_pos.ne']; ring]
  exact div_nonneg (by nlinarith) (by linarith)

private lemma D_ge_owbs {ε eR : ℝ} (hε : 0 < ε) (heR : 3 ≤ eR) :
    5 / 3 + ε / 2 ≤ 2 - 1 / eR + ε * (1 - 3 / (2 * eR)) := by
  have heR_pos : 0 < eR := by linarith
  have h1 : 1 / eR ≤ 1 / 3 := by rw [div_le_div_iff₀ heR_pos (by norm_num)]; linarith
  have h2 : 3 / (2 * eR) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  nlinarith

private lemma exp_le_three_tenths_plus_delta_owbs {ε δ D : ℝ}
    (hε : 0 < ε) (hεδ : ε ≤ δ) (hD : 5 / 3 + ε / 2 ≤ D) :
    (1 + ε) / 2 * (1 / D) ≤ (3 : ℝ) / 10 + δ := by
  rw [show (1 + ε) / 2 * (1 / D) = (1 + ε) / (2 * D) by rw [div_mul_div_comm, mul_one],
    div_le_iff₀ (by linarith)]
  nlinarith

private lemma nat_pow_le_mul_pow_imp_rpow_owbs {a c n d e : ℕ}
    (hn : 0 < n) (hc : 1 ≤ c) (hd : 0 < d) (h : a ^ d ≤ c * n ^ e) :
    (a : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ ((e : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : (a : ℝ) ^ (d : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (e : ℝ) := by
    have h1 : ((a ^ d : ℕ) : ℝ) ≤ ((c * n ^ e : ℕ) : ℝ) := by exact_mod_cast h
    simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast] using h1
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg a) _) hcast (one_div_pos.mpr hd_pos).le
  rw [← Real.rpow_mul (Nat.cast_nonneg a), mul_one_div_cancel hd_pos.ne', Real.rpow_one,
    Real.mul_rpow (by linarith) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le, mul_one_div] at hroot
  have hc_le : (c : ℝ) ^ (1 / (d : ℝ)) ≤ (c : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hc_ge1 (by rw [div_le_one hd_pos]; exact_mod_cast hd)).trans
      (Real.rpow_one _).le
  exact hroot.trans (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hn_pos.le _))

/-- Uniform `EffectiveABC` `3/10 + δ` bound for ALL `e₀ ≥ 3` (`ε := min (1/6) δ`):
with `ε ≤ 1/6`, `ε + (2 + 3ε)/(2e) ≤ (1 + ε)/2` and `D = 2 - 1/e + ε(1 - 3/(2e)) ≥ 5/3 + ε/2`,
giving `((1 + ε)/2) / D ≤ (3 + 3ε)/(10 + 3ε) < 3/10 + ε ≤ 3/10 + δ`. -/
private lemma abc_e_ge_three_three_tenths_plus_delta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ → (P.p : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ) := by
  set ε : ℝ := min (1 / 6) δ
  have hε : 0 < ε := lt_min (by norm_num) hδ
  have hε6 : ε ≤ 1 / 6 := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set B : ℝ := 3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K ε
  set C : ℝ := max 1 B
  refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd he3 ↦ ?_⟩
  set e := P.m.factorization q₀; set k := σ 1 (q₀ ^ (2 * e)) / P.p; set m' := P.m / q₀ ^ e
  obtain ⟨hq₀_pr, _, hq₀3, _, hm_eq, hm'_pos, _, hσq_eq, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hmaster := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  set eR : ℝ := (e : ℝ)
  have heR_ge3 : (3 : ℝ) ≤ eR := by dsimp only [eR, e]; exact_mod_cast he3
  have heR_pos : (0 : ℝ) < eR := by linarith
  have hq2e_lt : q₀ ^ (2 * e) < k * P.p := by rw [← hσq_eq]; exact prime_pow_lt_sigma_owbs hq₀_pr (by omega)
  have h2kp_lt : 2 * k * P.p < 3 * q₀ ^ (2 * e) := by
    rw [mul_assoc, ← hσq_eq]
    have hmul := sigma_prime_pow_geom_eq_owbs hq₀_pr (2 * e)
    have hmul2 : (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * e))) < (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by
      calc (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * e))) = 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * e))) := by ring
        _ = 2 * (q₀ ^ (2 * e + 1) - 1) := by rw [hmul]
        _ < 2 * q₀ ^ (2 * e + 1) := by have : 1 ≤ q₀ ^ (2 * e + 1) := Nat.one_le_pow _ _ hq₀_pr.pos; omega
        _ = (2 * q₀) * q₀ ^ (2 * e) := by rw [pow_succ]; ring
        _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul2
  have hn_eq : n = P.p * q₀ ^ (2 * e) * m' ^ 2 := by
    conv_lhs => rw [P.hn_eq]; change P.p ^ P.α * P.m ^ 2
    rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e 2]; ring
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n := by
    calc 2 * k * P.p ^ 2 * m' ^ 2 = (2 * k * P.p) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ (2 * e)) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2kp_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p * q₀ ^ (2 * e) * m' ^ 2) := by ring
      _ = 3 * n := by conv_rhs => rw [hn_eq]
  have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hm'_pos (radical_dvd_self hm'_pos.ne').1
  have hm'2_lt : (k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) := by
    have hc : ((2 * k * P.p ^ 2 * m' ^ 2 : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2kp2m'2
    push_cast at hc; linarith
  have hkp2_pos : 0 < (k : ℝ) * (P.p : ℝ) ^ 2 := by positivity
  have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
      ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
    have h1 : (radical m' : ℝ) ^ (1 + ε) ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
      have heq : ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) = (m' : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast (m' : ℝ) 2, ← Real.rpow_mul hm'_pos_r.le]; congr 1; push_cast; ring
      rw [heq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
    calc (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
        ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
      _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
          rw [← Real.mul_rpow (sq_nonneg _) hkp2_pos.le]; congr 1; ring
      _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
  have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
      (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by
    have hq2e_r : (q₀ : ℝ) ^ (2 * eR) < (k : ℝ) * (P.p : ℝ) := by
      have hc : ((q₀ ^ (2 * e) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq2e_lt
      simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq2e_r (by positivity : 0 < (2 + 3 * ε) / (2 * eR))
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at h
    rwa [show 2 * eR * ((2 + 3 * ε) / (2 * eR)) = 2 + 3 * ε by field_simp [heR_pos.ne']] at h
  have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
      (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
    rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le, show (2 : ℕ) * ((1 + ε) / 2) = 1 + ε by push_cast; ring]
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
      rw [show (2 + ε : ℝ) = 1 + (1 + ε) by ring]
      conv_rhs => rw [Real.rpow_add hp_pos, Real.rpow_one]
    calc (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε))
        = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) := by ring
      _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by rw [hp_add]
  have hk_pow_le : (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (k_exp_le_owbs hε6 heR_ge3)
  set D : ℝ := 2 - 1 / eR + ε * (1 - 3 / (2 * eR))
  have hD_ge : 5 / 3 + ε / 2 ≤ D := D_ge_owbs hε heR_ge3
  have hD_gt1 : (1 : ℝ) < D := by linarith
  have hD_pos : 0 < D := by linarith
  have hp_D_lt : (P.p : ℝ) ^ D < B * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hp_split : (P.p : ℝ) ^ (2 + ε) = (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [D]; field_simp [heR_pos.ne']; ring
    have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by positivity
    have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D <
        ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D
            = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := by rw [hlhs_eq, hp_split]; ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
        _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := mul_lt_mul_of_pos_left hrad_mul (by positivity)
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
              ((k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)))) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by gcongr
        _ = B * ((k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; dsimp only [B]; ring
        _ = B * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by rw [← Real.rpow_add hk_pos]
        _ ≤ B * (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep hfac_pos.le
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_D_lt (one_div_pos.mpr hD_pos)
  rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
  have hB_le : B ^ (1 / D) ≤ C :=
    (Real.rpow_le_rpow (by positivity) (le_max_right 1 B) (one_div_pos.mpr hD_pos).le).trans
      ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B)
        (by rw [div_le_one hD_pos]; exact hD_gt1.le)).trans (Real.rpow_one C).le)
  exact le_trans hroot.le (mul_le_mul hB_le (Real.rpow_le_rpow_of_exponent_le hn_ge1
    (exp_le_three_tenths_plus_delta_owbs hε hεδ hD_ge)) (Real.rpow_nonneg hn_pos.le _) (by positivity))

/-- Brand-new global ALL-OPN `3/10 + δ` upper bound under `EffectiveABC` + `TruncatedVojta` alone
(ZERO `Poly`, ZERO `JRB`, ZERO `M4`, ZERO GRH), combining all 6 branches:
(i) `P₁ ≠ P.p` (`1/4`), (ii) `5 ≤ P.α` (`1/5`), (iii) `P.α = 1, e₀ = 1` (`2/7 + δ`),
(iv) `P.α = 1, e₀ = 2, f = 0` (`2/7 + δ`), (v) `P.α = 1, e₀ = 2, f = 1` (`3/10`, uncond.),
(vi) `P.α = 1, 3 ≤ e₀` (`3/10 + δ`). -/
private lemma odd_perfect_largest_prime_three_tenths_global_zero_poly
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ) := by
  obtain ⟨C₁, _, h_e1⟩ := alpha_one_e1_all_top_prime_two_sevenths_of_effective_abc K hABC δ hδ
  obtain ⟨C₂, _, h_e2f0⟩ := hirzebruch_vojta_e0_two_two_sevenths hTV hδ
  obtain ⟨C₃, _, h_e3⟩ := abc_e_ge_three_three_tenths_plus_delta K hABC δ hδ
  set C : ℝ := max (max (max C₁ C₂) C₃) 8
  have hC_ge8 : (8 : ℝ) ≤ C := le_max_right _ _
  have hC_ge1 : (1 : ℝ) ≤ C := by linarith
  have hC_pos : 0 < C := by linarith
  have hC₁_le : C₁ ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC₂_le : C₂ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC₃_le : C₃ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hn_pf_ne : n.primeFactors.Nonempty := by
    rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
  set P₁ := nthLargestPrimeFactor n 1
  have hP₁_mem : P₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
  by_cases hP₁_p : P₁ = P.p
  · rw [hP₁_p]
    by_cases hα5 : 5 ≤ P.α
    · -- Branch (ii): `5 ≤ P.α` gives `P.p ^ 5 ≤ n` (`1/5 < 3/10 + δ`).
      have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
      have hp5_le : P.p ^ 5 ≤ 1 * n ^ 1 := by
        rw [one_mul, pow_one]; conv_rhs => rw [P.hn_eq]
        exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5) (Nat.le_mul_of_pos_right _ (pow_pos hm_pos 2))
      have h1 := nat_pow_le_mul_pow_imp_rpow_owbs hperf.2 le_rfl (by decide : 0 < 5) hp5_le
      calc (P.p : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by simpa only [Nat.cast_one, Nat.cast_ofNat] using h1
        _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ) :=
            mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) hC_pos.le
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      obtain ⟨q₀, e, _, k, _, hq₀_m, hq₀_pr, _, _, _, he_eq, _, _, _, hσq_eq, _, _, _, _, _, _, _, _⟩ :=
        alpha_one_euler_gen_decomp hodd hperf P hα1
      have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := ⟨k, by rw [← he_eq, hσq_eq]; ring⟩
      rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨
          3 ≤ P.m.factorization q₀) with he_eq1 | he_eq2 | he_ge3
      · -- Branch (iii): `P.α = 1, e₀ = 1` gives `2/7 + δ < 3/10 + δ`.
        have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
          rw [he_eq1, mul_one, sigma_one_prime_pow hq₀_pr 2]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        exact ((h_e1 n hodd hperf P q₀ hα1 hq₀_m he_eq1 (hσq2 ▸ hp_dvd)).1).trans (mul_le_mul hC₁_le
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
      · -- Branches (iv)–(v): `P.α = 1, e₀ = 2`.
        have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
          rw [he_eq2, show 2 * 2 = 4 by norm_num, sigma_one_prime_pow hq₀_pr 4]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
        obtain ⟨hf_le1, hf1_imp, _⟩ :=
          alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he_eq2 (hσq4 ▸ hp_dvd)
        rcases (by omega : ((P.p + 1) / 2).factorization q₀ = 1 ∨
            ((P.p + 1) / 2).factorization q₀ = 0) with hf1 | hf0
        · -- Branch (v): `f = 1` gives unconditional `P.p ^ 10 < 8 * n ^ 3` (`3/10 < 3/10 + δ`).
          have hp10 : P.p ^ 10 ≤ 8 * n ^ 3 := by
            have h := hf1_imp hf1
            have hr : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
            omega
          have h1 := nat_pow_le_mul_pow_imp_rpow_owbs hperf.2 (by decide : 1 ≤ 8) (by decide : 0 < 10) hp10
          calc (P.p : ℝ) ≤ (8 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 10) := by simpa only [Nat.cast_ofNat] using h1
            _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ) :=
                mul_le_mul hC_ge8 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                  (Real.rpow_nonneg hn_pos.le _) hC_pos.le
        · -- Branch (iv): `f = 0` gives `¬ (q₀ ∣ P.p + 1)`, hence Hirzebruch–Vojta `2/7 + δ`.
          have hq₀_ne2 : q₀ ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by
            rw [P.hn_eq]; exact dvd_mul_of_dvd_right
              (dvd_pow (h2 ▸ Nat.dvd_of_mem_primeFactors hq₀_m) (by decide : 2 ≠ 0)) _))
          have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
          have hndvd : ¬ (q₀ ∣ P.p + 1) := fun hd ↦ by
            have hhalf_ne : (P.p + 1) / 2 ≠ 0 := by omega
            have h2mul : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
            have hq₀_half : q₀ ∣ (P.p + 1) / 2 :=
              ((Nat.coprime_primes hq₀_pr Nat.prime_two).mpr hq₀_ne2).dvd_of_dvd_mul_left (by rwa [h2mul])
            have := (hq₀_pr.dvd_iff_one_le_factorization hhalf_ne).mp hq₀_half; omega
          exact (h_e2f0 n P q₀ hα1 hq₀_m he_eq2 (by rwa [he_eq2] at hp_dvd) hndvd).trans (mul_le_mul hC₂_le
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
      · -- Branch (vi): `P.α = 1, 3 ≤ e₀` gives `3/10 + δ` via `abc_e_ge_three_three_tenths_plus_delta`.
        exact (h_e3 n q₀ hodd hperf P hα1 hq₀_m hp_dvd he_ge3).trans
          (mul_le_mul_of_nonneg_right hC₃_le (Real.rpow_nonneg hn_pos.le _))
  · -- Branch (i): non-Euler prime `P₁ ≠ P.p` gives unconditional `P₁ ^ 4 < n` (`1/4 < 3/10 + δ`).
    have hP₁_4 : P₁ ^ 4 ≤ 1 * n ^ 1 := by
      rw [one_mul, pow_one]
      exact (non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p).le
    have h1 := nat_pow_le_mul_pow_imp_rpow_owbs hperf.2 le_rfl (by decide : 0 < 4) hP₁_4
    calc (P₁ : ℝ) ≤ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by simpa only [Nat.cast_one, Nat.cast_ofNat] using h1
      _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ) :=
          mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
            (Real.rpow_nonneg hn_pos.le _) hC_pos.le

/-! ### 1. Cross-Wall Synergy Gem 1 (`3/10 + δ` Upper Corridor × Zero-`+δ` Sub-Polynomial `2/3` Lower Corridor) -/

/-- **Cross-Wall Synergy Gem 1** under `EffectiveABCConjectureStmt K` +
`TruncatedVojtaSigmaSurfaceStmt` ALONE (ZERO `Poly`, ZERO `JRB`, ZERO `M4`, ZERO GRH):
1. **Zero-`+δ` Sub-Polynomial `2/3` Lower Corridor & Local Exponent / Log-`n` Wall**:
   `v_q(n) + 1 ≤ √Y · exp(C₁ log Y / log log Y)`, `log n ≤ Y^(3/2) · exp(C₁ log Y / log log Y)`,
   and `(log n)^(2/3) · exp(-C₂ log log n / log log log n) ≤ P₁(n)`.
2. **Global ALL-OPN `3/10 + δ` Upper Corridor** (strictly shattering `4/13 + δ`):
   for every `δ > 0`, `P₁(n) ≤ C · n^(3/10 + δ)` for EVERY odd perfect number `n`. -/
theorem overnight_global_zero_poly_prime_corridor_three_tenths_and_subpoly_two_thirds
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    (∃ Y₀ : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → Y₀ ≤ nthLargestPrimeFactor n 1 →
        (∀ q ∈ n.primeFactors, ((n.factorization q + 1 : ℕ) : ℝ) ≤
          Real.sqrt (nthLargestPrimeFactor n 1 : ℝ) *
            Real.exp (C₁ * Real.log (nthLargestPrimeFactor n 1 : ℝ) /
              Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ)))) ∧
        Real.log (n : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) *
          Real.exp (C₁ * Real.log (nthLargestPrimeFactor n 1 : ℝ) /
            Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ))) ∧
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.exp (-(C₂ * Real.log (Real.log (n : ℝ)) /
          Real.log (Real.log (Real.log (n : ℝ))))) ≤ (nthLargestPrimeFactor n 1 : ℝ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 10 + δ)) :=
  ⟨opn_subpoly_three_halves_all_exp_of_abc hABC,
   odd_perfect_largest_prime_three_tenths_global_zero_poly K hABC hTV⟩

/-! ### 2. Cross-Wall Synergy Gem 2 (0-GRH Super-Norton × All-`α` Lock C Flat Upgrade) -/

/-- **Cross-Wall Synergy Gem 2** under `EffectiveABCConjectureStmt K` +
`TruncatedVojtaSigmaSurfaceStmt` ALONE (ZERO GRH, ZERO `Poly`, ZERO `JRB`):
1. **100% Unconditional (ZERO GRH!) Super-Norton Discharge + Stretched-Exponential &
   Quasi-Polynomial Finiteness** for bounded-`m`-exponent and roughness-bounded OPNs.
2. **100.00% Zero-`Poly`, Zero-`JRB` Closure of `ω(P.index) ≤ 3` across ALL `P.α ≥ 1`**,
   simultaneous upgrade of all three Lock C flat locks (`ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`,
   `ResLockCOmegaGe3GGt1`) to `4 ≤ ω(P.index)`, PLUS the General-`k` Nuclear
   Two-Unbounded-Exponents Theorem. -/
theorem overnight_zero_grh_super_norton_and_all_alpha_lock_c_flat_upgrade
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    (SuperNortonConcentrationStmt ∧
      (∀ (K_e : ℕ), 1 ≤ K_e →
        (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) →
          Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
          Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
          (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ))) ∧
        (∀ {C A : ℝ}, 0 < C → 0 < A →
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
            (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) ∧
            (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite ∧
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
            (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) ∧
            (omega n : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite)) ∧
      (∀ (B : ℕ), 3 ≤ B → ∀ {β C₀ : ℝ}, β < 2 → 0 < C₀ →
        (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
          ((n.primeFactors.filter (fun q ↦
            ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            C₀ * (n.minFac : ℝ) ^ β →
          Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
          Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
          (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ))) ∧
        (∀ {C A : ℝ}, 0 < C → 0 < A →
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧
            ((n.primeFactors.filter (fun q ↦
              ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
              C₀ * (n.minFac : ℝ) ^ β ∧
            (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite ∧
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧
            ((n.primeFactors.filter (fun q ↦
              ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
              C₀ * (n.minFac : ℝ) ^ β ∧
            (omega n : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite))) ∧
    ((∃ B : ℕ,
        (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.p ^ P.α < P.m → omega P.index ≤ 3 → n < B) ∧
        (∀ (a b R K_d S n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          ResLockCAlphaGe5 a b R K_d S n P → 4 ≤ omega P.index) ∧
        (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3G1 R K_d M n P q₀ → 4 ≤ omega P.index) ∧
        (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3GGt1 R K_d M n P q₀ → 4 ≤ omega P.index)) ∧
      (∀ (k E : ℕ), 2 ≤ k → ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = k → B ≤ n →
        ∃ a ∈ P.index.primeFactors, ∃ b ∈ P.index.primeFactors.erase a,
          E < P.m.factorization a ∧ E < P.m.factorization b)) :=
  ⟨⟨super_norton_concentration_unconditional,
    unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite,
    fun B hB {_β _C₀} hβ hC₀ ↦
      unconditional_roughness_bounded_stretched_exp_and_quasipoly_finite B hB hβ hC₀⟩,
   ⟨lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta K hABC hTV,
    lock_c_general_k_two_unbounded_exps_forced_of_abc K hABC⟩⟩

/-! ### 3. Part AA — 100% Unconditional Master Synthesis Across All 5 Targets A–E -/

/-- **Part AA — 100% Unconditional Overnight Breakthrough Master Synthesis** (`0` conjectures)
bundling headline unconditional theorems across all 5 Targets A–E. -/
theorem overnight_walls_breakthrough_unconditional_master :
    -- Target A: iso-scalar Ω-conservation (`α > 2E`, `α = 1` impossible), `(6,10,12)` Mertens spread, sharp multicolor peeling
    ((∀ {n E : ℕ} (P : OddPerfectParams n), 1 ≤ E → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E) →
        2 * (nthLargestPrimeFactor n 1) ^ (2 * E) ≤ n.minFac ^ (2 * E + 1) →
        P.α + 2 ≤ bigOmega (σ 1 (P.p ^ P.α)) ∧
        (n.minFac ^ (P.α + 1) ≤ P.s * P.v ^ 2 ∧ P.s * P.v ^ 2 < P.p ^ P.α) ∧ 2 * E < P.α) ∧
      (∀ {n E : ℕ} (P : OddPerfectParams n), P.α = 1 → 1 ≤ E →
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ E) →
        2 * (nthLargestPrimeFactor n 1) ^ (2 * E) ≤ n.minFac ^ (2 * E + 1) → False) ∧
      ((∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
          (∀ q ∈ n.primeFactors, q % 7 = 1 ∨ q % 11 = 1 ∨ q % 13 = 1) →
          (n.minFac : ℝ) ^ (7 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ)) ∧
        (∀ A : ℕ, 1 ≤ A → ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), P₀ ≤ n.minFac → P.α ≤ A →
          (∀ q ∈ P.m.primeFactors,
            P.m.factorization q = 3 ∨ P.m.factorization q = 5 ∨ P.m.factorization q = 6) →
          (n.minFac : ℝ) ^ (7 : ℕ) < (nthLargestPrimeFactor n 1 : ℝ))) ∧
      (∀ {A A_leak B E_A : Finset ℕ} {eA : ℕ → ℕ} {K L : ℕ},
        (∀ e ∈ E_A, 1 ≤ e) → (hBne : B.Nonempty) → (∑ e ∈ E_A, 2 * e) + 1 ≤ K →
        (∀ q ∈ A, q.Prime ∧ Odd q ∧ eA q ∈ E_A ∧ 2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1)) →
        (∀ r ∈ B, r.Prime ∧ Odd r ∧ ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1) →
        (∀ r ∈ B, K ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card) →
        (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) → B.max' hBne < 2 ^ L * B.min' hBne →
        let S_E := ∑ e ∈ E_A, 2 * e; let e_max := E_A.sup id; let Δ := K - S_E
        (2 * e_max - 1) * Δ ^ L * B.card ≤ ((Δ + S_E * (2 * e_max - 1)) ^ L - Δ ^ L) * A_leak.card)) ∧
    -- Target B: `Φ₃` reciprocal no-square, `α ≥ 5` small index prime, diagonal quadrinomial & white-box OPN kills
    ((∀ q₃ q₄ : ℕ, q₃.Prime → q₄.Prime → q₃ < q₄ → ¬ (q₄ ∣ q₃ ^ 2 + q₃ + 1 ∧ q₃ ^ 2 ∣ q₄ ^ 2 + q₄ + 1)) ∧
      (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        ∃ q ∈ P.index.primeFactors, q < ((P.α + 1) / 2) * (P.p + 1)) ∧
      (∀ c₀ c₁ c₂ c₃ : ℤ, c₀ ≠ 0 → c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 → ∀ A B C : ℕ, 1 ≤ A → 1 ≤ B → 1 ≤ C →
        ∃ M : ℕ, ∀ q₀ q₁ q₂ : ℕ, q₀.Prime → q₁.Prime → q₂.Prime → q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →
          (c₀ : ℚ) * ((q₀ ^ A : ℚ)⁻¹) + (c₁ : ℚ) * ((q₁ ^ B : ℚ)⁻¹) +
            (c₂ : ℚ) * ((q₂ ^ C : ℚ)⁻¹) + (c₃ : ℚ) = 0 → q₀ ≤ M ∧ q₁ ≤ M ∧ q₂ ≤ M) ∧
      (∀ {H n q_a q_b q₀ : ℕ}, 1 ≤ H → ∀ (P : OddPerfectParams n), P.α = 1 →
        P.index.primeFactors = {q_a, q_b, q₀} → q_a < q_b → q_a ≠ q₀ → q_b ≠ q₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.m.factorization q_a = 1 → P.m.factorization q_b = 1 →
        MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ((q_a ^ 3 : ℚ)⁻¹) else ((q_b ^ 3 : ℚ)⁻¹))
          (zhangPoly H) = 0 → q_a ≤ H ^ 2 + H + 1 ∧ q_b ≤ (H + 1) ^ 2) ∧
      (∀ {n q₀ q₁ q₂ : ℕ} (P : OddPerfectParams n), P.α = 1 → q₀ < q₁ → q₁ < q₂ →
        P.index.primeFactors = {q₀, q₁, q₂} → P.m.factorization q₀ = 1 →
        P.m.factorization q₁ = 1 → P.m.factorization q₂ = 1 →
        MvPolynomial.aeval (fun i : Fin 3 ↦ ((![q₀, q₁, q₂] i ^ 3 : ℚ)⁻¹)) threeAPPolyThreeVar ≠ 0)) ∧
    -- Target C: flat `v_q = 1` Lock B kill, `α ∈ [5, 173]` unconditional closure, `α ∈ {33, 81, 145}` anatomy
    ((∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p = 1) →
        let V := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
        9 * 4 ^ V * ((V - 2) / 2).factorial ^ 4 < 625 * P.p ^ (2 * (P.α - V)) ∧ (V = P.α → False)) ∧
      (∀ {n : ℕ} (P : OddPerfectParams n), 5 ≤ P.α → P.α ≤ 173 →
        let k := (P.α + 1) / 2
        ∃ sA sB x y : ℕ, Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧
          Nat.Coprime sA sB ∧ σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
          (P.α ∉ ({33, 81, 145} : Finset ℕ) → 7 ≤ sB ∧ 2 ≤ omega P.s)) ∧
      (∀ {n : ℕ} (P : OddPerfectParams n), 5 ≤ P.α →
        let k := (P.α + 1) / 2
        ∃ sA sB x y : ℕ, Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧
          Nat.Coprime sA sB ∧ σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
          (P.α = 33 → sA % 8 = 1 ∧ 17 ≤ sA ∧ 137 ≤ P.s ∧
            ((2 ≤ omega P.s ∧ (P.p % 8 = 5 → 3 ≤ sB) ∧ (P.p % 16 = 9 → 5 ≤ sB) ∧
              (P.p % 16 = 1 → 17 ≤ sB)) ∨
             (sB = 1 ∧ P.p % 16 = 1 ∧ P.p ^ 17 + 1 = 2 * y ^ 2 ∧
              (∃ t : ℕ, Odd t ∧ P.p + 1 = 7650 * t ^ 2) ∧ 7649 ≤ P.p ∧ 255 ∣ P.v ∧
              3 ∣ n ∧ 5 ∣ n ∧ 17 ∣ n ∧ 65025 ∣ n ∧
              (∀ r : ℕ, r.Prime → Odd r →
                r ∣ (P.p - 1) * (P.p ^ 2 + 1) * (P.p ^ 4 + 1) * (P.p ^ 8 + 1) →
                have : Fact (Nat.Prime 17) := ⟨by norm_num⟩; legendreSym 17 (r : ℤ) = 1)))) ∧
          (P.α = 81 → sB = 1 → P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 89298 * t ^ 2) ∧
            89297 ≤ P.p ∧ 1353 ∣ P.v ∧ 3 ∣ n ∧ 11 ∣ n ∧ 41 ∣ n) ∧
          (P.α = 145 → sB = 1 → P.p % 16 = 1 ∧ (∃ t : ℕ, Odd t ∧ P.p + 1 = 30225650 * t ^ 2) ∧
            30225649 ≤ P.p ∧ 33215 ∣ P.v ∧ 5 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 73 ∣ n))) ∧
    -- Target D: `r ≤ 71`, global unconditional radical `39/62` + `e₁ = 1` sqfree `8/31`, `H1 f ≥ 1` `11/20`
    ((∀ {n q₀ r t_r : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 → P.p ∣ q₀ ^ 2 + q₀ + 1 → q₀ < P.p →
        r.Prime → Odd r → r ^ 2 + r + 1 = t_r * q₀ → r ^ 2 ∣ (P.p + 1) / 2 →
        r ≤ 71 ∧ q₀ ≤ 5113 ∧ P.p ≤ 26147883) ∧
      (∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → (radical n) ^ 62 < C * n ^ 39) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → (radical n : ℝ) ≤ C * (n : ℝ) ^ ((39 : ℝ) / 62)) ∧
        (∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 → P.p ∣ q₀ ^ 2 + q₀ + 1 →
          (∀ r ∈ (P.m / q₀).primeFactors, q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) → P.m.factorization r = 1) →
          P.p ^ 31 < C * n ^ 8 ∧ (nthLargestPrimeFactor n 1) ^ 31 < C * n ^ 8)) ∧
      (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        q₀ ∈ P.m.primeFactors → 2 ≤ P.m.factorization q₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ ∣ (P.p + 1) / 2 →
        let e₀ := P.m.factorization q₀
        10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) < 3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1) ∧
        (radical n) ^ (12 * e₀ - 4) < 2 * n ^ (6 * e₀ - 1))) ∧
    -- Target E: 0-GRH Super-Norton, stretched-exp bounded-`m`-exp & roughness-bounded finiteness, unbounded `ℓ`-power conservation
    (SuperNortonConcentrationStmt ∧
      (∀ (K_e : ℕ), 1 ≤ K_e →
        (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) →
          Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
          Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧ (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ))) ∧
        (∀ {C A : ℝ}, 0 < C → 0 < A →
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
            (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) ∧
            (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite ∧
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
            (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K_e) ∧
            (omega n : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite)) ∧
      (∀ (B : ℕ), 3 ≤ B → ∀ {β C₀ : ℝ}, β < 2 → 0 < C₀ →
        (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
          ((n.primeFactors.filter (fun q ↦
            ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            C₀ * (n.minFac : ℝ) ^ β →
          Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
          Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧ (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ))) ∧
        (∀ {C A : ℝ}, 0 < C → 0 < A →
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧
            ((n.primeFactors.filter (fun q ↦
              ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
              C₀ * (n.minFac : ℝ) ^ β ∧
            (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite ∧
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧
            ((n.primeFactors.filter (fun q ↦
              ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
              C₀ * (n.minFac : ℝ) ^ β ∧
            (omega n : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite)) ∧
      (∀ {n ℓ : ℕ}, Odd n → Nat.Perfect n → ℓ.Prime → Odd ℓ →
        let D_pow := n.primeFactors.filter (fun q ↦ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
        let B₁ := D_pow.filter (fun q ↦ q % ℓ = 1); let B_ne1 := D_pow.filter (fun q ↦ q % ℓ ≠ 1)
        let H := n.primeFactors \ D_pow
        B₁.card ≤ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) ∧
        (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) ≤ n.factorization ℓ ∧
        ∏ q ∈ B_ne1, q ^ n.factorization q ≤
          ℓ ^ n.factorization ℓ * ∏ r ∈ H.filter (fun r ↦ r % ℓ = 1), r ^ n.factorization r ∧
        (D_pow.Nonempty → ∏ q ∈ B_ne1, q ^ n.factorization q <
          ℓ ^ n.factorization ℓ * ∏ r ∈ H.filter (fun r ↦ r % ℓ = 1), r ^ n.factorization r))) :=
  ⟨⟨@opn_isoscalar_omega_conservation_forces_alpha_gt_two_E, @opn_alpha_one_no_isoscalar_pure_nat,
    tripartite_6_10_12_mertens_scale_spread, @iso_scalar_multicolor_dyadic_peeling_sharp⟩,
   ⟨phi3_reciprocal_no_sq_dvd_pure_nat, @opn_alpha_ge_five_exists_small_index_prime,
    diagonal_quadrinomial_unconditional_finite, @zhangPoly_unconditional_whitebox_kill_on_opn_omega3,
    @threeAPPolyThreeVar_impossible_on_opn_omega3_e1⟩,
   ⟨@lockB_flat_val_one_full_sqfreeS_impossible_pure_nat,
    fun P hα5 hα173 ↦ by
      obtain ⟨sA, sB, x, y, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
        opn_alpha_five_to_173_unconditional_closure P hα5 hα173
      exact ⟨sA, sB, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    @opn_alpha_33_81_145_forced_anatomy⟩,
   ⟨@alpha_one_e1_prime_sq_dvd_half_succ_le_71, odd_perfect_unconditional_radical_thirtynine_sixtyseconds,
    odd_perfect_unconditional_radical_39_62_real_and_e1_sqfree_8_31, @alpha_one_H1_f1_unconditional_rad_bound⟩,
   ⟨super_norton_concentration_unconditional, unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite,
    fun B hB {_β _C₀} hβ hC₀ ↦ unconditional_roughness_bounded_stretched_exp_and_quasipoly_finite B hB hβ hC₀,
    @opn_unbounded_ell_power_conservation_pure_nat⟩⟩

/-! ### 4. Part BB — Unified Conditional Master Synthesis Across All 5 Targets A–E -/

/-- **Part BB — Unified Conditional Overnight Breakthrough Master Synthesis** across ALL 5
Targets A–E under explicit standard literature hypotheses from `Assumptions/ExternalConjectures.lean`. -/
theorem overnight_walls_breakthrough_conditional_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hBaker : BakerExplicitABCStmt)
    (K4 : ℝ → ℝ) (h4ABC : FourTermABCConjectureStmt K4) (hM4 : MinimalFourTermExceptionStmt)
    (hJ : JointRadicalBoundStmt) (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (hUM : UniformMordellHyperellipticTwistStmt)
    (hGL : ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber)
    (hOR : OchemRaoUpdatedLowerBoundStmt) :
    -- Target A: zero-`Poly` `k`-color leaking cascade, sub-scale `(6,10,12)` rigidity, monochromatic core kill
    ((∀ (E_A : Finset ℕ), E_A.Nonempty → (∀ e ∈ E_A, 1 ≤ e) → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 2 * b < 3 * a →
        let S_E := ∑ e ∈ E_A, 2 * e; let e_max := E_A.sup id
        ∃ (D₀ : ℕ) (M : ℝ), 0 < M ∧ ∀ (V_B : ℕ), S_E + D₀ + 1 ≤ V_B →
          let Δ := V_B - D₀ - S_E; let ρ : ℝ := 1 + ((S_E * (2 * e_max - 1) : ℕ) : ℝ) / (Δ : ℝ)
          let γ : ℝ := Real.log ρ / Real.log 2
          ∀ (n : ℕ), Odd n → Nat.Perfect n →
            ∀ (A A_leak B : Finset ℕ) (eA : ℕ → ℕ) (hBne : B.Nonempty),
              A ⊆ n.primeFactors → B ⊆ n.primeFactors → M < (B.min' hBne : ℝ) →
              (∀ r ∈ B, ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1) →
              (∀ q ∈ A, eA q ∈ E_A ∧ n.factorization q = 2 * eA q ∧
                2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1) ∧ q ^ a ≤ (B.min' hBne) ^ b) →
              (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) →
              (∀ r ∈ B, V_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
              (B.card : ℝ) ≤ (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) *
                ((B.max' hBne : ℝ) / (B.min' hBne : ℝ)) ^ γ * (A_leak.card : ℝ) ∧
              (A.card : ℝ) ≤ (S_E : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ)) ∧
      (∀ (E_set : Finset ℕ), (∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime) → ∀ a b : ℕ, 1 ≤ b → b < a →
        (∃ M : ℝ, 0 < M ∧ ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          (∀ e ∈ E_set, ¬ (2 * e + 1) ∣ n) → ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → ¬ r ∣ σ 1 (P.p ^ P.α) →
            (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
              q ^ a ≤ r ^ b ∧ P.m.factorization q ∈ E_set) →
            2 * P.m.factorization r ≤
              ∑ e ∈ E_set.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e) ∧
        (∃ M₆ : ℝ, 0 < M₆ ∧ ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          (¬ 7 ∣ n ∧ ¬ 11 ∣ n ∧ ¬ 13 ∣ n) → ∀ r ∈ P.m.primeFactors, M₆ < (r : ℝ) → ¬ r ∣ σ 1 (P.p ^ P.α) →
            (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
              q ^ a ≤ r ^ b ∧ P.m.factorization q ∈ ({3, 5, 6} : Finset ℕ)) →
            (P.m.factorization r = 5 → r % 13 = 1) ∧ (P.m.factorization r = 6 → r % 77 = 1) ∧
            (P.m.factorization r = 3 → r % 11 = 1 ∨ r % 13 = 1))) ∧
      (∀ (E : Finset ℕ), (∀ e ∈ E, 1 ≤ e) → ∀ {η ε₀ : ℝ}, 0 < η → 0 < ε₀ →
        (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
              (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ)),
            (1 : ℝ) / (q : ℝ) ≤ ((∑ e ∈ E, omega (2 * e + 1) : ℕ) : ℝ) * C *
              (nthLargestPrimeFactor n 1 : ℝ) ^ (-(η / 2))) ∧
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          ε₀ ≤ ∑ q ∈ (E.biUnion (fun e ↦ monoHitSet n e P)).filter
              (fun q : ℕ ↦ (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ (q : ℝ)),
            (1 : ℝ) / (q : ℝ)}.Finite)) ∧
    -- Target B: `ω(d) ≤ 3` all-`α`, `ω(d) = 4` nuclear & final pockets, all-dim quadrinomials
    ((∃ B : ℕ,
        (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.p ^ P.α < P.m → omega P.index ≤ 3 → n < B) ∧
        (∀ (a b R K_d S n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          ResLockCAlphaGe5 a b R K_d S n P → 4 ≤ omega P.index) ∧
        (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3G1 R K_d M n P q₀ → 4 ≤ omega P.index) ∧
        (∀ (R K_d M n : ℕ), B ≤ n → Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3GGt1 R K_d M n P q₀ → 4 ≤ omega P.index)) ∧
      (∀ (E : ℕ), ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ q₄ q₀ : ℕ),
        P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ → P.index.primeFactors = {q₁, q₂, q₃, q₄} →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → B ≤ n →
        (q₀ = q₄ ∧ P.m.factorization q₄ = 1 ∧
          ∃ a ∈ ({q₁, q₂, q₃} : Finset ℕ), ∃ b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a,
            E < P.m.factorization a ∧ E < P.m.factorization b) ∨
        (q₀ = q₄ ∧ P.m.factorization q₄ = 2 ∧ P.m.factorization q₃ = 1 ∧ E < P.m.factorization q₁ ∧ E < P.m.factorization q₂) ∨
        (q₀ = q₃ ∧ (P.m.factorization q₃ = 1 ∨ P.m.factorization q₃ = 2) ∧ P.m.factorization q₄ = 1 ∧
          E < P.m.factorization q₁ ∧ E < P.m.factorization q₂) ∨
        ((q₀ = q₁ ∨ q₀ = q₂) ∧ P.m.factorization q₃ = 1 ∧ P.m.factorization q₄ = 1 ∧
          E < P.m.factorization q₁ ∧ E < P.m.factorization q₂)) ∧
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ q₃ q₄ a b : ℕ),
        P.α = 1 → q₁ < q₂ → q₂ < q₃ → q₃ < q₄ → P.index.primeFactors = {q₁, q₂, q₃, q₄} →
        q₄ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₄ ^ (2 * P.m.factorization q₄)) → P.m.factorization q₄ = 1 →
        a ∈ ({q₁, q₂, q₃} : Finset ℕ) → b ∈ ({q₁, q₂, q₃} : Finset ℕ).erase a →
        14 ≤ P.m.factorization a → 14 ≤ P.m.factorization b →
        q₄ ∣ σ 1 (a ^ (2 * P.m.factorization a)) → q₄ ∣ σ 1 (b ^ (2 * P.m.factorization b)) → n < B) ∧
      (∀ {k : ℕ} (P : MvPolynomial (Fin k) ℤ), P.support.card = 4 → ∀ (L : Fin k → ℕ), (∀ j, 1 ≤ L j) →
        ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) < 1 / 3 → ∃ M : ℕ, ∀ q : Fin k → ℕ, (∀ i, (q i).Prime) →
        Function.Injective q → MvPolynomial.aeval (fun i : Fin k ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 → ∃ i : Fin k, q i ≤ M) ∧
      (∀ {k : ℕ} (P : MvPolynomial (Fin k) ℤ), P.support.card = 4 → ∀ (L : Fin k → ℕ), (∀ j, 1 ≤ L j) →
        ∑ j : Fin k, (1 : ℝ) / (L j : ℝ) < 1 → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (M : ℕ), P_exc ≠ 0 ∧
          ∀ q : Fin k → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
            MvPolynomial.aeval (fun i : Fin k ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 → (∃ i : Fin k, q i ≤ M) ∨
            ∃ α₀ α₁ α₂ : Fin k →₀ ℕ, α₀ ∈ P.support ∧ α₁ ∈ P.support ∧ α₂ ∈ P.support ∧
              α₀ ≠ α₁ ∧ α₀ ≠ α₂ ∧ α₁ ≠ α₂ ∧ MvPolynomial.aeval (fun j : Fin 2 ↦
                if j = 0 then ((P.coeff α₁ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₁ i) /
                  ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)
                else ((P.coeff α₂ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₂ i) /
                  ((P.coeff α₀ : ℚ) * ∏ i, ((q i ^ L i : ℚ)⁻¹) ^ α₀ i)) P_exc = 0)) ∧
    -- Target C: Lock B fixed-`k = 2, 3` 0-`Poly` good edges / 2-cycles / high-indeg kill, `s_B` `abc`, UniformMordell × GRH-Littlewood
    ((∀ {ε : ℝ}, 0 < ε → ∃ D₂ P₂ α₀ B : ℕ, 5 ≤ α₀ ∧ ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P₂ < P.p →
        let S1 := eulerPreimagesSqfreeS P; let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
        ∃ E_bad : Finset (ℕ × ℕ), E_bad ⊆ S1 ×ˢ S1 ∧
          (∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad)).card ≤ D₂) ∧
          (∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad)).card ≤ D₂) ∧
          (∀ W ⊆ S1, ∀ φ : ℕ → ℕ, (∀ w ∈ W, φ w ∈ S1 ∧ φ w ∣ lockBCofactor P w ∧ (φ w, w) ∉ E_bad) →
            ((∑ w ∈ W, (v (φ w) - 1) : ℕ) : ℝ) < ε * (P.α : ℝ))) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ D₂ P₂ α₀ B : ℕ, 5 ≤ α₀ ∧ ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n),
        P.m < P.p ^ P.α → α₀ ≤ P.α → B ≤ n → P₂ < P.p →
        let S1 := eulerPreimagesSqfreeS P
        ∃ E_bad2 : Finset (ℕ × ℕ), E_bad2 ⊆ S1 ×ˢ S1 ∧
          (∀ w ∈ S1, (S1.filter (fun r ↦ (r, w) ∈ E_bad2)).card ≤ D₂) ∧
          (∀ r ∈ S1, (S1.filter (fun w ↦ (r, w) ∈ E_bad2)).card ≤ D₂) ∧
          (eulerPreimagesValSum P (S1.filter (fun q ↦ ∃ r ∈ S1,
            r ≠ q ∧ q ∣ lockBCofactor P r ∧ r ∣ lockBCofactor P q ∧ (q, r) ∉ E_bad2)) : ℝ) < ε * (P.α : ℝ)) ∧
      (∀ (M₀ : ℕ), 1 ≤ M₀ → ∃ D_star : ℕ,
        (∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n), 5 ≤ P.α → P.m < P.p ^ P.α →
          266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 →
          (eulerPreimagesSqfreeS P).Nonempty → (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False) ∧
        (∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), ResLockBNot3 a b R S n P →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False) ∧
        (∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), ResLockBAlphaGe17 a b R S n P →
          (∀ q ∈ eulerPreimagesSqfreeS P, (q ^ 2 + q + 1).factorization P.p ≤ M₀) →
          (∀ w ∈ eulerPreimagesSqfreeS P, D_star ≤ (lockBInNeighbors P {w}).card) → False)) ∧
      (∀ {n : ℕ} (P : OddPerfectParams n), 5 ≤ P.α → let k := (P.α + 1) / 2
        ∃ sA sB x y : ℕ, Squarefree sA ∧ Squarefree sB ∧ P.s = sA * sB ∧ P.v = x * y ∧ Nat.Coprime sA sB ∧
          σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧ P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
          (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7) ∧
      (∀ B_s B_k : ℕ, {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ^ P.α ∧ 13 ≤ P.α ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.s → ℓ ≤ B_s) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k)}.Finite) ∧
      (∀ K_idx D M : ℕ, {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        omega P.index ≤ K_idx ∧ (P.m.primeFactors.filter (fun q ↦ P.m.factorization q ≤ 2)).card ≤ M ∧
        ∀ q ∈ P.m.primeFactors, 3 ≤ P.m.factorization q →
          ∃ d_q w_q : ℕ, 0 < d_q ∧ Squarefree d_q ∧ d_q ≤ D ∧
            q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w_q ^ 2}.Finite)) ∧
    -- Target D: `3 ∤ n` Slice (ii) `e₀ ≥ 5 → False`, Slice (iii) Case 1b `3 ∤ n` & bounded `|S₁₁|`/`e₃`, Pell-7 `4/7 + δ`, `e₀ = 1` `2/7 + δ` & `2/3 + δ`
    ((K (1 / 48) ≤ (10 : ℝ) ^ 4 → ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          5 ≤ P.m.factorization q₀ → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → False) ∧
      (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          (∃ r ∈ P.m.primeFactors, P.m.factorization r = 2 ∧ q₀ ^ 2 ∣ σ 1 (r ^ 4)) → n ≤ B) ∧
      (∀ E₃ : ℕ, ∃ B : ℕ,
        (∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 →
          ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) → P.m.factorization 3 ≤ E₃ → n ≤ B) ∧
        (∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 → B < n → ∀ P : OddPerfectParams n, P.α = 1 →
          ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) → E₃ < P.m.factorization 3 ∧
          2 * E₃ < ((P.m.primeFactors \ {q₀, r, 3}).filter (fun q ↦ P.m.factorization q = 1 ∧ q % 3 = 1)).card)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧ (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 → P.p ∣ q₀ ^ 2 + q₀ + 1 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧ (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ), P_exc ≠ 0 ∧ 0 < C ∧
        ∀ (n q₀ : ℕ) (P : OddPerfectParams n), P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 1 → P.p ∣ σ 1 (q₀ ^ 2) → ¬ (q₀ ∣ P.p + 1) →
          let g : ℕ := σ 1 (q₀ ^ 2) / P.p
          MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then ((g : ℚ) * (q₀ : ℚ)) / (q₀ : ℚ) ^ 3
            else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 3) P_exc ≠ 0 →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + δ))) ∧
    -- Target E: Model M1 beyond `D = 2`, Baker explicit `abc`, Model M2/M3 `reducedTau` & triple-extremal concentration (`JRB`), uniform-in-`ℓ` `θ > 2/3` (`EffectiveABC`)
    ((∀ (PS : Finset ℕ), (∀ r ∈ PS, r.Prime ∧ Odd r) → ∀ {D C C₁ : ℝ}, 2 ≤ D → D < 4 → 0 < C → 0 < C₁ →
        (∀ {α : ℝ}, α < 2 - D / 2 → {n : ℕ | Odd n ∧ Nat.Perfect n ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D ∧
          (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
            (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) ∧
          (∀ ℓ : ℕ, ℓ.Prime → n.minFac ≤ ℓ →
            ((n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ) ≤
              C₁ * (n.minFac : ℝ) ^ α)}.Finite) ∧
        (D < 8 / 3 → ∀ {γ : ℝ}, γ < 4 - 3 * D / 2 → {n : ℕ | Odd n ∧ Nat.Perfect n ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D ∧
          (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
            (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) ∧
          let H_p1 := n.primeFactors.filter (fun q ↦ ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))
          ((H_p1.image (fun q ↦ n.factorization q + 1)).card : ℝ) ≤ C₁ * (n.minFac : ℝ) ^ γ}.Finite)) ∧
      (∃ Y₀ : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → Y₀ ≤ nthLargestPrimeFactor n 1 →
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.exp (-(C₂ * Real.log (Real.log (n : ℝ)) /
          Real.log (Real.log (Real.log (n : ℝ))))) ≤ (nthLargestPrimeFactor n 1 : ℝ)) ∧
      (∀ T₀ : ℕ, 1 ≤ T₀ → ∀ {c : ℝ}, 0 < c → {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        (∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀) ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)}.Finite) ∧
      (∀ T₀ : ℕ, 1 ≤ T₀ → ∀ {η ε c : ℝ}, 0 < η → η < 1 / 2 → 0 < ε → ε < 1 → 0 < c →
        ∃ Y₀ : ℕ, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → Y₀ ≤ nthLargestPrimeFactor n 1 →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) →
          let Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
          let S_ext := n.primeFactors.filter (fun q : ℕ ↦
            Y ^ (1 - η) < (q : ℝ) ∧ Y ^ ((1 : ℝ) / 2 - η) < (n.factorization q : ℝ) ∧ T₀ < reducedTau (n.factorization q + 1))
          (1 - ε) * Real.log (n : ℝ) ≤ ∑ q ∈ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) ∧
          Y / Real.exp (C₂ * Real.log Y / Real.log (Real.log Y)) ≤ (S_ext.card : ℝ) ∧
          (∀ q ∈ S_ext, 2 ≤ omega (n.factorization q + 1))) ∧
      (∀ {β C₀ C₁ θ : ℝ}, 0 ≤ β → β < 1 → 0 < C₀ → 0 < C₁ → 0 < θ → θ < 1 → θ < 1 / ((1 : ℝ) / 2 + β) →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ (∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧
          ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) ≤
            C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β) ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite) ∧
      (∀ {β C₀ C₁ θ : ℝ}, 0 ≤ β → β < 1 / 2 → 0 < C₀ → 0 < C₁ → 0 < θ → θ < 1 / (1 + β) →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ (∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ¬ (ℓ ∣ n) ∧
          ((n.primeFactors.filter (fun q ↦ ¬ (ℓ ∣ n.factorization q + 1))).card : ℝ) ≤
            C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β) ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite)) := by
  have hABC_std : ABCConjectureStmt := fun ε hε ↦ ⟨K ε, hABC ε hε⟩
  have hJ2 : JointRadicalBoundAt 2 := jointRadicalBoundAt_of_stmt hJ 2
  have hJ3 : JointRadicalBoundAt 3 := jointRadicalBoundAt_of_stmt hJ 3
  refine ⟨⟨fun E_A hEne hE a b ha hb hba ↦ ?_,
    opn_subscale_kcolor_and_tripartite_6_10_12_rigidity_of_abc hABC_std,
    fun E hE {_η _ε₀} hη hε₀ ↦ opn_monochromatic_upper_half_abundancy_vanish_and_finite_of_abc hABC E hE hη hε₀⟩,
   ⟨lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta K hABC hTV,
    lock_c_omega_four_all_g_nuclear_master_zero_poly K hABC hTV,
    lock_c_omega_four_pocket1_q4_e4_one_two_hit_of_four_term_abc K K4 hABC h4ABC,
    @mvPolynomial_fink_card_four_elim_of_four_term_abc K4 h4ABC,
    @mvPolynomial_fink_card_four_codim2_dichotomy_of_minimal_four_term hM4⟩,
   ⟨fun {_ε} hε ↦ ?_,
    fun {_ε} hε ↦ lockB_good_twocycles_zero_poly_annihilation_k2 K hABC hJ2 hε,
    (lockB_fixed_k3_high_indeg_annih_and_kill_zero_poly K hABC hJ3).2.2,
    fun P hα5 ↦ by
      obtain ⟨sA, sB, x, y, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := opn_alpha_ge_five_sB_effective_abc_bound K hABC P hα5
      exact ⟨sA, sB, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    (opn_euler_composite_k_and_lockB_smooth_s_finiteness_of_uniform_mordell hUM).2,
    opn_grh_littlewood_uniform_mordell_coupled_finiteness hGL hUM⟩,
   ⟨(slice_ii_not3_total_finite_of_effective_abc_all_ge_five K hABC).2 hOR,
    (slice_iii_case1b_not_three_dvd_total_finite_zero_poly K hABC).2,
    slice_iii_case1b_bounded_e3_zero_poly_finite K hABC,
    alpha_one_q0_mod3_eq2_two_sevenths_four_sevenths_of_abc K hABC,
    alpha_one_e1_all_top_prime_two_sevenths_of_effective_abc K hABC,
    alpha_one_e1_rad_two_thirds_plus_delta_of_minimal_four_term hM4⟩,
   ⟨fun PS hPS {_D _C _C₁} hD2 hD4 hC hC₁ ↦
      ⟨fun {_α} hα ↦ ((opn_model_m1_beyond_D2_dual_forcing_and_finite_of_abc hABC PS hPS hD2 hD4 hC hC₁).1 hα).2,
       fun hD83 {_γ} hγ ↦ ((opn_model_m1_beyond_D2_dual_forcing_and_finite_of_abc hABC PS hPS hD2 hD4 hC hC₁).2 hD83 hγ).2⟩,
    by obtain ⟨Y₀, C₁, C₂, hC₁, hC₂, hbd⟩ := opn_subpoly_three_halves_all_exp_of_baker_abc hBaker
       exact ⟨Y₀, C₁, C₂, hC₁, hC₂, fun n hodd hperf hY ↦ (hbd n hodd hperf hY).2.2⟩,
    fun T₀ hT₀ {_c} hc ↦ finite_reduced_tau_critical_two_thirds_opn_of_jointRadical hJ T₀ hT₀ hc,
    fun T₀ hT₀ {_η _ε _c} hη0 hη hε0 hε1 hc ↦
      opn_critical_two_thirds_triple_extremal_concentration_of_jointRadical hJ T₀ hT₀ hη0 hη hε0 hε1 hc,
    @finite_unbounded_ell_power_gt_two_thirds_uniform_of_abc K hABC,
    @finite_not_dvd_ell_unbounded_divisible_gt_two_thirds_of_abc K hABC⟩⟩
  · obtain ⟨D₀, M, hM, h⟩ := opn_multicolor_leaking_cascade_kill_and_abundancy_zero_poly hABC_std hJ E_A hEne hE a b ha hb hba
    exact ⟨D₀, M, hM, fun V_B hV ↦ (h V_B hV).1⟩
  · obtain ⟨D₂, P₂, α₀, B, hα₀, h⟩ := lockB_good_edge_val_collapse_zero_poly_k2 K hABC hJ2 hε
    refine ⟨D₂, P₂, α₀, B, hα₀, fun n hodd P hm hα hB hp ↦ ?_⟩
    obtain ⟨E_bad, h1, h2, h3, h4, _⟩ := h n hodd P hm hα hB hp; exact ⟨E_bad, h1, h2, h3, h4⟩

/-! ### 5. Part CC — Unified Anti-Spoof & Concrete-Witness Certification Across All 5 Targets A–E -/

/-- **Part CC — Unified Pure-`ℕ`/`ℤ` Anti-Spoof & Concrete-Witness Master Certification**
bundling the anti-spoof filters across all 5 Targets A–E together with the strict record
improvement `(3 : ℚ) / 10 < 4 / 13`. -/
theorem overnight_walls_breakthrough_antispoof_master :
    -- Target A
    (((IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ (22021 : ℕ) = 19 ^ 2 * 61 ∧ ¬ Nat.Perfect 198585576189) ∧
      ((-127 : ℤ) < 0 ∧ (13167 : ℕ) = 3 ^ 2 * 7 * 11 * 19) ∧ (7 ^ 7 < 2 ^ 20 ∧ 3 ^ 3 < 2 ^ 5 ∧ 4 ^ 13 < 2 ^ 30)) ∧
      ((descartesSpoofNat = 198585576189 ∧ nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
        Nat.Prime 127 ∧ 127 ∣ σ 1 (19 ^ 2) ∧ 61 < 127 ∧ ¬ Nat.Perfect 198585576189) ∧
       (Nat.Prime 313 ∧ Nat.Prime 181 ∧ 181 < 313 ∧ σ 1 (313 ^ 2) = 3 * 181 ^ 2 ∧ 181 ^ 2 ∣ σ 1 (313 ^ 2)) ∧
       (Nat.Prime 3 ∧ Nat.Prime 11 ∧ 3 < 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 ^ 2 ∣ σ 1 (3 ^ 4)))) ∧
    -- Target B
    ((IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
        (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
        (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
        819 = 3 ^ 2 * 7 * 13 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧
        hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
        hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12) ∧
      (let N := (spoofValue descartesSpoof).natAbs;
        IsSpoofPerfect descartesSpoof ∧ N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
        omega 819 = 3 ∧ IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
        (∀ q : ℕ, 1 ≤ q → ¬ IsSquare (q ^ 2 + q + 1)))) ∧
    -- Target C
    ((IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧
        (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
        Nat.Prime 1801 ∧ 1801 % 12 = 1 ∧ 73 ^ 2 + 73 + 1 = 3 * 1801 ∧ Nat.Prime 13 ∧ 13 % 12 = 1 ∧
        Nat.Prime 1069 ∧ Nat.Prime 3 ∧ Nat.Prime 139 ∧ 1069 ^ 2 + 1069 + 1 = 13 * 3 * 139 * 211 ∧
        3 ^ 2 + 3 + 1 = 13 ∧ 139 ^ 2 + 139 + 1 = 13 * 3 * 499 ∧
        4 * radical (((1069 - 1) * (1069 ^ 2 + 1069 + 1) * 1069 ^ 3) * ((3 - 1) * (3 ^ 2 + 3 + 1) * 3 ^ 3) *
          ((139 - 1) * (139 ^ 2 + 139 + 1) * 139 ^ 3)) * 13 ^ 2 < 1069 ^ 4 * 3 ^ 3 * 139 ^ 3) ∧
      (let N : ℕ := 198585576189;
        IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
        22021 % 16 = 5 ∧ IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
        (41 ^ 3 + 1 = 2 * 3829 * 3 ^ 2 ∧ 3829 % 8 = 5 ∧ 17 ^ 3 + 1 = 2 * 273 * 3 ^ 2 ∧ 273 % 8 = 1 ∧
         7650 = 2 * 3 ^ 2 * 5 ^ 2 * 17 ∧ Nat.Prime 7649 ∧ 89298 = 2 * 3 ^ 2 * 11 ^ 2 * 41 ∧
         30225650 = 2 * 5 ^ 2 * 7 ^ 2 * 13 ^ 2 * 73 ∧ 51 = 3 * 17 ∧ 85 = 5 * 17 ∧
         Nat.Prime 137 ∧ 137 % 34 = 1 ∧ 137 % 8 = 1))) ∧
    -- Target D
    (let N : ℕ := 198585576189;
      (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Perfect N ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
        radical N = 3480477 ∧ 66129063 = 3 * 7 * 11 * 13 * 22021 ∧
        2 ^ 62 * N ^ 39 < 66129063 ^ 62 ∧ ¬ (66129063 ^ 62 < 2 ^ 62 * N ^ 39)) ∧
      (IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
        (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2) ∧
      ((1 : ℚ) / 2 < 15 / 26 ∧ (15 : ℚ) / 26 < 7 / 12 ∧ (7 : ℚ) / 12 < 3 / 5 ∧ (3 : ℚ) / 5 < 17 / 28 ∧
        (17 : ℚ) / 28 < 21 / 34 ∧ (21 : ℚ) / 34 < 5 / 8 ∧ (5 : ℚ) / 8 < 59 / 94 ∧ (59 : ℚ) / 94 < 39 / 62 ∧
        (39 : ℚ) / 62 < 17 / 26 ∧ (17 : ℚ) / 26 < 2 / 3) ∧
      ((1 : ℚ) / 5 < 4 / 17 ∧ (4 : ℚ) / 17 < 1 / 4 ∧ (1 : ℚ) / 4 < 12 / 47 ∧ (12 : ℚ) / 47 < 8 / 31 ∧
        (8 : ℚ) / 31 < 2 / 7 ∧ (2 : ℚ) / 7 < 4 / 13 ∧ (4 : ℚ) / 13 < 1 / 3)) ∧
    -- Target E + Global `3/10 < 4/13` Record Improvement
    ((descartesSpoofNat = 198585576189 ∧ descartesSpoofNat.minFac = 3 ∧ omega descartesSpoofNat = 6 ∧
        nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧ psUpTo 1 = {3} ∧
        (descartesSpoofNat.primeFactors.filter (fun q ↦ 3 ∣ descartesSpoofNat.factorization q + 1)).card = 5 ∧
        (descartesSpoofNat.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo 1, ¬ (r ∣ descartesSpoofNat.factorization q + 1))).card = 1 ∧
        19 ^ 2 * 61 = 22021 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect descartesSpoofNat) ∧
      (descartesSpoofNat = 198585576189 ∧ nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧ reducedTau 3 = 1 ∧
        Nat.Prime 127 ∧ 127 ∣ σ 1 (19 ^ 2) ∧ 61 < 127 ∧ ¬ Nat.Perfect 198585576189 ∧
        (descartesSpoofNat.primeFactors.filter (fun q ↦
          q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m)).card = 3 ∧
        descartesSpoofNat.factorization 3 = 2 ∧
        descartesSpoofNat.factorization 3 < (descartesSpoofNat.primeFactors.filter (fun q ↦
          q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m)).card) ∧
      ((3 : ℚ) / 10 < 4 / 13)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := descartes_and_voight_omega4_nuclear_closure_filter
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := descartes_and_voight_alpha_ge5_omega3_total_filter
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, _, c18⟩ :=
    descartes_and_p1801_interwall_synergy_filter
  exact ⟨⟨multicolor_omega_mertens_antispoof_filter, descartes_and_subscale_kcolor_m1_antispoof_filter⟩,
    ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩⟩,
    ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c18⟩,
      descartes_voight_alpha_mod16_filter⟩,
    descartes_and_voight_unconditional_radical_39_62_filter,
    ⟨descartesSpoof_two_zone_selberg_anti_spoof, descartes_and_model_m3_antispoof_filter, by norm_num⟩⟩

end Strategy.Proofs
