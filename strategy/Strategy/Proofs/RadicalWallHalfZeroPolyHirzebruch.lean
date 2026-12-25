module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.LockCEoTwoHirzebruchDeepCollapse
public import Strategy.Proofs.ResidualLocksTight
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.OneRestrainedKillAndOchemZelinsky
import Strategy.Proofs.RestrainedBigOmega
import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
import Strategy.Proofs.TierCFinalThreeSlicesDawn

/-!
# Zero-`Poly` Hirzebruch–Vojta Radical Wall `1/2`, `s_g`-Deduplication & Slice (ii)/(i)/(iii) Crushes

This module establishes the zero-`Poly` unbounded-`g` Hirzebruch–Vojta radical/top-prime atlas,
the `3 ∤ n` `s_g`-deduplication theorem, total Slice (ii) closures (`3 ∤ n` and `3 ∣ n`),
the unconditional Slice (i) `2 * rad(n)^2 < 27 * n` pinch, the zero-`Poly` Slice (iii) Case 1b
`1/2 + δ` bound, and the Descartes/Voight anti-spoof filter across 5 modular blocks:

1. **Block 1 (`hirzebruch_vojta_unbounded_g_v_pinch_and_H1_radical_atlas_zero_poly`)**:
   Under `TruncatedVojtaSigmaSurfaceStmt` alone, global unbounded-`g` zero-`Poly` `v`-pinch,
   `H1` radical exponent `2e / (4e - 1) + δ` (`4/7 + δ` at `e = 2`, `6/11 + δ` at `e = 3`),
   `q₀ ∣ P.p + 1` radical exponent `(4e - 3) / (8e - 7) + δ` (`5/9 + δ` at `e = 2`), and
   `¬ (q₀ ∣ P.p + 1)` Euler prime exponent `e / (4e - 1) + δ`.
2. **Block 2 (`not_three_dvd_s_coprime_decomp`)**:
   100% unconditional pure-`ℕ` `s_g`-deduplication for `¬ (3 ∣ n)`, `q₀ % 3 = 1`:
   `2 ≤ e₀` and `s₀ = s_g * s_rem` with `s_g.primeFactors ⊆ g.primeFactors` and `s_rem < 2 * K'^5`.
3. **Block 3 (`3 ∤ n` Slice (ii) Total `e₀ ≥ 5` Closure)**:
   Zero `s`-bound, zero `g`-bound, zero `Poly` finiteness under `TruncatedVojtaSigmaSurfaceStmt`
   (`e₀ ≥ 5`, both `a = 0, 1`), under `EffectiveABC` alone (`e₀ ≥ 5` for `a = 1`, `e₀ ≥ 6` for
   `a = 0`), and direct `→ False` under `OchemRaoUpdatedLowerBoundStmt` + `EffectiveABC` with
   `K (1/24) ≤ 10 ^ 10` for ALL unbounded `e₀ ≥ 5` (`a = 1`) / `e₀ ≥ 6` (`a = 0`).
4. **Block 4 (`3 ∣ n` Slice (ii) `+4` Jump, Unconditional Slice (i) `2 rad² < 27 n`, & Slice (iii) Case 1b `1/2 + δ`)**:
   First `e₀ = 3` unbounded-`μ`/`g` closure (`θ < 2e₀ - 5` / `2e₀ - 4`), `e₀ = 2` powerful-`g`
   closure, unconditional `2 * (radical n)^2 < 27 * n` on Slice (i), and zero-`Poly`
   `rad(n) ≤ C * n^(1/2 + δ)` on Slice (iii) Case 1b under `EffectiveABC` alone.
5. **Block 5 (`descartes_and_voight_radical_wall_half_filter`)**:
   Pure-`ℕ`/`ℤ` anti-spoof certificate on `descartesSpoof` (`27 * N < 2 * rad^2`, `3 ∣ N`) and
   Voight's negative spoof.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Shared Pure-`ℕ` & Real-Power Helpers -/

private theorem m_pos_rwh {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_rwh {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq; rwa [hα, pow_one] at h

private theorem p_add_one_eq_rwh {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h1 := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1

private theorem radical_pos_rwh (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_rwh {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hrad_dvd : radical M ∣ M := (radical_dvd_self hM.ne').1
  exact Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩) hrad_dvd)

private theorem sigma_one_prime_pow_rwh {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private theorem sigma_prime_pow_pos_rwh {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) :=
  sigma_one_prime_pow_rwh hq a ▸
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_prime_pow_ge_pow_rwh {q : ℕ} (hq : q.Prime) (a : ℕ) : q ^ a ≤ σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow_rwh hq, Finset.sum_range_succ]; exact Nat.le_add_left _ _

private theorem sigma_prime_pow_lt_two_mul_rwh {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq a; have hq2 := hq.two_le
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (
    calc (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ a) := by ring)

private theorem le_of_sq_le_sq_real_rwh {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private theorem rpow_le_from_nat_pow_rwh {x y A : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 < y)
    (hA : 0 < A) (hk : 0 < k) {α : ℝ} (hpow : x ^ k ≤ A * y ^ α) :
    x ≤ A ^ ((1 : ℝ) / (k : ℝ)) * y ^ (α / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hroot := Real.rpow_le_rpow (pow_nonneg hx k) hpow (div_nonneg zero_le_one hk_pos.le)
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    Real.mul_rpow hA.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
    mul_one_div] at hroot
  exact hroot

/-! ### Block 1 — Global Unbounded-`g` Zero-`Poly` `H1` Radical/Top-Prime Atlas -/

private theorem block1_shared_nat_bounds {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1)
    {q₀ : ℕ} (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
    1 ≤ e₀ ∧ 0 < g ∧ g * P.p = σ 1 (q₀ ^ (2 * e₀)) ∧
    q₀ ^ (2 * e₀) ≤ g * P.p ∧ g * P.p ≤ 2 * q₀ ^ (2 * e₀) ∧
    q₀ ^ (2 * e₀) ≤ n ∧
    (radical n) ^ 2 * g ≤ 2 * q₀ ^ 2 * n ∧
    q₀ ^ (e₀ - 1) * radical (P.p + 1) ≤ 2 * P.m ∧
    (¬ (q₀ ∣ P.p + 1) → q₀ ^ e₀ * radical (P.p + 1) ≤ 2 * P.m) ∧
    (q₀ ∣ P.p + 1 → q₀ ≤ 2 * g) := by
  intro e₀ g
  have hm_pos : 0 < P.m := m_pos_rwh P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hgp : g * P.p = σ 1 (q₀ ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul] at hgp; exact (sigma_prime_pow_pos_rwh hq₀_pr _).ne' hgp.symm
  have hq_le_gp : q₀ ^ (2 * e₀) ≤ g * P.p := hgp ▸ sigma_prime_pow_ge_pow_rwh hq₀_pr _
  have hgp_le : g * P.p ≤ 2 * q₀ ^ (2 * e₀) := hgp ▸ (sigma_prime_pow_lt_two_mul_rwh hq₀_pr _).le
  have hqe_dvd_m : q₀ ^ e₀ ∣ P.m := Nat.ordProj_dvd P.m q₀
  have hn_eq : n = P.p * P.m ^ 2 := n_eq_alpha_one_rwh P hα
  have hq2e_le_n : q₀ ^ (2 * e₀) ≤ n := by
    rw [hn_eq]
    calc q₀ ^ (2 * e₀) = (q₀ ^ e₀) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ P.m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hm_pos hqe_dvd_m) 2
      _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
  have hrad_m_mul : q₀ ^ (e₀ - 1) * radical P.m ≤ P.m := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀] at hfac
    have hrad_split : radical P.m = q₀ * ∏ r ∈ P.m.primeFactors.erase q₀, r := by
      unfold radical; rw [← Finset.mul_prod_erase P.m.primeFactors _ hq₀]
    rw [hrad_split, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he₀_pos]
    conv_rhs => rw [hfac]
    refine Nat.mul_le_mul_left _ (Finset.prod_le_prod fun r hr ↦ ?_)
    have hr_m := Finset.mem_of_mem_erase hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have he_r : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    exact Nat.le_self_pow (by omega) r
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hrad_n_sq_g : (radical n) ^ 2 * g ≤ 2 * q₀ ^ 2 * n := by
    refine Nat.le_of_mul_le_mul_left (?_ : q₀ ^ (2 * e₀ - 2) * ((radical n) ^ 2 * g) ≤
        q₀ ^ (2 * e₀ - 2) * (2 * q₀ ^ 2 * n)) (pow_pos hq₀_pr.pos _)
    have hsq : q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2 ≤ P.m ^ 2 := by
      calc q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2
            = (q₀ ^ (e₀ - 1) * radical P.m) ^ 2 := by
                rw [mul_pow, ← pow_mul, show (e₀ - 1) * 2 = 2 * e₀ - 2 by omega]
        _ ≤ P.m ^ 2 := Nat.pow_le_pow_left hrad_m_mul 2
    calc q₀ ^ (2 * e₀ - 2) * ((radical n) ^ 2 * g)
          = P.p ^ 2 * g * (q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2) := by rw [hrad_n]; ring
      _ ≤ P.p ^ 2 * g * P.m ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = (g * P.p) * (P.p * P.m ^ 2) := by ring
      _ ≤ (2 * q₀ ^ (2 * e₀)) * n := by rw [← hn_eq]; exact Nat.mul_le_mul_right n hgp_le
      _ = q₀ ^ (2 * e₀ - 2) * (2 * q₀ ^ 2 * n) := by
          have : q₀ ^ (2 * e₀) = q₀ ^ (2 * e₀ - 2) * q₀ ^ 2 := by
            rw [← pow_add, show 2 * e₀ - 2 + 2 = 2 * e₀ by omega]
          rw [this]; ring
  have hrad_p1_le : radical (P.p + 1) ≤ 2 * radical P.m :=
    radical_le_of_prime_dvd_rwh (Nat.mul_pos (by decide) (radical_pos_rwh P.m)) fun r hr hrdvd ↦ by
      rw [p_add_one_eq_rwh P hα] at hrdvd
      have hrm : r ∣ P.m → r ∣ 2 * radical P.m := fun hm ↦
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
          (Nat.mem_primeFactors.mpr ⟨hr, hm, hm_pos.ne'⟩)) 2
      rcases hr.dvd_mul.mp hrdvd with h2s | hv2
      · rcases hr.dvd_mul.mp h2s with hr2 | hrs
        · exact dvd_mul_of_dvd_left hr2 _
        · exact hrm (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v)
      · exact hrm (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (P.s * P.u))
  have hrad_p1_all : q₀ ^ (e₀ - 1) * radical (P.p + 1) ≤ 2 * P.m :=
    calc q₀ ^ (e₀ - 1) * radical (P.p + 1)
          ≤ q₀ ^ (e₀ - 1) * (2 * radical P.m) := Nat.mul_le_mul_left _ hrad_p1_le
      _ = 2 * (q₀ ^ (e₀ - 1) * radical P.m) := by ring
      _ ≤ 2 * P.m := Nat.mul_le_mul_left 2 hrad_m_mul
  have hrad_p1_ndvd : ¬ (q₀ ∣ P.p + 1) → q₀ ^ e₀ * radical (P.p + 1) ≤ 2 * P.m := fun hndvd ↦ by
    have hle : radical (P.p + 1) ≤ 2 * (P.m / q₀ ^ e₀) :=
      radical_le_of_prime_dvd_rwh (Nat.mul_pos (by decide)
        (Nat.div_pos (Nat.le_of_dvd hm_pos hqe_dvd_m) (pow_pos hq₀_pr.pos e₀))) fun r hr hrdvd ↦ by
        have hr_ne : r ≠ q₀ := fun h ↦ hndvd (h ▸ hrdvd)
        rw [p_add_one_eq_rwh P hα] at hrdvd
        have hrm : r ∣ P.m → r ∣ 2 * (P.m / q₀ ^ e₀) := fun hm ↦ by
          rw [← Nat.mul_div_cancel' hqe_dvd_m] at hm
          exact dvd_mul_of_dvd_right
            ((((Nat.coprime_primes hr hq₀_pr).mpr hr_ne).pow_right e₀).dvd_of_dvd_mul_left hm) 2
        rcases hr.dvd_mul.mp hrdvd with h2s | hv2
        · rcases hr.dvd_mul.mp h2s with hr2 | hrs
          · exact dvd_mul_of_dvd_left hr2 _
          · exact hrm (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v)
        · exact hrm (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (P.s * P.u))
    calc q₀ ^ e₀ * radical (P.p + 1) ≤ q₀ ^ e₀ * (2 * (P.m / q₀ ^ e₀)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (q₀ ^ e₀ * (P.m / q₀ ^ e₀)) := by ring
      _ = 2 * P.m := by rw [Nat.mul_div_cancel' hqe_dvd_m]
  have hq_le_2g : q₀ ∣ P.p + 1 → q₀ ≤ 2 * g := fun hq_p1 ↦ by
    have hM : σ 1 (q₀ ^ (2 * e₀)) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + 1 := by
      rw [sigma_one_prime_pow_rwh hq₀_pr (2 * e₀), Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    have hgp1 : g * (P.p + 1) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
      calc g * (P.p + 1) = g * P.p + g := by ring
        _ = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by rw [hgp, hM]; ring
    have hq_g1 : q₀ ∣ g + 1 :=
      (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp (hgp1 ▸ dvd_mul_of_dvd_right hq_p1 g)
    have hle : q₀ - 1 ≤ g := Nat.sub_le_iff_le_add.mpr (Nat.le_of_dvd (Nat.succ_pos g) hq_g1)
    have hq2 := hq₀_pr.two_le; omega
  exact ⟨he₀_pos, hg_pos, hgp, hq_le_gp, hgp_le, hq2e_le_n, hrad_n_sq_g, hrad_p1_all,
    hrad_p1_ndvd, hq_le_2g⟩

private theorem block1_unconditional_tail_bound {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1)
    {q₀ e : ℕ} (he : 2 ≤ e) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hlarge : 4 * e ≤ P.m.factorization q₀) {δ : ℝ} (hδ : 0 < δ) :
    (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) := by
  set e₀ := P.m.factorization q₀
  obtain ⟨he₀_pos, hg_pos, _, _, _, hq2e_le_n, hrad_sq_g, _, _, _⟩ :=
    block1_shared_nat_bounds P hα hq₀ hp_dvd
  have hn_pos_nat : 0 < n := by
    rw [n_eq_alpha_one_rwh P hα]; exact Nat.mul_pos P.hp_prime.pos (pow_pos (m_pos_rwh P) 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).pos
  have he₀_pos_r : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he₀_pos
  have hq2_le : (q₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / (e₀ : ℝ)) := by
    have h1 : ((q₀ : ℝ) ^ 2) ^ e₀ ≤ (n : ℝ) := by
      have hnat : (q₀ ^ 2) ^ e₀ ≤ n := by rwa [← pow_mul]
      exact_mod_cast hnat
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg hq_pos.le 2) e₀) h1
      (div_nonneg zero_le_one he₀_pos_r.le)
    rwa [← Real.rpow_natCast ((q₀ : ℝ) ^ 2) e₀, ← Real.rpow_mul (pow_nonneg hq_pos.le 2),
      mul_one_div_cancel he₀_pos_r.ne', Real.rpow_one] at h2
  have hrad_sq : (radical n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (e₀ : ℝ)))) ^ 2 := by
    have hnat_sq : (radical n) ^ 2 ≤ 2 * q₀ ^ 2 * n :=
      le_trans (Nat.le_mul_of_pos_right _ hg_pos) hrad_sq_g
    have hcast : (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast hnat_sq
    calc (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := hcast
      _ ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / (e₀ : ℝ)) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2_le (by norm_num : (0 : ℝ) ≤ 2)) hn_pos.le
          have hpos_r : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / (e₀ : ℝ)) * (n : ℝ) := by positivity
          linarith
      _ = (2 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (e₀ : ℝ)))) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
            show ((1 : ℝ) / 2 + 1 / (2 * (e₀ : ℝ))) * (2 : ℕ) = (1 : ℝ) / (e₀ : ℝ) + 1 by
              push_cast; field_simp; ring,
            Real.rpow_add hn_pos, Real.rpow_one]
          norm_num; ring
  have hstep1 : (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (2 * (e₀ : ℝ))) :=
    le_of_sq_le_sq_real_rwh (by positivity) hrad_sq
  have hexp : (1 : ℝ) / 2 + 1 / (2 * (e₀ : ℝ)) ≤ 2 * (e : ℝ) / (4 * (e : ℝ) - 1) + δ := by
    have he_r : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    have he₀_ge : 4 * (e : ℝ) - 1 ≤ (e₀ : ℝ) := by
      have : 4 * (e : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast hlarge
      linarith
    have h4e1 : (0 : ℝ) < 4 * (e : ℝ) - 1 := by linarith
    have hfrac : 1 / (2 * (e₀ : ℝ)) ≤ 1 / (2 * (4 * (e : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hid : (1 : ℝ) / 2 + 1 / (2 * (4 * (e : ℝ) - 1)) = 2 * (e : ℝ) / (4 * (e : ℝ) - 1) := by
      field_simp; ring
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp)
    (by norm_num))

private theorem block1_fixed_e_step_rpow {C ε q₀ g m n : ℝ} {e₀ a : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hq₀ : 0 < q₀) (hg : 0 < g) (hn : 0 < n) (he₀ : 2 ≤ e₀)
    (ha : a ≤ 1)
    (hq2e_le_n : q₀ ^ (2 * e₀) ≤ n) (hq2e_le_gp : q₀ ^ (2 * e₀) ≤ g * (n / m ^ 2))
    (hm_pos : 0 < m)
    (hstep : q₀ ^ ((3 * e₀ - 1 - a : ℕ) : ℝ) * q₀ ^ (-ε) ≤ 2 * C * g * m) :
    q₀ ^ (8 * e₀ - 2 - 2 * a) ≤ (4 * C ^ 2) * g ^ 3 * n ^ (1 + ε / (e₀ : ℝ)) := by
  have he₀_pos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast (by omega : 0 < e₀)
  have hsq : q₀ ^ ((6 * e₀ - 2 - 2 * a : ℕ) : ℝ) * q₀ ^ (-(2 * ε)) ≤ 4 * C ^ 2 * g ^ 2 * m ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep 2
    rw [mul_pow, ← Real.rpow_natCast (q₀ ^ _) 2, ← Real.rpow_natCast (q₀ ^ (-ε)) 2,
      ← Real.rpow_mul hq₀.le, ← Real.rpow_mul hq₀.le] at h1
    have hL1 : ((3 * e₀ - 1 - a : ℕ) : ℝ) * (2 : ℕ) = ((6 * e₀ - 2 - 2 * a : ℕ) : ℝ) := by
      have : (3 * e₀ - 1 - a) * 2 = 6 * e₀ - 2 - 2 * a := by omega
      exact_mod_cast this
    rw [hL1, show (-ε) * (2 : ℕ) = -(2 * ε) by push_cast; ring] at h1
    exact h1.trans (by ring_nf; exact le_rfl)
  have hmul : q₀ ^ (8 * e₀ - 2 - 2 * a) * q₀ ^ (-(2 * ε)) ≤ 4 * C ^ 2 * g ^ 3 * n := by
    have hgp_m2 : q₀ ^ (2 * e₀) * m ^ 2 ≤ g * n := by
      have h := mul_le_mul_of_nonneg_right hq2e_le_gp (pow_nonneg hm_pos.le 2)
      rwa [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hm_pos.ne')] at h
    have hcomb := mul_le_mul hsq hq2e_le_gp (pow_nonneg hq₀.le _) (by positivity)
    have hLHS : q₀ ^ ((6 * e₀ - 2 - 2 * a : ℕ) : ℝ) * q₀ ^ (-(2 * ε)) * q₀ ^ (2 * e₀) =
        q₀ ^ (8 * e₀ - 2 - 2 * a) * q₀ ^ (-(2 * ε)) := by
      rw [Real.rpow_natCast, mul_right_comm, ← pow_add,
        show (6 * e₀ - 2 - 2 * a) + 2 * e₀ = 8 * e₀ - 2 - 2 * a by omega]
    have hRHS : 4 * C ^ 2 * g ^ 2 * m ^ 2 * (g * (n / m ^ 2)) = 4 * C ^ 2 * g ^ 3 * n := by
      field_simp [hm_pos.ne']
    rwa [hLHS, hRHS] at hcomb
  have hq2ε : q₀ ^ (2 * ε) ≤ n ^ (ε / (e₀ : ℝ)) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hq₀.le _) hq2e_le_n (div_nonneg hε.le he₀_pos.le)
    rw [← Real.rpow_natCast q₀ (2 * e₀), ← Real.rpow_mul hq₀.le] at h1
    rwa [show ((2 * e₀ : ℕ) : ℝ) * (ε / (e₀ : ℝ)) = 2 * ε by
      push_cast; field_simp [he₀_pos.ne']] at h1
  calc q₀ ^ (8 * e₀ - 2 - 2 * a)
        = (q₀ ^ (8 * e₀ - 2 - 2 * a) * q₀ ^ (-(2 * ε))) * q₀ ^ (2 * ε) := by
            rw [mul_assoc, ← Real.rpow_add hq₀, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ (4 * C ^ 2 * g ^ 3 * n) * n ^ (ε / (e₀ : ℝ)) :=
        mul_le_mul hmul hq2ε (Real.rpow_nonneg hq₀.le _) (by positivity)
    _ = 4 * C ^ 2 * g ^ 3 * n ^ (1 + ε / (e₀ : ℝ)) := by
        rw [Real.rpow_add hn, Real.rpow_one]; ring

private theorem block1_fixed_e_all_four (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e₀ : ℕ) (he₀ : 2 ≤ e₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
        let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
        ((P.v : ℝ) * ((g : ℝ) / (radical g : ℝ)) ≤ A * (q₀ : ℝ) ^ (1 + δ)) ∧
        (q₀ ∣ P.p + 1 →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ ((4 * (e₀ : ℝ) - 3) / (8 * (e₀ : ℝ) - 7) + δ)) ∧
        (¬ (q₀ ∣ P.p + 1) →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + δ)) ∧
        (¬ (q₀ ∣ P.p + 1) →
          (P.p : ℝ) ≤ A * (n : ℝ) ^ ((e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + δ)) := by
  have he₀_r : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀
  have hε1_pos : 0 < (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ :=
    mul_pos (mul_pos (by linarith) (by linarith)) hδ
  have hε2_pos : 0 < (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ :=
    mul_pos (mul_pos (by linarith) (by linarith)) hδ
  have hε3_pos : 0 < (4 * (e₀ : ℝ) - 1) * δ := mul_pos (by linarith) hδ
  obtain ⟨C0, hC0, hM0⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hδ
  obtain ⟨C1, hC1, hM1⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hε1_pos
  obtain ⟨C2, hC2, hM2⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hε2_pos
  obtain ⟨C3, hC3, hM3⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ he₀ hε3_pos
  set A0 : ℝ := 4 * C0
  set A1 : ℝ := (2 ^ (16 * e₀ - 15) * C1 ^ 2) ^ ((1 : ℝ) / ((16 * e₀ - 14 : ℕ) : ℝ))
  set A2 : ℝ := (2 ^ (4 * e₀ + 1) * C2 ^ 2) ^ ((1 : ℝ) / ((8 * e₀ - 2 : ℕ) : ℝ))
  set A3 : ℝ := (2 ^ (4 * e₀ - 1) * (4 * C3 ^ 2) ^ e₀) ^ ((1 : ℝ) / ((4 * e₀ - 1 : ℕ) : ℝ))
  set A : ℝ := max (max A0 A1) (max A2 A3)
  have hA0_pos : 0 < A0 := by positivity
  have hA1_pos : 0 < A1 := Real.rpow_pos_of_pos (by positivity) _
  have hA2_pos : 0 < A2 := Real.rpow_pos_of_pos (by positivity) _
  have hA3_pos : 0 < A3 := Real.rpow_pos_of_pos (by positivity) _
  have hA_pos : 0 < A := lt_of_lt_of_le hA0_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨A, hA_pos, fun n P q₀ hα hq₀_m he_eq hp_dvd ↦ ?_⟩
  intro g
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := he_eq ▸ hp_dvd
  have hsh := block1_shared_nat_bounds P hα hq₀_m hp_dvd'
  rw [he_eq] at hsh
  obtain ⟨_, hg_pos_nat, hgp_nat, hq_le_gp_nat, hgp_le_nat, hq2e_le_n_nat,
    hrad_sq_g_nat, hrad_p1_all_nat, hrad_p1_ndvd_nat, hq_le_2g_nat⟩ := hsh
  have hm_pos_nat : 0 < P.m := m_pos_rwh P
  have hn_eq_nat : n = P.p * P.m ^ 2 := n_eq_alpha_one_rwh P hα
  have hn_pos_nat : 0 < n := by rw [hn_eq_nat]; exact Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos_nat 2)
  have hq_pr := Nat.prime_of_mem_primeFactors hq₀_m
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos_nat
  have hradg_pos : (0 : ℝ) < (radical g : ℝ) := by exact_mod_cast radical_pos_rwh g
  have hradg_le_g : (radical g : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hg_pos_nat (radical_dvd_self hg_pos_nat.ne').1
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast hm_pos_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hp_eq_div : (P.p : ℝ) = (n : ℝ) / (P.m : ℝ) ^ 2 := by
    have hc : (n : ℝ) = (P.p : ℝ) * (P.m : ℝ) ^ 2 := by exact_mod_cast hn_eq_nat
    rw [hc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hm_pos.ne')]
  have hq2e_le_gp_div : (q₀ : ℝ) ^ (2 * e₀) ≤ (g : ℝ) * ((n : ℝ) / (P.m : ℝ) ^ 2) := by
    rw [← hp_eq_div]; exact_mod_cast hq_le_gp_nat
  have hq2e_le_n : (q₀ : ℝ) ^ (2 * e₀) ≤ (n : ℝ) := by exact_mod_cast hq2e_le_n_nat
  -- Helper: from `hTV` at any `(C, ε)` and `q₀^(e₀ - a) * rad(p+1) ≤ 2 * m`, derive `q₀^(3e₀-1-a) * q₀^(-ε) ≤ 2 C g m`.
  have hmk_step : ∀ (C ε : ℝ) (a : ℕ), 0 < C → a ≤ 1 →
      (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤ C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) →
      q₀ ^ (e₀ - a) * radical (P.p + 1) ≤ 2 * P.m →
      (q₀ : ℝ) ^ ((3 * e₀ - 1 - a : ℕ) : ℝ) * (q₀ : ℝ) ^ (-ε) ≤ 2 * C * (g : ℝ) * (P.m : ℝ) := by
    intro C ε a hC ha htv hrad_bd
    have hmul_r : (q₀ : ℝ) ^ (e₀ - a) * (radical (P.p + 1) : ℝ) ≤ 2 * (P.m : ℝ) := by
      exact_mod_cast hrad_bd
    have hL : (q₀ : ℝ) ^ ((3 * e₀ - 1 - a : ℕ) : ℝ) * (q₀ : ℝ) ^ (-ε) =
        (q₀ : ℝ) ^ (e₀ - a) * (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) (e₀ - a), ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 1
      have h1 : ((3 * e₀ - 1 - a : ℕ) : ℝ) = (e₀ - a : ℕ) + (2 * e₀ : ℝ) - 1 := by
        have hnat : (3 * e₀ - 1 - a) + 1 = (e₀ - a) + 2 * e₀ := by omega
        have hc : ((3 * e₀ - 1 - a + 1 : ℕ) : ℝ) = ((e₀ - a + 2 * e₀ : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hc; linarith
      linarith
    rw [hL]
    calc (q₀ : ℝ) ^ (e₀ - a) * (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε)
          ≤ (q₀ : ℝ) ^ (e₀ - a) * (C * (radical g : ℝ) * (radical (P.p + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left htv (by positivity)
      _ ≤ (q₀ : ℝ) ^ (e₀ - a) * (C * (g : ℝ) * (radical (P.p + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hradg_le_g hC.le) (Nat.cast_nonneg _)) (by positivity)
      _ = C * (g : ℝ) * ((q₀ : ℝ) ^ (e₀ - a) * (radical (P.p + 1) : ℝ)) := by ring
      _ ≤ C * (g : ℝ) * (2 * (P.m : ℝ)) := mul_le_mul_of_nonneg_left hmul_r (by positivity)
      _ = 2 * C * (g : ℝ) * (P.m : ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `v * (g / rad g) ≤ A * q₀^(1 + δ)`
    have htv0 := (hM0 n P q₀ hα hq₀_m he_eq hp_dvd).1
    have hrad_p1_sv : radical (P.p + 1) ≤ 2 * P.s * P.v :=
      radical_le_of_prime_dvd_rwh (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
        fun r hr hrdvd ↦ by
          rw [p_add_one_eq_rwh P hα] at hrdvd
          rcases hr.dvd_mul.mp hrdvd with h2s | hv2
          · exact dvd_mul_of_dvd_left h2s P.v
          · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (2 * P.s)
    have hgsv2_nat : g * (P.s * P.v ^ 2) ≤ 2 * q₀ ^ (2 * e₀) := by
      have hp1 : 2 * (P.s * P.v ^ 2) ≤ 2 * P.p := by
        rw [← mul_assoc, ← p_add_one_eq_rwh P hα]
        have := P.hp_prime.two_le; omega
      have hsv2 : P.s * P.v ^ 2 ≤ P.p := by omega
      exact (Nat.mul_le_mul_left g hsv2).trans hgp_le_nat
    have hmul : (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - δ) * ((P.v : ℝ) * (g : ℝ)) ≤
        (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - δ) * (A0 * (q₀ : ℝ) ^ (1 + δ) * (radical g : ℝ)) := by
      have hq_exp : (q₀ : ℝ) ^ (1 + δ) * (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - δ) = (q₀ : ℝ) ^ (2 * e₀) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀)]
        congr 1; push_cast; ring
      calc (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - δ) * ((P.v : ℝ) * (g : ℝ))
            ≤ (C0 * (radical g : ℝ) * (radical (P.p + 1) : ℝ)) * ((P.v : ℝ) * (g : ℝ)) :=
              mul_le_mul_of_nonneg_right htv0 (by positivity)
        _ ≤ (C0 * (radical g : ℝ) * (2 * (P.s : ℝ) * (P.v : ℝ))) * ((P.v : ℝ) * (g : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by exact_mod_cast hrad_p1_sv) (by positivity)) (by positivity)
        _ = 2 * C0 * (radical g : ℝ) * ((g : ℝ) * ((P.s : ℝ) * (P.v : ℝ) ^ 2)) := by ring
        _ ≤ 2 * C0 * (radical g : ℝ) * (2 * (q₀ : ℝ) ^ (2 * e₀)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hgsv2_nat) (by positivity)
        _ = (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - δ) * (A0 * (q₀ : ℝ) ^ (1 + δ) * (radical g : ℝ)) := by
              dsimp only [A0]; rw [← hq_exp]; ring
    have hv_le : (P.v : ℝ) * ((g : ℝ) / (radical g : ℝ)) ≤ A0 * (q₀ : ℝ) ^ (1 + δ) := by
      rw [← mul_div_assoc, div_le_iff₀ hradg_pos]
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hq_pos _)
    exact hv_le.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left A0 A1) (le_max_left _ _)) (by positivity))
  · -- Part 3: `q₀ ∣ P.p + 1 → rad(n) ≤ A * n ^ ((4e₀ - 3)/(8e₀ - 7) + δ)`
    intro hq_p1
    have hstep1 := hmk_step C1 _ 1 hC1 le_rfl (hM1 n P q₀ hα hq₀_m he_eq hp_dvd).1 hrad_p1_all_nat
    have hq8 := block1_fixed_e_step_rpow hC1 hε1_pos hq_pos hg_pos hn_pos he₀ le_rfl
      hq2e_le_n hq2e_le_gp_div hm_pos hstep1
    have hrad_g_r : (radical n : ℝ) ^ 2 * (g : ℝ) ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
      exact_mod_cast hrad_sq_g_nat
    have hq_2g_r : (q₀ : ℝ) ≤ 2 * (g : ℝ) := by exact_mod_cast hq_le_2g_nat hq_p1
    have hpow_rad : (radical n : ℝ) ^ (16 * e₀ - 14) ≤
        (2 ^ (16 * e₀ - 15) * C1 ^ 2) *
          (n : ℝ) ^ ((8 * (e₀ : ℝ) - 6) + ((e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ) / (e₀ : ℝ)) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hg_pos (8 * e₀ - 7))
      have h1 := pow_le_pow_left₀ (by positivity) hrad_g_r (8 * e₀ - 7)
      have hL : ((radical n : ℝ) ^ 2 * (g : ℝ)) ^ (8 * e₀ - 7) =
          (radical n : ℝ) ^ (16 * e₀ - 14) * (g : ℝ) ^ (8 * e₀ - 7) := by
        rw [mul_pow, ← pow_mul, show 2 * (8 * e₀ - 7) = 16 * e₀ - 14 by omega]
      have hq_split : (q₀ : ℝ) ^ (16 * e₀ - 14) = (q₀ : ℝ) ^ (8 * e₀ - 4) * (q₀ : ℝ) ^ (8 * e₀ - 10) := by
        rw [← pow_add, show (8 * e₀ - 4) + (8 * e₀ - 10) = 16 * e₀ - 14 by omega]
      have hq_tail : (q₀ : ℝ) ^ (8 * e₀ - 10) ≤ 2 ^ (8 * e₀ - 10) * (g : ℝ) ^ (8 * e₀ - 10) := by
        simpa only [mul_pow] using pow_le_pow_left₀ hq_pos.le hq_2g_r (8 * e₀ - 10)
      have hq8' : (q₀ : ℝ) ^ (8 * e₀ - 4) ≤ 4 * C1 ^ 2 * (g : ℝ) ^ 3 *
          (n : ℝ) ^ (1 + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) := by
        simpa only [show 8 * e₀ - 2 - 2 * 1 = 8 * e₀ - 4 by omega] using hq8
      have hR1 : (2 * (q₀ : ℝ) ^ 2 * (n : ℝ)) ^ (8 * e₀ - 7) =
          2 ^ (8 * e₀ - 7) * (q₀ : ℝ) ^ (16 * e₀ - 14) * (n : ℝ) ^ (8 * e₀ - 7) := by
        rw [mul_pow, mul_pow, ← pow_mul, show 2 * (8 * e₀ - 7) = 16 * e₀ - 14 by omega]
      calc (radical n : ℝ) ^ (16 * e₀ - 14) * (g : ℝ) ^ (8 * e₀ - 7)
            = ((radical n : ℝ) ^ 2 * (g : ℝ)) ^ (8 * e₀ - 7) := hL.symm
        _ ≤ 2 ^ (8 * e₀ - 7) * ((q₀ : ℝ) ^ (8 * e₀ - 4) * (q₀ : ℝ) ^ (8 * e₀ - 10)) *
              (n : ℝ) ^ (8 * e₀ - 7) := by rw [← hq_split, ← hR1]; exact h1
        _ ≤ 2 ^ (8 * e₀ - 7) * ((4 * C1 ^ 2 * (g : ℝ) ^ 3 *
              (n : ℝ) ^ (1 + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ))) *
              (2 ^ (8 * e₀ - 10) * (g : ℝ) ^ (8 * e₀ - 10))) * (n : ℝ) ^ (8 * e₀ - 7) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul hq8' hq_tail (by positivity) (by positivity)) (by positivity)) (by positivity)
        _ = (2 ^ (16 * e₀ - 15) * C1 ^ 2) *
              (n : ℝ) ^ ((8 * (e₀ : ℝ) - 6) + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) *
              (g : ℝ) ^ (8 * e₀ - 7) := by
            have hg_pow : (g : ℝ) ^ 3 * (g : ℝ) ^ (8 * e₀ - 10) = (g : ℝ) ^ (8 * e₀ - 7) := by
              rw [← pow_add, show 3 + (8 * e₀ - 10) = 8 * e₀ - 7 by omega]
            have h2_pow : (2 : ℝ) ^ (8 * e₀ - 7) * 4 * (2 : ℝ) ^ (8 * e₀ - 10) =
                (2 : ℝ) ^ (16 * e₀ - 15) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add,
                show (8 * e₀ - 7) + 2 + (8 * e₀ - 10) = 16 * e₀ - 15 by omega]
            have hn_pow : (n : ℝ) ^ (1 + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) *
                (n : ℝ) ^ (8 * e₀ - 7) =
                (n : ℝ) ^ ((8 * (e₀ : ℝ) - 6) + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) (8 * e₀ - 7), ← Real.rpow_add hn_pos]
              congr 1; push_cast [Nat.cast_sub (by omega : 7 ≤ 8 * e₀)]; ring
            calc 2 ^ (8 * e₀ - 7) * ((4 * C1 ^ 2 * (g : ℝ) ^ 3 *
                    (n : ℝ) ^ (1 + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ))) *
                    (2 ^ (8 * e₀ - 10) * (g : ℝ) ^ (8 * e₀ - 10))) * (n : ℝ) ^ (8 * e₀ - 7)
                  = (2 ^ (8 * e₀ - 7) * 4 * 2 ^ (8 * e₀ - 10)) * C1 ^ 2 *
                      ((n : ℝ) ^ (1 + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) *
                        (n : ℝ) ^ (8 * e₀ - 7)) * ((g : ℝ) ^ 3 * (g : ℝ) ^ (8 * e₀ - 10)) := by ring
              _ = _ := by rw [h2_pow, hn_pow, hg_pow]
    have hroot := rpow_le_from_nat_pow_rwh (Nat.cast_nonneg _) hn_pos (by positivity)
      (by omega : 0 < 16 * e₀ - 14) hpow_rad
    have hexp : ((8 * (e₀ : ℝ) - 6) + (e₀ : ℝ) * (16 * (e₀ : ℝ) - 14) * δ / (e₀ : ℝ)) /
        ((16 * e₀ - 14 : ℕ) : ℝ) = (4 * (e₀ : ℝ) - 3) / (8 * (e₀ : ℝ) - 7) + δ := by
      have hc : ((16 * e₀ - 14 : ℕ) : ℝ) = 16 * (e₀ : ℝ) - 14 := by
        rw [Nat.cast_sub (by omega : 14 ≤ 16 * e₀)]; push_cast; ring
      have he0 : (e₀ : ℝ) ≠ 0 := by linarith
      have hd1 : 8 * (e₀ : ℝ) - 7 ≠ 0 := by linarith
      have hd2 : 16 * (e₀ : ℝ) - 14 ≠ 0 := by linarith
      rw [hc, div_eq_iff hd2]; field_simp; ring
    rw [hexp] at hroot
    exact hroot.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right A0 A1) (le_max_left _ _)) (by positivity))
  · -- Part 2 (fixed `e₀`, `¬ q₀ ∣ P.p + 1`): `rad(n) ≤ A * n ^ (2e₀ / (4e₀ - 1) + δ)`
    intro hndvd
    have hstep0 := hmk_step C2 _ 0 hC2 (by omega) (hM2 n P q₀ hα hq₀_m he_eq hp_dvd).1
      (by simpa only [Nat.sub_zero] using hrad_p1_ndvd_nat hndvd)
    have hq8 := block1_fixed_e_step_rpow hC2 hε2_pos hq_pos hg_pos hn_pos he₀ (by omega)
      hq2e_le_n hq2e_le_gp_div hm_pos hstep0
    have hrad_g_r : (radical n : ℝ) ^ 2 * (g : ℝ) ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
      exact_mod_cast hrad_sq_g_nat
    have hpow_rad : (radical n : ℝ) ^ (8 * e₀ - 2) ≤
        (2 ^ (4 * e₀ + 1) * C2 ^ 2) *
          (n : ℝ) ^ ((4 * (e₀ : ℝ)) + ((e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ) / (e₀ : ℝ)) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hg_pos 3)
      have h1 := pow_le_pow_left₀ (by positivity) hrad_g_r (4 * e₀ - 1)
      have hg3_le : (g : ℝ) ^ 3 ≤ (g : ℝ) ^ (4 * e₀ - 1) := pow_le_pow_right₀ hg_ge1 (by omega)
      have hL : ((radical n : ℝ) ^ 2 * (g : ℝ)) ^ (4 * e₀ - 1) =
          (radical n : ℝ) ^ (8 * e₀ - 2) * (g : ℝ) ^ (4 * e₀ - 1) := by
        rw [mul_pow, ← pow_mul, show 2 * (4 * e₀ - 1) = 8 * e₀ - 2 by omega]
      have hR1 : (2 * (q₀ : ℝ) ^ 2 * (n : ℝ)) ^ (4 * e₀ - 1) =
          2 ^ (4 * e₀ - 1) * (q₀ : ℝ) ^ (8 * e₀ - 2) * (n : ℝ) ^ (4 * e₀ - 1) := by
        rw [mul_pow, mul_pow, ← pow_mul, show 2 * (4 * e₀ - 1) = 8 * e₀ - 2 by omega]
      have hq8' : (q₀ : ℝ) ^ (8 * e₀ - 2) ≤ 4 * C2 ^ 2 * (g : ℝ) ^ 3 *
          (n : ℝ) ^ (1 + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) := by
        simpa only [mul_zero, Nat.sub_zero] using hq8
      calc (radical n : ℝ) ^ (8 * e₀ - 2) * (g : ℝ) ^ 3
            ≤ (radical n : ℝ) ^ (8 * e₀ - 2) * (g : ℝ) ^ (4 * e₀ - 1) :=
              mul_le_mul_of_nonneg_left hg3_le (by positivity)
        _ = ((radical n : ℝ) ^ 2 * (g : ℝ)) ^ (4 * e₀ - 1) := hL.symm
        _ ≤ 2 ^ (4 * e₀ - 1) * (q₀ : ℝ) ^ (8 * e₀ - 2) * (n : ℝ) ^ (4 * e₀ - 1) := by
              rw [← hR1]; exact h1
        _ ≤ 2 ^ (4 * e₀ - 1) * (4 * C2 ^ 2 * (g : ℝ) ^ 3 *
              (n : ℝ) ^ (1 + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ))) *
              (n : ℝ) ^ (4 * e₀ - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq8' (by positivity)) (by positivity)
        _ = (2 ^ (4 * e₀ + 1) * C2 ^ 2) *
              (n : ℝ) ^ ((4 * (e₀ : ℝ)) + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) *
              (g : ℝ) ^ 3 := by
            have h2_pow : (2 : ℝ) ^ (4 * e₀ - 1) * 4 = (2 : ℝ) ^ (4 * e₀ + 1) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add,
                show (4 * e₀ - 1) + 2 = 4 * e₀ + 1 by omega]
            have hn_pow : (n : ℝ) ^ (1 + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) *
                (n : ℝ) ^ (4 * e₀ - 1) =
                (n : ℝ) ^ ((4 * (e₀ : ℝ)) + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) := by
              rw [← Real.rpow_natCast (n : ℝ) (4 * e₀ - 1), ← Real.rpow_add hn_pos]
              congr 1; push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * e₀)]; ring
            calc 2 ^ (4 * e₀ - 1) * (4 * C2 ^ 2 * (g : ℝ) ^ 3 *
                    (n : ℝ) ^ (1 + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ))) *
                    (n : ℝ) ^ (4 * e₀ - 1)
                  = (2 ^ (4 * e₀ - 1) * 4) * C2 ^ 2 *
                      ((n : ℝ) ^ (1 + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) *
                        (n : ℝ) ^ (4 * e₀ - 1)) * (g : ℝ) ^ 3 := by ring
              _ = _ := by rw [h2_pow, hn_pow]
    have hroot := rpow_le_from_nat_pow_rwh (Nat.cast_nonneg _) hn_pos (by positivity)
      (by omega : 0 < 8 * e₀ - 2) hpow_rad
    have hexp : ((4 * (e₀ : ℝ)) + (e₀ : ℝ) * (8 * (e₀ : ℝ) - 2) * δ / (e₀ : ℝ)) /
        ((8 * e₀ - 2 : ℕ) : ℝ) = 2 * (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + δ := by
      have hc : ((8 * e₀ - 2 : ℕ) : ℝ) = 8 * (e₀ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 8 * e₀)]; push_cast; ring
      have he0 : (e₀ : ℝ) ≠ 0 := by linarith
      have hd1 : 4 * (e₀ : ℝ) - 1 ≠ 0 := by linarith
      have hd2 : 8 * (e₀ : ℝ) - 2 ≠ 0 := by linarith
      rw [hc, div_eq_iff hd2]; field_simp; ring
    rw [hexp] at hroot
    exact hroot.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left A2 A3) (le_max_right _ _)) (by positivity))
  · -- Part 4: `¬ q₀ ∣ P.p + 1 → P.p ≤ A * n ^ (e₀ / (4e₀ - 1) + δ)`
    intro hndvd
    have hstep0 := hmk_step C3 _ 0 hC3 (by omega) (hM3 n P q₀ hα hq₀_m he_eq hp_dvd).1
      (by simpa only [Nat.sub_zero] using hrad_p1_ndvd_nat hndvd)
    have hq8 := block1_fixed_e_step_rpow hC3 hε3_pos hq_pos hg_pos hn_pos he₀ (by omega)
      hq2e_le_n hq2e_le_gp_div hm_pos hstep0
    have hgp_le_r : (g : ℝ) * (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * e₀) := by exact_mod_cast hgp_le_nat
    have hpow_p : (P.p : ℝ) ^ (4 * e₀ - 1) ≤
        (2 ^ (4 * e₀ - 1) * (4 * C3 ^ 2) ^ e₀) * (n : ℝ) ^ ((e₀ : ℝ) + (4 * (e₀ : ℝ) - 1) * δ) := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hg_pos (3 * e₀))
      have h1 := pow_le_pow_left₀ (by positivity) hgp_le_r (4 * e₀ - 1)
      have hq8' : (q₀ : ℝ) ^ (8 * e₀ - 2) ≤ 4 * C3 ^ 2 * (g : ℝ) ^ 3 *
          (n : ℝ) ^ (1 + (4 * (e₀ : ℝ) - 1) * δ / (e₀ : ℝ)) := by
        simpa only [mul_zero, Nat.sub_zero] using hq8
      have hq8_e := pow_le_pow_left₀ (by positivity) hq8' e₀
      have hq_exp : ((q₀ : ℝ) ^ (2 * e₀)) ^ (4 * e₀ - 1) = ((q₀ : ℝ) ^ (8 * e₀ - 2)) ^ e₀ := by
        rw [← pow_mul, ← pow_mul]
        congr 1; zify [show 1 ≤ 4 * e₀ by omega, show 2 ≤ 8 * e₀ by omega]; ring
      have hn_exp : ((n : ℝ) ^ (1 + (4 * (e₀ : ℝ) - 1) * δ / (e₀ : ℝ))) ^ e₀ =
          (n : ℝ) ^ ((e₀ : ℝ) + (4 * (e₀ : ℝ) - 1) * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) e₀, ← Real.rpow_mul hn_pos.le]
        congr 1; field_simp [show (e₀ : ℝ) ≠ 0 by linarith]
      have hg3e_le : (g : ℝ) ^ (3 * e₀) ≤ (g : ℝ) ^ (4 * e₀ - 1) := pow_le_pow_right₀ hg_ge1 (by omega)
      calc (g : ℝ) ^ (3 * e₀) * (P.p : ℝ) ^ (4 * e₀ - 1)
            ≤ (g : ℝ) ^ (4 * e₀ - 1) * (P.p : ℝ) ^ (4 * e₀ - 1) :=
              mul_le_mul_of_nonneg_right hg3e_le (by positivity)
        _ = ((g : ℝ) * (P.p : ℝ)) ^ (4 * e₀ - 1) := (mul_pow _ _ _).symm
        _ ≤ (2 * (q₀ : ℝ) ^ (2 * e₀)) ^ (4 * e₀ - 1) := h1
        _ = 2 ^ (4 * e₀ - 1) * ((q₀ : ℝ) ^ (8 * e₀ - 2)) ^ e₀ := by rw [mul_pow, hq_exp]
        _ ≤ 2 ^ (4 * e₀ - 1) * ((4 * C3 ^ 2 * (g : ℝ) ^ 3 *
              (n : ℝ) ^ (1 + (4 * (e₀ : ℝ) - 1) * δ / (e₀ : ℝ))) ^ e₀) :=
            mul_le_mul_of_nonneg_left hq8_e (by positivity)
        _ = (g : ℝ) ^ (3 * e₀) * ((2 ^ (4 * e₀ - 1) * (4 * C3 ^ 2) ^ e₀) *
              (n : ℝ) ^ ((e₀ : ℝ) + (4 * (e₀ : ℝ) - 1) * δ)) := by
            rw [mul_pow, mul_pow, ← pow_mul, hn_exp]; ring
    have hroot := rpow_le_from_nat_pow_rwh (Nat.cast_nonneg _) hn_pos (by positivity)
      (by omega : 0 < 4 * e₀ - 1) hpow_p
    have hexp : ((e₀ : ℝ) + (4 * (e₀ : ℝ) - 1) * δ) / ((4 * e₀ - 1 : ℕ) : ℝ) =
        (e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + δ := by
      have hc : ((4 * e₀ - 1 : ℕ) : ℝ) = 4 * (e₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 4 * e₀)]; push_cast; ring
      have hd : 4 * (e₀ : ℝ) - 1 ≠ 0 := by linarith
      rw [hc, add_div, mul_div_cancel_left₀ δ hd]
    rw [hexp] at hroot
    exact hroot.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_right A2 A3) (le_max_right _ _)) (by positivity))

private theorem block1_uniform_range (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e : ℕ) (he : 2 ≤ e) {δ : ℝ} (hδ : 0 < δ) :
    ∀ E : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        e ≤ P.m.factorization q₀ → P.m.factorization q₀ ≤ E →
        (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ) := by
  intro E
  induction E with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ _ _ h1 h2 ↦ by omega⟩
  | succ E ih =>
    obtain ⟨A₁, hA₁, hbd₁⟩ := ih
    by_cases hge : e ≤ E + 1
    · obtain ⟨A₂, hA₂, hbd₂⟩ := block1_fixed_e_all_four hTV (E + 1) (by omega) hδ
      refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _),
        fun n P q₀ hα hq₀_m hp_dvd hlo hhi ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hhi with heq | hlt
      · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
          have : 0 < n := by
            rw [n_eq_alpha_one_rwh P hα]; exact Nat.mul_pos P.hp_prime.pos (pow_pos (m_pos_rwh P) 2)
          exact_mod_cast this
        have hstep := hbd₂ n P q₀ hα hq₀_m heq (heq ▸ hp_dvd)
        have hmono : 2 * ((E + 1 : ℕ) : ℝ) / (4 * ((E + 1 : ℕ) : ℝ) - 1) ≤
            2 * (e : ℝ) / (4 * (e : ℝ) - 1) := by
          have he_r : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
          have hE_r : (e : ℝ) ≤ ((E + 1 : ℕ) : ℝ) := by exact_mod_cast hge
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hlt_frac : (4 * ((E + 1 : ℕ) : ℝ) - 3) / (8 * ((E + 1 : ℕ) : ℝ) - 7) ≤
            2 * ((E + 1 : ℕ) : ℝ) / (4 * ((E + 1 : ℕ) : ℝ) - 1) := by
          have hE_r : (2 : ℝ) ≤ ((E + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ E + 1)
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        by_cases hqp1 : q₀ ∣ P.p + 1
        · exact (hstep.2.1 hqp1).trans (mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity)
            (lt_of_lt_of_le hA₁ (le_max_left _ _)).le)
        · exact (hstep.2.2.1 hqp1).trans (mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity)
            (lt_of_lt_of_le hA₁ (le_max_left _ _)).le)
      · exact (hbd₁ n P q₀ hα hq₀_m hp_dvd hlo (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact ⟨A₁, hA₁, fun _ _ _ _ _ _ hlo hhi ↦ by omega⟩

/-- **[Block 1 — Global Unbounded-`g` Zero-`Poly` `H1` Radical/Top-Prime Atlas]**:
Under `TruncatedVojtaSigmaSurfaceStmt` alone (zero `Poly`, unbounded `g`), for every `2 ≤ e` and
`0 < δ`, there exists `A > 0` such that for all `P.α = 1` OPNs with Euler generator `q₀`:
1. At `e₀ = e`: `P.v * (g / radical g) ≤ A * q₀ ^ (1 + δ)`;
2. For all `e ≤ e₀`: `radical n ≤ A * n ^ (2e / (4e - 1) + δ)` (`4/7 + δ` at `e = 2`, `6/11 + δ` at `e = 3`);
3. At `e₀ = e`, `q₀ ∣ P.p + 1`: `radical n ≤ A * n ^ ((4e - 3) / (8e - 7) + δ)` (`5/9 + δ` at `e = 2`);
4. At `e₀ = e`, `¬ (q₀ ∣ P.p + 1)`: `P.p ≤ A * n ^ (e / (4e - 1) + δ)`. -/
theorem hirzebruch_vojta_unbounded_g_v_pinch_and_H1_radical_atlas_zero_poly
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (e : ℕ) (he : 2 ≤ e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        let g := σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p
        (P.m.factorization q₀ = e →
          (P.v : ℝ) * ((g : ℝ) / (radical g : ℝ)) ≤ A * (q₀ : ℝ) ^ (1 + δ)) ∧
        (e ≤ P.m.factorization q₀ →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ)) ∧
        (P.m.factorization q₀ = e → q₀ ∣ P.p + 1 →
          (radical n : ℝ) ≤ A * (n : ℝ) ^ ((4 * (e : ℝ) - 3) / (8 * (e : ℝ) - 7) + δ)) ∧
        (P.m.factorization q₀ = e → ¬ (q₀ ∣ P.p + 1) →
          (P.p : ℝ) ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ)) := by
  obtain ⟨A₁, hA₁, hfixed⟩ := block1_fixed_e_all_four hTV e he hδ
  obtain ⟨A₂, _, hrange⟩ := block1_uniform_range hTV e he hδ (4 * e)
  set A : ℝ := max (max A₁ A₂) 2
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  refine ⟨A, hA_pos, fun n P q₀ hα hq₀_m hp_dvd ↦ ?_⟩
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 := (hfixed n P q₀ hα hq₀_m heq (heq ▸ hp_dvd)).1
    have hg_eq : g = σ 1 (q₀ ^ (2 * e)) / P.p := by dsimp only [g]; rw [heq]
    rw [hg_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left A₁ A₂) (le_max_left _ _)) (by positivity))
  · intro hge
    by_cases hle : P.m.factorization q₀ ≤ 4 * e
    · exact (hrange n P q₀ hα hq₀_m hp_dvd hge hle).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right A₁ A₂) (le_max_left _ _)) (by positivity))
    · exact (block1_unconditional_tail_bound P hα he hq₀_m hp_dvd (by omega) hδ).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro heq hqp1
    exact ((hfixed n P q₀ hα hq₀_m heq (heq ▸ hp_dvd)).2.1 hqp1).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left A₁ A₂) (le_max_left _ _)) (by positivity))
  · intro heq hndvd
    exact ((hfixed n P q₀ hα hq₀_m heq (heq ▸ hp_dvd)).2.2.2 hndvd).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left A₁ A₂) (le_max_left _ _)) (by positivity))

/-! ### Block 2 — Unconditional `not_three_dvd_s_coprime_decomp` (`s_g`-Deduplication Miracle!) -/

private theorem no_prime_mod3_eq2_dvd_geom_sq_rwh {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (r : ℕ) : ¬ (q ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) = 0 := by
    have hcast : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast; exact hcast
  have hr_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0] at hzero; norm_num at hzero
  have hr_ne1 : (r : ZMod q) ≠ 1 := fun h1 ↦ by
    rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hzero
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    omega
  have hr3 : (r : ZMod q) ^ 3 = 1 := by
    have hsub : (r : ZMod q) ^ 3 - 1 =
        ((r : ZMod q) - 1) * ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) := by ring
    rw [hzero, mul_zero] at hsub; exact sub_eq_zero.mp hsub
  let u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
  have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hr_ne1 (by simpa [u] using congrArg Units.val h1)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have hd := orderOf_dvd_card (x := u)
    rwa [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hd
  have := hq.two_le; omega

private theorem sigma_one_prod_prime_pow_rwh (S : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ S, r.Prime) :
    σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [sigma_one_apply]; decide
  | @insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow (f a) (f r)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem nonGeneratorExcess_eq_prod_S2_rwh {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos : 0 < P.m := m_pos_rwh P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hrad_fact : ∀ r ∈ P.m.primeFactors, (radical P.m).factorization r = 1 := fun r hr ↦ by
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]; simp only [hr, ↓reduceIte]
  have hK_fact : ∀ r ∈ P.m.primeFactors, K.factorization r = P.m.factorization r - 1 := fun r hr ↦ by
    have hmul : (K * radical P.m).factorization r =
        K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact r hr] at hmul; omega
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hsub : K.primeFactors ⊆ P.m.primeFactors := fun r hr ↦
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨Nat.prime_of_mem_primeFactors hr,
        dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨radical P.m, hKm.symm⟩⟩
    have h1 := (Nat.prod_factorization_pow_eq_self hK_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h1
    rw [h1]
    have h2 : ∏ r ∈ K.primeFactors, r ^ K.factorization r =
        ∏ r ∈ P.m.primeFactors, r ^ K.factorization r :=
      Finset.prod_subset hsub fun r hr hnot ↦ by
        have h0 : K.factorization r = 0 := by
          by_contra hne
          have hr_pr := Nat.prime_of_mem_primeFactors hr
          exact hnot ((Nat.mem_primeFactors_of_ne_zero hK_pos.ne').mpr
            ⟨hr_pr, (hr_pr.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)⟩)
        rw [h0, pow_zero]
    rw [h2]; exact Finset.prod_congr rfl fun r hr ↦ by rw [hK_fact r hr]
  have hK_split : K = q₀ ^ (P.m.factorization q₀ - 1) *
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
    rw [hK_prod, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀]
    congr 1; symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    have hle1 : P.m.factorization r ≤ 1 := by
      by_contra hgt; exact hnot (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    rw [show P.m.factorization r - 1 = 0 by omega, pow_zero]
  unfold nonGeneratorExcess
  change K / q₀ ^ (P.m.factorization q₀ - 1) = _
  rw [hK_split, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primeFactors hq₀).pos _)]

private theorem prime_exp_one_mod3_one_imp_three_dvd_n_rwh {n r : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr : r ∈ P.m.primeFactors) (he1 : P.m.factorization r = 1) (hr1 : r % 3 = 1) : 3 ∣ n := by
  have hm_pos : 0 < P.m := m_pos_rwh P
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have h3_dvd_σr : 3 ∣ σ 1 (r ^ 2) := by
    rw [sigma_one_prime_pow_rwh hr_pr]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    refine ⟨3 * (r / 3) ^ 2 + 3 * (r / 3) + 1, ?_⟩
    have hr_eq : r = 3 * (r / 3) + 1 := by omega
    conv_lhs => rw [hr_eq]
    ring
  have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr) 2
  have hcop_r : Nat.Coprime (r ^ 2) (P.m ^ 2 / r ^ 2) := by
    refine (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
    have hr3 : r ^ 3 ∣ P.m ^ 2 := by
      rw [← Nat.mul_div_cancel' hr2_dvd_m2, show r ^ 3 = r ^ 2 * r by ring]
      exact mul_dvd_mul_left (r ^ 2) hd
    have hv := (hr_pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hr3
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv; omega
  have hσr_dvd_2n : σ 1 (r ^ 2) ∣ 2 * n := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    rw [← hσn]; conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← Nat.mul_div_cancel' hr2_dvd_m2, isMultiplicative_sigma.map_mul_of_coprime hcop_r]
    exact dvd_mul_right _ _
  exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (dvd_trans h3_dvd_σr hσr_dvd_2n)

/-- **[Block 2 — Unconditional `not_three_dvd_s_coprime_decomp` (`s_g`-Deduplication Miracle!)]**:
For EVERY `P.α = 1` OPN with `¬ (3 ∣ n)`, `q₀ ∈ P.m.primeFactors`, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`,
and `q₀ % 3 = 1`:
1. `2 ≤ P.m.factorization q₀` unconditionally;
2. `s₀ := if q₀ ∣ P.s then P.s / q₀ else P.s` factors into coprime positive integers `s_g * s_rem`
   with `s_g.primeFactors ⊆ g.primeFactors` (`s_g ∣ radical g`, `s_g ≤ radical g`) and
   `s_rem < 2 * (nonGeneratorExcess P q₀) ^ 5` (hence `s₀ < 2 * radical g * K' ^ 5`). -/
theorem not_three_dvd_s_coprime_decomp
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h3 : ¬ (3 ∣ n)) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 1) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let K' := nonGeneratorExcess P q₀
    let s₀ := if q₀ ∣ P.s then P.s / q₀ else P.s
    2 ≤ e₀ ∧
    ∃ s_g s_rem : ℕ, 0 < s_g ∧ 0 < s_rem ∧
      s₀ = s_g * s_rem ∧ Nat.Coprime s_g s_rem ∧
      s_g.primeFactors ⊆ g.primeFactors ∧
      s_g ∣ radical g ∧ s_g ≤ radical g ∧
      s_rem < 2 * K' ^ 5 ∧ s₀ < 2 * radical g * K' ^ 5 := by
  intro e₀ g K' s₀
  have hm_pos : 0 < P.m := m_pos_rwh P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have he₀_ge2 : 2 ≤ e₀ := by
    by_contra hlt
    exact h3 (prime_exp_one_mod3_one_imp_three_dvd_n_rwh hperf P hα1 hq₀ (by omega) hq₀_mod3)
  have h3_ndvd_m : ¬ (3 ∣ P.m) := fun h3m ↦ h3 (by
    conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
  set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁₂ := ∏ r ∈ S₁₂, r
  set M₂ := ∏ r ∈ S₂, r ^ P.m.factorization r
  have herase : P.m.primeFactors.erase q₀ = S₁₂ ∪ S₂ := by
    ext r
    simp only [Finset.mem_union, S₁₂, S₂, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have hr_m := Finset.mem_of_mem_erase hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have he1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    by_cases h2 : 2 ≤ P.m.factorization r
    · exact Or.inr ⟨hr, h2⟩
    · have heq1 : P.m.factorization r = 1 := by omega
      have hne0 : r % 3 ≠ 0 := fun h0 ↦ h3_ndvd_m
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm ▸ Nat.dvd_of_mem_primeFactors hr_m)
      have hne1 : r % 3 ≠ 1 := fun h1 ↦
        h3 (prime_exp_one_mod3_one_imp_three_dvd_n_rwh hperf P hα1 hr_m heq1 h1)
      exact Or.inl ⟨hr, heq1, by omega⟩
  have hdisj : Disjoint S₁₂ S₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hidx_eq : P.index = g * σ 1 ((nonGeneratorPart P q₀) ^ 2) := hcof.2.2.2.2.1
  obtain ⟨_, hm₀_mul, _, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_eq : nonGeneratorPart P q₀ = M₁₂ * M₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀,
      herase, Finset.prod_union hdisj] at hfac
    have hM12_eq : ∏ r ∈ S₁₂, r ^ P.m.factorization r = M₁₂ :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
    rw [hM12_eq] at hfac
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hq₀_pr.pos e₀) (by rw [hm₀_mul, hfac, mul_comm])
  have hcop_M : Nat.Coprime M₁₂ M₂ :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))).mpr
        (fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ ht))).pow_right _
  have hidx_fac : P.index = g * σ 1 (M₁₂ ^ 2) * σ 1 (M₂ ^ 2) := by
    rw [hidx_eq, hm₀_eq, mul_pow,
      isMultiplicative_sigma.map_mul_of_coprime (hcop_M.pow 2 2), mul_assoc]
  -- Properties of `s₀`
  have hs₀_dvd_s : s₀ ∣ P.s := by
    dsimp only [s₀]; split_ifs with h
    · exact Nat.div_dvd_of_dvd h
    · exact dvd_rfl
  have hs₀_pos : 0 < s₀ := by
    dsimp only [s₀]; split_ifs with h
    · exact Nat.div_pos (Nat.le_of_dvd P.hs_pos h) hq₀_pr.pos
    · exact P.hs_pos
  have hs₀_sf : Squarefree s₀ := P.hs_squarefree.squarefree_of_dvd hs₀_dvd_s
  have hq₀_ndvd_s₀ : ¬ (q₀ ∣ s₀) := by
    dsimp only [s₀]; split_ifs with h
    · intro hd
      exact hq₀_pr.not_isUnit (P.hs_squarefree q₀
        (by rw [← Nat.mul_div_cancel' h]; exact mul_dvd_mul_left q₀ hd))
    · exact h
  have hs₀_prod : s₀ = ∏ r ∈ s₀.primeFactors, r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs₀_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have he1 : 1 ≤ s₀.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hs₀_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    have hle1 : s₀.factorization r ≤ 1 := by
      by_contra hgt
      exact hr_pr.not_isUnit (hs₀_sf r (by
        rw [← sq]; exact dvd_trans (pow_dvd_pow r (by omega)) (Nat.ordProj_dvd s₀ r)))
    rw [show s₀.factorization r = 1 by omega, pow_one]
  set F_g := s₀.primeFactors.filter (fun r ↦ r ∣ g)
  set F_rem := s₀.primeFactors.filter (fun r ↦ ¬ (r ∣ g))
  set s_g := ∏ r ∈ F_g, r
  set s_rem := ∏ r ∈ F_rem, r
  have hs_g_pos : 0 < s_g := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hs_rem_pos : 0 < s_rem := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hs₀_split : s₀ = s_g * s_rem := by
    rw [hs₀_prod]; exact (Finset.prod_filter_mul_prod_filter_not s₀.primeFactors (fun r ↦ r ∣ g) id).symm
  have hcop_s : Nat.Coprime s_g s_rem :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr fun h ↦
        (Finset.mem_filter.mp ht).2 (h ▸ (Finset.mem_filter.mp hr).2)
  have hFg_sub_g : F_g ⊆ g.primeFactors := fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1,
      (Finset.mem_filter.mp hr).2, hg_pos.ne'⟩
  have hsg_pf_sub : s_g.primeFactors ⊆ g.primeFactors := fun r hr ↦ by
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨t, ht_mem, hr_dvd_t⟩ := hr_pr.prime.exists_mem_finset_dvd (Nat.dvd_of_mem_primeFactors hr)
    have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht_mem).1
    exact hFg_sub_g ((Nat.prime_dvd_prime_iff_eq hr_pr ht_pr).mp hr_dvd_t ▸ ht_mem)
  have hsg_dvd_rad : s_g ∣ radical g := Finset.prod_dvd_prod_of_subset _ _ _ hFg_sub_g
  have hsg_le_rad : s_g ≤ radical g := Nat.le_of_dvd (radical_pos_rwh g) hsg_dvd_rad
  -- Split `s_rem = s_rem_2 * s_rem_12` by `r ∈ S₂` vs `r ∉ S₂`.
  set s_rem_2 := ∏ r ∈ F_rem.filter (· ∈ S₂), r
  set s_rem_12 := ∏ r ∈ F_rem.filter (· ∉ S₂), r
  have hs_rem_split : s_rem = s_rem_2 * s_rem_12 :=
    (Finset.prod_filter_mul_prod_filter_not F_rem (· ∈ S₂) id).symm
  have hK'_eq : K' = ∏ r ∈ S₂, r ^ (P.m.factorization r - 1) :=
    nonGeneratorExcess_eq_prod_S2_rwh P hq₀
  have hK'_pos : 0 < K' := by
    rw [hK'_eq]
    exact Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hs_rem_2_le : s_rem_2 ≤ K' := by
    have hsub : F_rem.filter (· ∈ S₂) ⊆ S₂ := fun r hr ↦ (Finset.mem_filter.mp hr).2
    have hdvd : s_rem_2 ∣ K' := by
      rw [hK'_eq]
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
        (Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ by
          have he2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
          simpa only [pow_one] using pow_dvd_pow r (by omega : 1 ≤ P.m.factorization r - 1))
    exact Nat.le_of_dvd hK'_pos hdvd
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
  have hs_rem_12_le : s_rem_12 ≤ σ 1 (M₂ ^ 2) := by
    have hsub : F_rem.filter (· ∉ S₂) ⊆ (σ 1 (M₂ ^ 2)).primeFactors := fun r hr ↦ by
      have hr_Frem := (Finset.mem_filter.mp hr).1
      have hr_notS2 := (Finset.mem_filter.mp hr).2
      have hr_s₀ := (Finset.mem_filter.mp hr_Frem).1
      have hr_ndvd_g : ¬ (r ∣ g) := (Finset.mem_filter.mp hr_Frem).2
      have hr_pr := Nat.prime_of_mem_primeFactors hr_s₀
      have hr_dvd_s₀ : r ∣ s₀ := Nat.dvd_of_mem_primeFactors hr_s₀
      have hr_ne_q₀ : r ≠ q₀ := fun h ↦ hq₀_ndvd_s₀ (h ▸ hr_dvd_s₀)
      have hr_dvd_s : r ∣ P.s := dvd_trans hr_dvd_s₀ hs₀_dvd_s
      have hr_dvd_m : r ∣ P.m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_dvd_s P.u) P.v
      have hr_er : r ∈ P.m.primeFactors.erase q₀ :=
        Finset.mem_erase.mpr ⟨hr_ne_q₀, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_dvd_m⟩⟩
      rw [herase, Finset.mem_union] at hr_er
      have hr_S12 : r ∈ S₁₂ := hr_er.resolve_right hr_notS2
      have hr_mod3 : r % 3 = 2 := (Finset.mem_filter.mp hr_S12).2.2
      have hr_ndvd_σM12 : ¬ (r ∣ σ 1 (M₁₂ ^ 2)) := by
        intro hd
        have hM12_sq : M₁₂ ^ 2 = ∏ t ∈ S₁₂, t ^ 2 := by rw [Finset.prod_pow]
        rw [hM12_sq, sigma_one_prod_prime_pow_rwh S₁₂ (fun _ ↦ 2)
          (fun t ht ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))] at hd
        obtain ⟨t, ht, hr_dvd_t⟩ := hr_pr.prime.exists_mem_finset_dvd hd
        have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
        rw [sigma_one_prime_pow_rwh ht_pr] at hr_dvd_t
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hr_dvd_t
        exact no_prime_mod3_eq2_dvd_geom_sq_rwh hr_pr hr_mod3 t
          (by simpa only [show 1 + t + t ^ 2 = t ^ 2 + t + 1 by ring] using hr_dvd_t)
      have hr_dvd_idx : r ∣ P.index := dvd_trans hr_dvd_s (dvd_mul_right P.s (P.u ^ 2))
      rw [hidx_fac] at hr_dvd_idx
      have hr_dvd_σM₂ : r ∣ σ 1 (M₂ ^ 2) := by
        rcases hr_pr.dvd_mul.mp hr_dvd_idx with h1 | h2
        · rcases hr_pr.dvd_mul.mp h1 with hg | h12
          · exact absurd hg hr_ndvd_g
          · exact absurd h12 hr_ndvd_σM12
        · exact h2
      exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_σM₂, hσM₂_pos.ne'⟩
    exact Nat.le_of_dvd hσM₂_pos
      (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (radical_dvd_self hσM₂_pos.ne').1)
  -- `σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2` via `M₂ ^ 2 ‖ n` and `P.p ∣ n / M₂ ^ 2`.
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 := by
    have hM₂_dvd_m : M₂ ∣ P.m := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      rw [hfac]
      exact Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hM₂2_dvd_n : M₂ ^ 2 ∣ n := by
      conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hM₂_dvd_m 2) P.p
    have hq_eq : n / M₂ ^ 2 = P.p * (q₀ ^ e₀ * M₁₂) ^ 2 := by
      have hm_eq : P.m = q₀ ^ e₀ * M₁₂ * M₂ := by
        rw [← hm₀_mul, hm₀_eq]; ring
      have hn_split : n = M₂ ^ 2 * (P.p * (q₀ ^ e₀ * M₁₂) ^ 2) := by
        conv_lhs => rw [n_eq_alpha_one_rwh P hα1]
        rw [hm_eq]; ring
      conv_lhs => rw [hn_split]
      rw [Nat.mul_div_cancel_left _ (pow_pos hM₂_pos 2)]
    have hcop_n : Nat.Coprime (M₂ ^ 2) (n / M₂ ^ 2) := by
      rw [hq_eq]
      have hcop_p : Nat.Coprime M₂ P.p :=
        Nat.Coprime.prod_left fun r hr ↦
          ((P.hcop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors
            (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).symm).pow_left _
      have hcop_q₀ : Nat.Coprime M₂ (q₀ ^ e₀) :=
        Nat.Coprime.prod_left fun r hr ↦
          (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
            hq₀_pr).mpr (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1)).pow_left _).pow_right _
      exact ((hcop_p.mul_right ((hcop_q₀.mul_right hcop_M.symm).pow_right 2)).pow_left 2)
    have hq_gt1 : 1 < n / M₂ ^ 2 := by
      rw [hq_eq]
      have hpos : 0 < (q₀ ^ e₀ * M₁₂) ^ 2 := pow_pos (Nat.mul_pos (pow_pos hq₀_pr.pos e₀)
        (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos)) 2
      have hp2 := P.hp_prime.two_le; nlinarith
    have hσq_gt : n / M₂ ^ 2 < σ 1 (n / M₂ ^ 2) := by
      rw [sigma_one_apply]
      have hsub : ({1, n / M₂ ^ 2} : Finset ℕ) ⊆ (n / M₂ ^ 2).divisors := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.one_mem_divisors.mpr (by omega)
        · exact Nat.mem_divisors_self _ (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ ↦ d) hsub
      rw [Finset.sum_pair (by omega : 1 ≠ n / M₂ ^ 2)] at hle; omega
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hmul : σ 1 (M₂ ^ 2) * (n / M₂ ^ 2) < (2 * M₂ ^ 2) * (n / M₂ ^ 2) := by
      calc σ 1 (M₂ ^ 2) * (n / M₂ ^ 2)
            < σ 1 (M₂ ^ 2) * σ 1 (n / M₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hσq_gt hσM₂_pos
        _ = σ 1 (M₂ ^ 2 * (n / M₂ ^ 2)) := (isMultiplicative_sigma.map_mul_of_coprime hcop_n).symm
        _ = 2 * (M₂ ^ 2 * (n / M₂ ^ 2)) := by rw [Nat.mul_div_cancel' hM₂2_dvd_n, hσn]
        _ = (2 * M₂ ^ 2) * (n / M₂ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hM₂_le_K'2 : M₂ ≤ K' ^ 2 := by
    rw [hK'_eq, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr ↦ ?_
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
    have he2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
    rw [← pow_mul]; exact Nat.pow_le_pow_right hr_pr.pos (by omega)
  have hs_rem_lt : s_rem < 2 * K' ^ 5 := by
    calc s_rem = s_rem_2 * s_rem_12 := hs_rem_split
      _ ≤ K' * σ 1 (M₂ ^ 2) := Nat.mul_le_mul hs_rem_2_le hs_rem_12_le
      _ < K' * (2 * M₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hσM₂_lt hK'_pos
      _ ≤ K' * (2 * (K' ^ 2) ^ 2) :=
          Nat.mul_le_mul_left K' (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂_le_K'2 2))
      _ = 2 * K' ^ 5 := by ring
  have hs₀_lt : s₀ < 2 * radical g * K' ^ 5 := by
    calc s₀ = s_g * s_rem := hs₀_split
      _ < radical g * (2 * K' ^ 5) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right s_rem hsg_le_rad)
            (Nat.mul_lt_mul_of_pos_left hs_rem_lt (radical_pos_rwh g))
      _ = 2 * radical g * K' ^ 5 := by ring
  exact ⟨he₀_ge2, s_g, s_rem, hs_g_pos, hs_rem_pos, hs₀_split, hcop_s, hsg_pf_sub,
    hsg_dvd_rad, hsg_le_rad, hs_rem_lt, hs₀_lt⟩

/-! ### Block 3 — `3 ∤ n` Slice (ii) Total `e₀ ≥ 5` Closure (ZERO `s`/`g`-Bound, ZERO `Poly`) -/

private theorem q0_mod3_eq1_of_not3_and_ge2_rwh
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀) : q₀ % 3 = 1 := by
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hmod : q₀ % 3 = 0 ∨ q₀ % 3 = 1 ∨ q₀ % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exfalso
    have hq3 : q₀ = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    exact h3 (by
      conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow (hq3 ▸ Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _)
  · exact h1
  · exfalso
    have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd h2).1
    omega

/-- **[Block 3 — Theorem 3.1 (`3 ∤ n` Slice (ii) Total `e₀ ≥ 5` Closure under `TruncatedVojta` Alone)]**:
Under `TruncatedVojtaSigmaSurfaceStmt` alone, for EVERY fixed `e₀ ≥ 5` (covering BOTH `a = 0` and
`a = 1`, with ZERO `s`-bound, ZERO `g`-bound, and ZERO `Poly`!), the set of `3 ∤ n` Exact Tier C
OPNs with `P.m.factorization q₀ = e₀` is bounded (`∃ B, n ≤ B`). -/
theorem slice_ii_not3_total_finite_of_truncated_vojta
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (e₀ : ℕ) (he₀ : 5 ≤ e₀) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → n ≤ B := by
  obtain ⟨C, hC, hM⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2)
  set Q₀ : ℕ := max (Nat.floor (64 * C ^ 2)) 1
  set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
  refine ⟨(R ^ R) ^ 2, fun n hodd hperf h3 htierC P hα1 q₀ hq₀ he_eq hp_dvd ↦ ?_⟩
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := he_eq ▸ hp_dvd
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_mod3 : q₀ % 3 = 1 :=
    q0_mod3_eq1_of_not3_and_ge2_rwh hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hs₀_lt⟩ :=
    not_three_dvd_s_coprime_decomp hodd hperf P hα1 h3 hq₀ hp_dvd' hq₀_mod3
  set g : ℕ := eulerGeneratorCofactor P q₀
  set K' : ℕ := nonGeneratorExcess P q₀
  have hg_eq : g = σ 1 (q₀ ^ (2 * e₀)) / P.p := by
    unfold g eulerGeneratorCofactor; rw [he_eq]
  have hg_pos_nat : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
  have hradg_le_g : radical g ≤ g := Nat.le_of_dvd hg_pos_nat (radical_dvd_self hg_pos_nat.ne').1
  have hng := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.2.2.1
    (not_lt_of_ge htierC)
  have hK'_lt_q₀ : K' < q₀ := hng.1
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := hng.2
  have hgK'2_lt : g * K' ^ 2 < 2 * q₀ ^ 2 := by
    have hq2 := hq₀_pr.two_le
    refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
    calc (q₀ - 1) * (g * K' ^ 2) = (q₀ - 1) * g * K' ^ 2 := by ring
      _ < q₀ ^ 3 := hpinch
      _ = q₀ * q₀ ^ 2 := by ring
      _ ≤ ((q₀ - 1) * 2) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
  have hs_le : P.s ≤ q₀ * (if q₀ ∣ P.s then P.s / q₀ else P.s) := by
    split_ifs with h
    · rw [Nat.mul_div_cancel' h]
    · exact Nat.le_mul_of_pos_left P.s hq₀_pr.pos
  have hrad2_s_nat : (radical g) ^ 2 * P.s ≤ 8 * g * q₀ ^ 6 := by
    have h1 : (radical g) ^ 2 * P.s ≤ g ^ 3 * (2 * q₀ * K' ^ 5) :=
      calc (radical g) ^ 2 * P.s
            ≤ (radical g) ^ 2 * (q₀ * (2 * radical g * K' ^ 5)) :=
              Nat.mul_le_mul_left _ (hs_le.trans (Nat.mul_le_mul_left q₀ hs₀_lt.le))
        _ = (radical g) ^ 3 * (2 * q₀ * K' ^ 5) := by ring
        _ ≤ g ^ 3 * (2 * q₀ * K' ^ 5) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hradg_le_g 3)
    have h2 : g ^ 2 * K' ^ 5 ≤ 4 * q₀ ^ 5 :=
      calc g ^ 2 * K' ^ 5 = (g * K' ^ 2) ^ 2 * K' := by ring
        _ ≤ (2 * q₀ ^ 2) ^ 2 * q₀ :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hgK'2_lt.le 2) hK'_lt_q₀.le
        _ = 4 * q₀ ^ 5 := by ring
    calc (radical g) ^ 2 * P.s ≤ g ^ 3 * (2 * q₀ * K' ^ 5) := h1
      _ = 2 * g * q₀ * (g ^ 2 * K' ^ 5) := by ring
      _ ≤ 2 * g * q₀ * (4 * q₀ ^ 5) := Nat.mul_le_mul_left _ h2
      _ = 8 * g * q₀ ^ 6 := by ring
  have hmaster := (hM n P q₀ hα1 hq₀ he_eq hp_dvd).2.2
  rw [← hg_eq] at hmaster
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
  have hq_exp : (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ((1 : ℝ) / 2)) = (q₀ : ℝ) ^ (2 * e₀ - 3) := by
    rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ - 3)]
    congr 1; rw [Nat.cast_sub (by omega : 3 ≤ 2 * e₀)]; push_cast; ring
  have hq_pow_le : (q₀ : ℝ) ^ (2 * e₀ - 3) ≤ 64 * C ^ 2 * (q₀ : ℝ) ^ 6 := by
    refine le_of_mul_le_mul_right ?_ hg_pos
    calc (q₀ : ℝ) ^ (2 * e₀ - 3) * (g : ℝ)
          = (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ((1 : ℝ) / 2)) * (g : ℝ) := by rw [hq_exp]
      _ ≤ (8 * C ^ 2) * ((radical g : ℝ) ^ 2 * (P.s : ℝ)) := by linarith
      _ ≤ (8 * C ^ 2) * (8 * (g : ℝ) * (q₀ : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hrad2_s_nat) (by positivity)
      _ = (64 * C ^ 2 * (q₀ : ℝ) ^ 6) * (g : ℝ) := by ring
  have hq_le_C : (q₀ : ℝ) ≤ 64 * C ^ 2 := by
    have h1 : (q₀ : ℝ) ^ (2 * e₀ - 9) ≤ 64 * C ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hq_pos 6)
      rwa [← pow_add, show 2 * e₀ - 9 + 6 = 2 * e₀ - 3 by omega]
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    have hq_le_pow : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (2 * e₀ - 9) := by
      simpa only [pow_one] using pow_le_pow_right₀ hq_ge1 (by omega : 1 ≤ 2 * e₀ - 9)
    exact hq_le_pow.trans h1
  have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor hq_le_C) (le_max_left _ _)
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le

private theorem odd_of_dvd_odd_rwh {a b : ℕ} (hb : Odd b) (hd : a ∣ b) : Odd a := by
  rcases hd with ⟨k, rfl⟩; exact (Nat.odd_mul.mp hb).1

private theorem m_odd_rwh {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2 : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left (P.m ^ 2) _
  exact odd_of_dvd_odd_rwh hodd (dvd_trans (dvd_pow_self P.m (by decide)) hm2)

private theorem slice_ii_not3_a1_dedup_triple
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha1 : q₀ ∣ P.s * P.v ^ 2) :
    let e₀ := P.m.factorization q₀
    let K' := nonGeneratorExcess P q₀
    5 ≤ K' ∧ 127 ≤ q₀ ∧ 5 * K' ^ 2 < q₀ ∧
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
      q₀ ^ (2 * e₀) < C ∧ (radical (A * B * C)) ^ 2 * K' < 2 * q₀ ^ (2 * e₀ + 9) := by
  intro e₀ K'
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_rwh (m_odd_rwh hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hq₀_mod3, he2, _, _, hK'_ge3, h5K2_lt, hq61,
    ⟨μ, _, hμ6, _, _, hg_eq, _, _, _, _, _, h50, _, _,
      ⟨s', hs'_pos, hs_eq, _, _, habc_s', habc_cop⟩⟩, _, _, _⟩ :=
    slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  obtain ⟨_, hK'_ge5, hq127, _⟩ :=
    slice_ii_a1_not_three_dvd_sharp_kills hodd hperf h3 P hα1 htierC hq₀ hp_dvd ha1
  obtain ⟨_, s_g, s_rem, hs_g_pos, hs_rem_pos, hs₀_split, _, hsg_pf_sub, _, _, hs_rem_lt, _⟩ :=
    not_three_dvd_s_coprime_decomp hodd hperf P hα1 h3 hq₀ hp_dvd hq₀_mod3
  have hs'_eq_s₀ : s' = if q₀ ∣ P.s then P.s / q₀ else P.s := by
    have hq_dvd_s : q₀ ∣ P.s := ⟨s', hs_eq⟩
    split_ifs
    rw [hs_eq, Nat.mul_div_cancel_left _ hq₀_pr.pos]
  have hs'_fac : s' = s_g * s_rem := hs'_eq_s₀.trans hs₀_split
  have hs_rem_le_s' : s_rem ≤ s' := by rw [hs'_fac]; exact Nat.le_mul_of_pos_left s_rem hs_g_pos
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
  set A : ℕ := q₀ ^ (2 * e₀)
  set B : ℕ := μ * (q₀ - 1) - 1
  set C : ℕ := 2 * (q₀ - 1) * g * s' * P.v ^ 2
  have hA_pos : 0 < A := pow_pos hq₀_pr.pos _
  have hB_pos : 0 < B := by
    have hmul : 2 ≤ μ * (q₀ - 1) :=
      (by decide : 2 ≤ 6 * 60).trans (Nat.mul_le_mul hμ6 (by omega))
    dsimp only [B]; omega
  have hA_lt_C : A < C := by omega
  set R_ub : ℕ := q₀ * B * (q₀ - 1) * g * s_rem * P.v
  have hR_pos : 0 < R_ub :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hq₀_pr.pos hB_pos) (by omega)) hg_pos) hs_rem_pos) P.hv_pos
  have hrad_le_R : radical (A * B * C) ≤ R_ub :=
    radical_le_of_prime_dvd_rwh hR_pos fun r hr hrdvd ↦ by
      dsimp only [A, C, R_ub] at hrdvd ⊢
      rcases hr.dvd_mul.mp hrdvd with hAB | hC
      · rcases hr.dvd_mul.mp hAB with hqpow | hBd
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hqpow) _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hBd _) _) _) _) _
      · rcases hr.dvd_mul.mp hC with h1 | hv2
        · rcases hr.dvd_mul.mp h1 with h2 | hs'd
          · rcases hr.dvd_mul.mp h2 with h3' | hgd
            · rcases hr.dvd_mul.mp h3' with h2d | hq1d
              · have h2q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans h2d h2q1) _) _) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right hq1d _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _) _
          · rw [hs'_fac] at hs'd
            rcases hr.dvd_mul.mp hs'd with hsgd | hsremd
            · have hgd : r ∣ g := Nat.dvd_of_mem_primeFactors
                (hsg_pf_sub (Nat.mem_primeFactors.mpr ⟨hr, hsgd, hs_g_pos.ne'⟩))
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsremd _) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have h2rad2 : 2 * (radical (A * B * C)) ^ 2 ≤ q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s_rem * C := by
    calc 2 * (radical (A * B * C)) ^ 2 ≤ 2 * R_ub ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_le_R 2)
      _ = q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s_rem * (2 * (q₀ - 1) * g * s_rem * P.v ^ 2) := by
          dsimp only [R_ub]; ring
      _ ≤ q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s_rem * C := by
          dsimp only [C]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_rem_le_s'))
  have hB_lt_μq : B < μ * q₀ := by
    have : μ * (q₀ - 1) < μ * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    dsimp only [B]; omega
  have h50B : 50 * B * K' ^ 2 < 51 * q₀ ^ 2 := by
    calc 50 * B * K' ^ 2 ≤ 50 * (μ * q₀) * K' ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hB_lt_μq.le)
      _ = (50 * μ * K' ^ 2) * q₀ := by ring
      _ < (51 * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h50 hq₀_pr.pos
      _ = 51 * q₀ ^ 2 := by ring
  have h100C : 100 * C < 101 * A := by
    have h9 : 9 ≤ K' ^ 2 := (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hK'_ge3 2)
    have hμ_lt_q : μ < q₀ := by
      have h50' : 50 * μ * K' ^ 2 < 51 * q₀ := h50
      have h51μ : 51 * μ < 51 * q₀ :=
        calc 51 * μ ≤ 50 * μ * 9 := by omega
          _ ≤ 50 * μ * K' ^ 2 := Nat.mul_le_mul_left _ h9
          _ < 51 * q₀ := h50'
      exact Nat.lt_of_mul_lt_mul_left h51μ
    have hB_lt_q2 : B < q₀ ^ 2 := by
      have h1 : μ * (q₀ - 1) < q₀ * q₀ := Nat.mul_lt_mul_of_lt_of_le' hμ_lt_q (by omega) (by omega)
      have h2 : B < μ * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) one_pos
      exact lt_trans h2 (by rwa [sq])
    have h100q2 : 100 * q₀ ^ 2 < A := by
      have h100 : 100 < q₀ ^ 2 := lt_of_lt_of_le (by decide : 100 < 61 ^ 2) (Nat.pow_le_pow_left hq61 2)
      calc 100 * q₀ ^ 2 < q₀ ^ 2 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right h100 (pow_pos hq₀_pr.pos 2)
        _ = q₀ ^ 4 := by ring
        _ ≤ A := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    calc 100 * C = 100 * A + 100 * B := by rw [← habc_s']; ring
      _ < 100 * A + A := Nat.add_lt_add_left
          (lt_trans (Nat.mul_lt_mul_of_pos_left hB_lt_q2 (by decide)) h100q2) _
      _ = 101 * A := by ring
  have h500k : 500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6) <
      500000 * (q₀ ^ (2 * e₀ + 9) * s_rem) := by
    have h1 : 500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6) ≤
        q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s_rem * (100 * C) := by
      calc 500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6)
            = 250000 * K' ^ 6 * (2 * (radical (A * B * C)) ^ 2) := by ring
        _ ≤ 250000 * K' ^ 6 * (q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s_rem * C) :=
            Nat.mul_le_mul_left _ h2rad2
        _ = q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s_rem * (100 * C) := by ring
    have h2 : q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s_rem * (100 * C) <
        q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s_rem * (101 * A) := by
      have hsq : (50 * B * K' ^ 2) ^ 2 < (51 * q₀ ^ 2) ^ 2 := Nat.pow_lt_pow_left h50B (by decide)
      have ha := Nat.mul_lt_mul_of_lt_of_le'
        (Nat.mul_lt_mul_of_pos_left hsq (pow_pos hq₀_pr.pos 2)) hpinch.le
        (mul_pos (mul_pos (by omega) hg_pos) (pow_pos (by omega) 2))
      exact Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_pos_right ha hs_rem_pos) h100C.le
        (mul_pos (by decide) (by omega))
    have h3' : q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s_rem * (101 * A) <
        500000 * (q₀ ^ (2 * e₀ + 9) * s_rem) := by
      have hpow : q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s_rem * (101 * A) =
          262701 * (q₀ ^ (2 * e₀ + 9) * s_rem) := by
        dsimp only [A]
        rw [show 2 * e₀ + 9 = 2 * e₀ + 2 + 4 + 3 by omega, pow_add, pow_add, pow_add]; ring
      rw [hpow]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 262701 < 500000)
        (mul_pos (pow_pos hq₀_pr.pos _) hs_rem_pos)
    exact lt_trans (lt_of_le_of_lt h1 h2) h3'
  have hrad_srem : (radical (A * B * C)) ^ 2 * K' ^ 6 < q₀ ^ (2 * e₀ + 9) * s_rem :=
    Nat.lt_of_mul_lt_mul_left h500k
  have hrad_dedup : (radical (A * B * C)) ^ 2 * K' < 2 * q₀ ^ (2 * e₀ + 9) := by
    refine Nat.lt_of_mul_lt_mul_right (a := K' ^ 5) ?_
    calc (radical (A * B * C)) ^ 2 * K' * K' ^ 5 = (radical (A * B * C)) ^ 2 * K' ^ 6 := by ring
      _ < q₀ ^ (2 * e₀ + 9) * s_rem := hrad_srem
      _ < q₀ ^ (2 * e₀ + 9) * (2 * K' ^ 5) := Nat.mul_lt_mul_of_pos_left hs_rem_lt (pow_pos hq₀_pr.pos _)
      _ = 2 * q₀ ^ (2 * e₀ + 9) * K' ^ 5 := by ring
  exact ⟨hK'_ge5, hq127, h5K2_lt, A, B, C, hA_pos, hB_pos, habc_s', habc_cop, hA_lt_C, hrad_dedup⟩

private theorem slice_ii_not3_a0_dedup_triple
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 1) (ha0 : ¬ (q₀ ∣ P.s * P.v ^ 2)) :
    let e₀ := P.m.factorization q₀
    let K' := nonGeneratorExcess P q₀
    2 ≤ e₀ ∧ 5 ≤ K' ∧ 7 ≤ q₀ ∧ K' < q₀ ∧
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
      q₀ ^ (2 * e₀ + 1) < C ∧ 5 * (radical (A * B * C)) ^ 2 * K' < 6 * q₀ ^ (2 * e₀ + 12) := by
  intro e₀ K'
  have hm_pos : 0 < P.m := m_pos_rwh P
  have hm_odd : Odd P.m := m_odd_rwh hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_rwh hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  obtain ⟨he2, s_g, s_rem, hs_g_pos, hs_rem_pos, hs₀_split, _, hsg_pf_sub, _, _, hs_rem_lt, _⟩ :=
    not_three_dvd_s_coprime_decomp hodd hperf P hα1 h3 hq₀ hp_dvd hq₀_mod3
  have hq₀_ndvd_s : ¬ (q₀ ∣ P.s) := fun hd ↦ ha0 (dvd_mul_of_dvd_left hd _)
  have hs_fac : P.s = s_g * s_rem := by
    have : (if q₀ ∣ P.s then P.s / q₀ else P.s) = P.s := by simp only [hq₀_ndvd_s, ↓reduceIte]
    rwa [this] at hs₀_split
  have hs_rem_le_s : s_rem ≤ P.s := by rw [hs_fac]; exact Nat.le_mul_of_pos_left s_rem hs_g_pos
  have hK'_ge3 : 3 ≤ K' :=
    (slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 he2).1
  have hK'_dvd_m : K' ∣ P.m := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
    exact dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [hK_eq, mul_comm]⟩ ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
  have hK'_ge5 : 5 ≤ K' := by
    have hK'_odd : Odd K' := odd_of_dvd_odd_rwh hm_odd hK'_dvd_m
    have h3_ndvd_K' : ¬ (3 ∣ K') := fun h3K ↦ h3 (by
      conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_trans h3K hK'_dvd_m) (by decide)) _)
    rcases hK'_odd with ⟨t, ht⟩
    have hne3 : K' ≠ 3 := fun h ↦ h3_ndvd_K' (h ▸ dvd_rfl)
    omega
  have hng := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
    (not_lt_of_ge htierC)
  have hK'_lt_q₀ : K' < q₀ := hng.1
  have hpinch : (q₀ - 1) * eulerGeneratorCofactor P q₀ * K' ^ 2 < q₀ ^ 3 := hng.2
  set g : ℕ := eulerGeneratorCofactor P q₀
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  set A : ℕ := g * (q₀ - 1) - 1
  set B : ℕ := q₀ ^ (2 * e₀ + 1)
  set C : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hA_ge1 : 1 ≤ A := hcof.2.2.2.2.2.2.2.2.1
  have hsum : A + B = C := hcof.2.2.2.2.2.2.2.2.2.1
  have hq₀_ndvd_g1 : ¬ (q₀ ∣ g + 1) := fun hd ↦ by
    have hp1 : q₀ ∣ P.p + 1 := hcof.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hd
    rw [p_add_one_eq_rwh P hα1, mul_assoc] at hp1
    have hcop2 : Nat.Coprime q₀ 2 := hq₀_pr.coprime_iff_not_dvd.mpr fun hd2 ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hq₀_pr Nat.prime_two).mp hd2; omega
    exact ha0 (hcop2.dvd_of_dvd_mul_left hp1)
  have hcop : Nat.Coprime A B := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqA ↦ ?_).symm.pow_right _
    have hsum_gq : A + (g + 1) = g * q₀ := by
      have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega)
      have h2 : g * (q₀ - 1) + g = g * q₀ := by zify [show 1 ≤ q₀ by omega]; ring
      dsimp only [A]; omega
    exact hq₀_ndvd_g1 ((Nat.dvd_add_right hqA).mp (hsum_gq ▸ dvd_mul_left q₀ g))
  have hB_pos : 0 < B := pow_pos hq₀_pr.pos _
  have hB_lt_C : B < C := by omega
  set R_ub : ℕ := q₀ * A * (q₀ - 1) * g * s_rem * P.v
  have hR_pos : 0 < R_ub :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hq₀_pr.pos hA_ge1) (by omega)) hg_pos) hs_rem_pos) P.hv_pos
  have hrad_le_R : radical (A * B * C) ≤ R_ub :=
    radical_le_of_prime_dvd_rwh hR_pos fun r hr hrdvd ↦ by
      dsimp only [B, C, R_ub] at hrdvd ⊢
      rcases hr.dvd_mul.mp hrdvd with hAB | hC
      · rcases hr.dvd_mul.mp hAB with hAd | hqpow
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hAd _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hqpow) _) _) _) _) _
      · rcases hr.dvd_mul.mp hC with h1 | hv2
        · rcases hr.dvd_mul.mp h1 with h2 | hsd
          · rcases hr.dvd_mul.mp h2 with h3' | hq1d
            · rcases hr.dvd_mul.mp h3' with h2d | hgd
              · have h2q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                  (dvd_mul_of_dvd_right (dvd_trans h2d h2q1) _) _) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right hq1d _) _) _) _
          · rw [hs_fac] at hsd
            rcases hr.dvd_mul.mp hsd with hsgd | hsremd
            · have hgd : r ∣ g := Nat.dvd_of_mem_primeFactors
                (hsg_pf_sub (Nat.mem_primeFactors.mpr ⟨hr, hsgd, hs_g_pos.ne'⟩))
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsremd _) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) _
  have h2rad2 : 2 * (radical (A * B * C)) ^ 2 ≤ q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * s_rem * C := by
    calc 2 * (radical (A * B * C)) ^ 2 ≤ 2 * R_ub ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_le_R 2)
      _ = q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * s_rem * (2 * g * (q₀ - 1) * s_rem * P.v ^ 2) := by
          dsimp only [R_ub]; ring
      _ ≤ q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * s_rem * C := by
          dsimp only [C]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_rem_le_s))
  have hA_lt_qg : A < (q₀ - 1) * g := by
    dsimp only [A]; rw [mul_comm (q₀ - 1) g]; exact Nat.sub_lt (Nat.mul_pos hg_pos (by omega)) (by decide)
  have h5C_lt : 5 * C < 6 * B := by
    have h9 : 9 * ((q₀ - 1) * g) < q₀ ^ 3 :=
      lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by nlinarith : 9 ≤ K' ^ 2)) hpinch
    have hq3_le_B : q₀ ^ 3 ≤ B := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    omega
  have h10 : 10 * ((radical (A * B * C)) ^ 2 * K' ^ 6) < 6 * q₀ ^ (2 * e₀ + 12) * s_rem := by
    have hcube : A ^ 2 * ((q₀ - 1) * g) * K' ^ 6 < q₀ ^ 9 := by
      calc A ^ 2 * ((q₀ - 1) * g) * K' ^ 6
            ≤ ((q₀ - 1) * g) ^ 2 * ((q₀ - 1) * g) * K' ^ 6 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA_lt_qg.le 2))
        _ = ((q₀ - 1) * g * K' ^ 2) ^ 3 := by ring
        _ < (q₀ ^ 3) ^ 3 := Nat.pow_lt_pow_left hpinch (by decide)
        _ = q₀ ^ 9 := by rw [← pow_mul]
    calc 10 * ((radical (A * B * C)) ^ 2 * K' ^ 6)
          = 5 * K' ^ 6 * (2 * (radical (A * B * C)) ^ 2) := by ring
      _ ≤ 5 * K' ^ 6 * (q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * s_rem * C) := Nat.mul_le_mul_left _ h2rad2
      _ = q₀ ^ 2 * (A ^ 2 * ((q₀ - 1) * g) * K' ^ 6) * s_rem * (5 * C) := by ring
      _ < q₀ ^ 2 * q₀ ^ 9 * s_rem * (6 * B) :=
          Nat.mul_lt_mul_of_lt_of_le' (Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hcube (pow_pos hq₀_pr.pos 2)) hs_rem_pos)
            h5C_lt.le (mul_pos (by decide) (by omega))
      _ = 6 * q₀ ^ (2 * e₀ + 12) * s_rem := by
          dsimp only [B]
          rw [show 2 * e₀ + 12 = (2 * e₀ + 1) + 2 + 9 by omega, pow_add, pow_add]; ring
  have h5_dedup : 5 * (radical (A * B * C)) ^ 2 * K' < 6 * q₀ ^ (2 * e₀ + 12) := by
    have h5s : 5 * (radical (A * B * C)) ^ 2 * K' ^ 6 < 3 * q₀ ^ (2 * e₀ + 12) * s_rem := by
      have : 2 * (5 * (radical (A * B * C)) ^ 2 * K' ^ 6) < 2 * (3 * q₀ ^ (2 * e₀ + 12) * s_rem) := by
        linarith
      omega
    refine Nat.lt_of_mul_lt_mul_right (a := K' ^ 5) ?_
    calc 5 * (radical (A * B * C)) ^ 2 * K' * K' ^ 5 = 5 * (radical (A * B * C)) ^ 2 * K' ^ 6 := by ring
      _ < 3 * q₀ ^ (2 * e₀ + 12) * s_rem := h5s
      _ < 3 * q₀ ^ (2 * e₀ + 12) * (2 * K' ^ 5) :=
          Nat.mul_lt_mul_of_pos_left hs_rem_lt (mul_pos (by decide) (pow_pos hq₀_pr.pos _))
      _ = 6 * q₀ ^ (2 * e₀ + 12) * K' ^ 5 := by ring
  exact ⟨he2, hK'_ge5, hq₀_ge7, hK'_lt_q₀, A, B, C, hA_ge1, hB_pos, hsum, hcop, hB_lt_C, h5_dedup⟩

/-- **[Block 3 — Theorem 3.2 (`3 ∤ n` Slice (ii) Total Finiteness under `EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K` alone (ZERO `TruncatedVojta`, ZERO `s`-bound, ZERO `g`-bound,
ZERO `Poly`!), powered by `s_g`-deduplication:
1. For ALL fixed `e₀ ≥ 5` (`a = 1`, `q₀ ∣ P.s * P.v ^ 2`): `∃ B, n ≤ B`;
2. For ALL fixed `e₀ ≥ 6` (`a = 0`, `¬ (q₀ ∣ P.s * P.v ^ 2)`): `∃ B, n ≤ B`. -/
theorem slice_ii_not3_total_finite_of_effective_abc_alone
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ (e₀ : ℕ), 5 ≤ e₀ →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          q₀ ∣ P.s * P.v ^ 2 → n ≤ B) ∧
    (∀ (e₀ : ℕ), 6 ≤ e₀ →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          ¬ (q₀ ∣ P.s * P.v ^ 2) → n ≤ B) := by
  constructor
  · -- Part 1: `a = 1`, `5 ≤ e₀`
    intro e₀ he5
    set ε : ℝ := 1 / (2 * (2 * (e₀ : ℝ) + 9))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨hK_pos, hK⟩ := hABC ε hε_pos
    set Q₀ : ℕ := max (Nat.floor ((K ε) ^ 4)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf h3 htierC P hα1 q₀ hq₀ he_eq hp_dvd ha1 ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he_eq]; exact hp_dvd
    obtain ⟨hK'_ge5, _, _, A, B, C, hA_pos, hB_pos, hsum, hcop, hC_gt, hrad_bd⟩ :=
      slice_ii_not3_a1_dedup_triple hodd hperf h3 htierC P hα1 hq₀ hp_dvd' ha1
    rw [he_eq] at hC_gt hrad_bd
    have hrad_sq_lt : (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 9) := by
      have h5 : 5 * (radical (A * B * C)) ^ 2 ≤ (radical (A * B * C)) ^ 2 * nonGeneratorExcess P q₀ := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hK'_ge5
      omega
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).one_le
    have habc : (q₀ : ℝ) ^ (2 * e₀) < K ε * (radical (A * B * C) : ℝ) ^ (1 + ε) :=
      lt_trans (by exact_mod_cast hC_gt) (hK A B C hA_pos hB_pos hsum hcop)
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hrad_r : ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 <
        (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9) * (1 + ε)) := by
      have hr2 : (radical (A * B * C) : ℝ) ^ 2 < (q₀ : ℝ) ^ (2 * e₀ + 9) := by exact_mod_cast hrad_sq_lt
      calc ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2
            = ((radical (A * B * C) : ℝ) ^ 2) ^ (1 + ε) := by
                rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
                  ← Real.rpow_natCast (radical _ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; ring
        _ < ((q₀ : ℝ) ^ (2 * e₀ + 9)) ^ (1 + ε) := Real.rpow_lt_rpow (by positivity) hr2 (by linarith)
        _ = (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9) * (1 + ε)) := by
              rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 9), ← Real.rpow_mul hq_pos.le]; push_cast; rfl
    have hq_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < (K ε) ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((2 * (e₀ : ℝ) + 9) * (1 + ε))).le
      have hexp_ge : (1 : ℝ) / 2 + (2 * (e₀ : ℝ) + 9) * (1 + ε) ≤ ((4 * e₀ : ℕ) : ℝ) := by
        have hmul : (2 * (e₀ : ℝ) + 9) * ε = 1 / 2 := by
          dsimp only [ε]; field_simp [show 2 * (e₀ : ℝ) + 9 ≠ 0 by positivity]
        have he5_r : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he5
        push_cast; linarith
      calc (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9) * (1 + ε))
            = (q₀ : ℝ) ^ ((1 : ℝ) / 2 + (2 * (e₀ : ℝ) + 9) * (1 + ε)) := (Real.rpow_add hq_pos _ _).symm
        _ ≤ (q₀ : ℝ) ^ ((4 * e₀ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge
        _ = ((q₀ : ℝ) ^ (2 * e₀)) ^ 2 := by rw [Real.rpow_natCast, ← pow_mul, show 2 * e₀ * 2 = 4 * e₀ by ring]
        _ < (K ε * (radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := hsq
        _ = (K ε) ^ 2 * ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := mul_pow _ _ 2
        _ < (K ε) ^ 2 * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9) * (1 + ε)) :=
            mul_lt_mul_of_pos_left hrad_r (pow_pos hK_pos 2)
    have hq_lt : (q₀ : ℝ) < (K ε) ^ 4 := by
      have h2 := pow_lt_pow_left₀ hq_half (Real.rpow_nonneg hq_pos.le _) (by decide : 2 ≠ 0)
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le,
        show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one, ← pow_mul] at h2
      exact h2
    have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le
  · -- Part 2: `a = 0`, `6 ≤ e₀`
    intro e₀ he6
    set ε : ℝ := 1 / (2 * (e₀ : ℝ) + 12)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨hK_pos, hK⟩ := hABC ε hε_pos
    set Q₀ : ℕ := max (Nat.floor ((K ε) ^ 2)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf h3 htierC P hα1 q₀ hq₀ he_eq hp_dvd ha0 ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he_eq]; exact hp_dvd
    have hq₀_mod3 : q₀ % 3 = 1 :=
      q0_mod3_eq1_of_not3_and_ge2_rwh hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
    obtain ⟨_, hK'_ge5, _, _, A, B, C, hA_pos, hB_pos, hsum, hcop, hC_gt, hrad_bd⟩ :=
      slice_ii_not3_a0_dedup_triple hodd hperf h3 htierC P hα1 hq₀ hp_dvd' hq₀_mod3 ha0
    rw [he_eq] at hC_gt hrad_bd
    have hrad_sq_lt : (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 12) := by
      have h25 : 25 * (radical (A * B * C)) ^ 2 ≤ 5 * (radical (A * B * C)) ^ 2 * nonGeneratorExcess P q₀ := by
        calc 25 * (radical (A * B * C)) ^ 2 = 5 * (radical (A * B * C)) ^ 2 * 5 := by ring
          _ ≤ 5 * (radical (A * B * C)) ^ 2 * nonGeneratorExcess P q₀ := Nat.mul_le_mul_left _ hK'_ge5
      omega
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).one_le
    have habc : (q₀ : ℝ) ^ (2 * e₀ + 1) < K ε * (radical (A * B * C) : ℝ) ^ (1 + ε) :=
      lt_trans (by exact_mod_cast hC_gt) (hK A B C hA_pos hB_pos hsum hcop)
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    have hrad_r : ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 <
        (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 12) * (1 + ε)) := by
      have hr2 : (radical (A * B * C) : ℝ) ^ 2 < (q₀ : ℝ) ^ (2 * e₀ + 12) := by exact_mod_cast hrad_sq_lt
      calc ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2
            = ((radical (A * B * C) : ℝ) ^ 2) ^ (1 + ε) := by
                rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
                  ← Real.rpow_natCast (radical _ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
                congr 1; ring
        _ < ((q₀ : ℝ) ^ (2 * e₀ + 12)) ^ (1 + ε) := Real.rpow_lt_rpow (by positivity) hr2 (by linarith)
        _ = (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 12) * (1 + ε)) := by
              rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 12), ← Real.rpow_mul hq_pos.le]; push_cast; rfl
    have hq_lt : (q₀ : ℝ) < (K ε) ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((2 * (e₀ : ℝ) + 12) * (1 + ε))).le
      have hexp_ge : 1 + (2 * (e₀ : ℝ) + 12) * (1 + ε) ≤ ((4 * e₀ + 2 : ℕ) : ℝ) := by
        have hmul : (2 * (e₀ : ℝ) + 12) * ε = 1 := by
          dsimp only [ε]; field_simp [show 2 * (e₀ : ℝ) + 12 ≠ 0 by positivity]
        have he6_r : (6 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he6
        push_cast; linarith
      calc (q₀ : ℝ) * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 12) * (1 + ε))
            = (q₀ : ℝ) ^ (1 + (2 * (e₀ : ℝ) + 12) * (1 + ε)) := by
                rw [Real.rpow_add hq_pos, Real.rpow_one]
        _ ≤ (q₀ : ℝ) ^ ((4 * e₀ + 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_ge
        _ = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 2 := by
              rw [Real.rpow_natCast, ← pow_mul, show (2 * e₀ + 1) * 2 = 4 * e₀ + 2 by ring]
        _ < (K ε * (radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := hsq
        _ = (K ε) ^ 2 * ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := mul_pow _ _ 2
        _ < (K ε) ^ 2 * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 12) * (1 + ε)) :=
            mul_lt_mul_of_pos_left hrad_r (pow_pos hK_pos 2)
    have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le

private theorem ochem_rao_K_prime_not3_lb_rwh
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    5 ^ (29 - P.m.factorization q₀) ≤ nonGeneratorExcess P q₀ := by
  have hm_pos : 0 < P.m := m_pos_rwh P
  have hm_odd : Odd P.m := m_odd_rwh hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hOR_lin : 2 * omega n + 55 ≤ bigOmega n := (hORu n hodd hperf).2.2
  have hω_n : omega n = 1 + omega P.m := by have := (omega_and_radical_eq_of_params n P).2.2.1; omega
  have hbmul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → bigOmega (a * b) = bigOmega a + bigOmega b := fun ha hb ↦ by
    unfold bigOmega; rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]
  have hbpr : ∀ {q : ℕ}, q.Prime → bigOmega q = 1 := fun {q} hq ↦ by
    unfold bigOmega
    rw [← pow_one q, hq.primeFactorsList_pow]; rfl
  have hbpow : ∀ {a k : ℕ}, a ≠ 0 → bigOmega (a ^ k) = k * bigOmega a := fun {a k} ha ↦ by
    induction k with
    | zero => simp only [pow_zero, bigOmega, Nat.primeFactorsList_one, List.length_nil, zero_mul]
    | succ k ih => rw [pow_succ, hbmul (pow_ne_zero k ha) ha, ih]; ring
  have hbrad : bigOmega (radical P.m) = omega P.m := by
    have hprod : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime) → bigOmega (∏ r ∈ S, r) = S.card := by
      intro S; classical
      induction S using Finset.induction with
      | empty => intro _; simp only [Finset.prod_empty, Finset.card_empty, bigOmega,
          Nat.primeFactorsList_one, List.length_nil]
      | @insert a s has ih =>
        intro hS
        have ha := hS a (Finset.mem_insert_self a s)
        have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
        rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
          hbmul ha.ne_zero (Finset.prod_pos fun r hr ↦ (hs r hr).pos).ne', hbpr ha, ih hs, add_comm]
    exact hprod P.m.primeFactors fun r hr ↦ Nat.prime_of_mem_primeFactors hr
  have hΩ_n : bigOmega n = 1 + 2 * bigOmega P.m := by
    conv_lhs => rw [n_eq_alpha_one_rwh P hα1]
    rw [hbmul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), hbpr P.hp_prime, hbpow hm_pos.ne']
  have hΩ_m : bigOmega P.m = bigOmega K + omega P.m := by
    conv_lhs => rw [← hKm]; rw [hbmul hK_pos.ne' hrad_pos.ne', hbrad]
  have hK_eq : K = q₀ ^ (P.m.factorization q₀ - 1) * nonGeneratorExcess P q₀ :=
    (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
  set K' : ℕ := nonGeneratorExcess P q₀
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  have hΩ_K' : 29 - P.m.factorization q₀ ≤ bigOmega K' := by
    have h1 : bigOmega K = (P.m.factorization q₀ - 1) + bigOmega K' := by
      rw [hK_eq, hbmul (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne', hbpow hq₀_pr.ne_zero, hbpr hq₀_pr, mul_one]
    have he1 : 1 ≤ P.m.factorization q₀ :=
      (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
    omega
  have hK'_dvd_m : K' ∣ P.m :=
    dvd_trans ⟨q₀ ^ (P.m.factorization q₀ - 1), by rw [hK_eq, mul_comm]⟩ ⟨radical P.m, hKm.symm⟩
  have hlist : ∀ L : List ℕ, (∀ r ∈ L, 5 ≤ r) → 5 ^ L.length ≤ L.prod := fun L ↦ by
    induction L with
    | nil => intro _; simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
    | cons a t ih =>
      intro h; simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a List.mem_cons_self) (ih fun r hr ↦ h r (List.mem_cons_of_mem a hr))
  refine le_trans (Nat.pow_le_pow_right (by decide) hΩ_K') ?_
  unfold bigOmega; conv_rhs => rw [← Nat.prod_primeFactorsList hK'_pos.ne']
  refine hlist K'.primeFactorsList fun r hr ↦ ?_
  have hr_pr := Nat.prime_of_mem_primeFactorsList hr
  have hr_dvd_m : r ∣ P.m := dvd_trans (Nat.dvd_of_mem_primeFactorsList hr) hK'_dvd_m
  have hr_odd : Odd r := odd_of_dvd_odd_rwh hm_odd hr_dvd_m
  have hr_ne3 : r ≠ 3 := fun h3r ↦ h3 (by
    conv_rhs => rw [n_eq_alpha_one_rwh P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow (h3r ▸ hr_dvd_m) (by decide)) _)
  rcases hr_odd with ⟨t, ht⟩; have := hr_pr.two_le; omega

private theorem rpow_25_24_pow48_rwh (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 + (1 / 24 : ℝ))) ^ (48 : ℕ) = (x ^ 2) ^ 25 := by
  rw [← Real.rpow_natCast (x ^ _) 48, ← Real.rpow_mul hx,
    show (1 + (1 / 24 : ℝ)) * (48 : ℕ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]

private theorem pow_ten_488_lt_five_pow_rwh {m : ℕ} (hm : 715 ≤ m) :
    (10 : ℝ) ^ 488 < (5 : ℝ) ^ m := by
  have h13 : (10 : ℝ) ^ 9 < (5 : ℝ) ^ 13 := by norm_num
  calc (10 : ℝ) ^ 488 < (10 : ℝ) ^ 495 :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by decide)
    _ = ((10 : ℝ) ^ 9) ^ 55 := by rw [← pow_mul]
    _ < ((5 : ℝ) ^ 13) ^ 55 := pow_lt_pow_left₀ h13 (by positivity) (by decide)
    _ = (5 : ℝ) ^ 715 := by rw [← pow_mul]
    _ ≤ (5 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

/-- **[Block 3 — Theorem 3.3 (`3 ∤ n` Slice (ii) Direct `→ False` for ALL UNBOUNDED `e₀`)]**:
Under `OchemRaoUpdatedLowerBoundStmt` + `EffectiveABCConjectureStmt K` with `K (1/24) ≤ 10 ^ 10`,
with ZERO `s`-bound, ZERO `g`-bound, ZERO `Poly`, and **UNBOUNDED `e₀`**:
1. `a = 1` (`q₀ ∣ P.s * P.v ^ 2`) and `5 ≤ e₀` → `False`;
2. `a = 0` (`¬ (q₀ ∣ P.s * P.v ^ 2)`) and `6 ≤ e₀` → `False`! -/
theorem slice_ii_not3_direct_false_of_effective_abc_and_ochem_rao
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hK10 : K (1 / 24) ≤ (10 : ℝ) ^ 10)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    ((q₀ ∣ P.s * P.v ^ 2 ∧ 5 ≤ P.m.factorization q₀) → False) ∧
    ((¬ (q₀ ∣ P.s * P.v ^ 2) ∧ 6 ≤ P.m.factorization q₀) → False) := by
  set e₀ : ℕ := P.m.factorization q₀
  set K' : ℕ := nonGeneratorExcess P q₀
  have hK'_or : 5 ^ (29 - e₀) ≤ K' :=
    ochem_rao_K_prime_not3_lb_rwh hORu hodd hperf h3 P hα1 hq₀ hp_dvd
  obtain ⟨hK_pos, hK⟩ := hABC (1 / 24 : ℝ) (by norm_num)
  have hK48 : K (1 / 24) ^ 48 ≤ (10 : ℝ) ^ 480 := by
    calc K (1 / 24) ^ 48 ≤ ((10 : ℝ) ^ 10) ^ 48 := pow_le_pow_left₀ hK_pos.le hK10 48
      _ = (10 : ℝ) ^ 480 := by rw [← pow_mul]
  constructor
  · -- Part 1: `a = 1`, UNBOUNDED `5 ≤ e₀`
    rintro ⟨ha1, he5⟩
    obtain ⟨hK'_ge5, hq127, h5K2_lt, A, B, C, hA_pos, hB_pos, hsum, hcop, hC_gt, hrad_bd⟩ :=
      slice_ii_not3_a1_dedup_triple hodd hperf h3 htierC P hα1 hq₀ hp_dvd ha1
    have hK'2_lt_q₀ : K' ^ 2 < q₀ := by
      have h5K : 5 * K' ^ 2 < q₀ := h5K2_lt; omega
    have hrad_r : (radical (A * B * C) : ℝ) ^ 2 * (K' : ℝ) < 2 * (q₀ : ℝ) ^ (2 * e₀ + 9) := by
      exact_mod_cast hrad_bd
    have habc : (q₀ : ℝ) ^ (2 * e₀) < K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ)) :=
      lt_trans (by exact_mod_cast hC_gt) (hK A B C hA_pos hB_pos hsum hcop)
    have h48 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
    have h2_25 : (2 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 8 := by norm_num
    have hpinch : (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 < (10 : ℝ) ^ 488 := by
      refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ (50 * e₀ + 225)) ?_ (by positivity)
      have hrad25 : ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25 <
          (2 : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 225) := by
        calc ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25
              = ((radical (A * B * C) : ℝ) ^ 2 * (K' : ℝ)) ^ 25 := by ring
          _ < (2 * (q₀ : ℝ) ^ (2 * e₀ + 9)) ^ 25 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
          _ = (2 : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 225) := by
                rw [mul_pow, ← pow_mul, show (2 * e₀ + 9) * 25 = 50 * e₀ + 225 by ring]
      calc ((q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25) * (q₀ : ℝ) ^ (50 * e₀ + 225)
            = ((q₀ : ℝ) ^ (2 * e₀)) ^ 48 * (K' : ℝ) ^ 25 := by
                rw [mul_right_comm, ← pow_add, ← pow_mul,
                  show (46 * e₀ - 225) + (50 * e₀ + 225) = 2 * e₀ * 48 by omega]
        _ < (K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ 48 * (K' : ℝ) ^ 25 :=
            mul_lt_mul_of_pos_right h48 (by positivity)
        _ = K (1 / 24) ^ 48 * (((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25) := by
            rw [mul_pow, rpow_25_24_pow48_rwh _ (Nat.cast_nonneg _)]; ring
        _ < (10 : ℝ) ^ 480 * ((2 : ℝ) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 225)) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK48 (by positivity))
              (mul_lt_mul_of_pos_left hrad25 (by positivity))
        _ ≤ (10 : ℝ) ^ 488 * (q₀ : ℝ) ^ (50 * e₀ + 225) := by
            rw [← mul_assoc, show (10 : ℝ) ^ 488 = (10 : ℝ) ^ 480 * (10 : ℝ) ^ 8 by rw [← pow_add]]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_25 (by positivity)) (by positivity)
    by_cases hle27 : e₀ ≤ 27
    · have hquad : 715 ≤ (92 * e₀ - 425) * (29 - e₀) := by
        zify [show 5 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 425 ≤ 92 * e₀ by omega,
          show e₀ ≤ 29 by omega]
        nlinarith
      have hLHS_ge : (10 : ℝ) ^ 488 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 := by
        have hK'_r : (5 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
        have hK'2_r : (K' : ℝ) ^ 2 ≤ (q₀ : ℝ) := by exact_mod_cast hK'2_lt_q₀.le
        calc (10 : ℝ) ^ 488 < (5 : ℝ) ^ ((92 * e₀ - 425) * (29 - e₀)) :=
              pow_ten_488_lt_five_pow_rwh hquad
          _ = ((5 : ℝ) ^ (29 - e₀)) ^ (92 * e₀ - 425) := by rw [← pow_mul, mul_comm]
          _ ≤ (K' : ℝ) ^ (92 * e₀ - 425) := pow_le_pow_left₀ (by positivity) hK'_r _
          _ = ((K' : ℝ) ^ 2) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 := by
              rw [← pow_mul, ← pow_add, show 92 * e₀ - 425 = 2 * (46 * e₀ - 225) + 25 by omega]
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'2_r _) (by positivity)
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · have hLHS_ge : (10 : ℝ) ^ 488 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 := by
        have hq100 : (10 : ℝ) ^ 2 < (q₀ : ℝ) := by
          have : (127 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq127
          linarith
        have hK'1 : (1 : ℝ) ≤ (K' : ℝ) ^ 25 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K'))
        calc (10 : ℝ) ^ 488 = ((10 : ℝ) ^ 2) ^ 244 := by rw [← pow_mul]
          _ < (q₀ : ℝ) ^ 244 := pow_lt_pow_left₀ hq100 (by positivity) (by decide)
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q₀)) (by omega)
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 25 := le_mul_of_one_le_right (by positivity) hK'1
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
  · -- Part 2: `a = 0`, UNBOUNDED `6 ≤ e₀`
    rintro ⟨ha0, he6⟩
    have hq₀_mod3 : q₀ % 3 = 1 :=
      q0_mod3_eq1_of_not3_and_ge2_rwh hodd hperf h3 htierC P hα1 hq₀ hp_dvd (by omega)
    obtain ⟨_, hK'_ge5, hq7, hK'_lt_q₀, A, B, C, hA_pos, hB_pos, hsum, hcop, hC_gt, hrad_bd⟩ :=
      slice_ii_not3_a0_dedup_triple hodd hperf h3 htierC P hα1 hq₀ hp_dvd hq₀_mod3 ha0
    have hrad_r : (radical (A * B * C) : ℝ) ^ 2 * (K' : ℝ) < (6 / 5 : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 12) := by
      have hc : (5 : ℝ) * (radical (A * B * C) : ℝ) ^ 2 * (K' : ℝ) < 6 * (q₀ : ℝ) ^ (2 * e₀ + 12) := by
        exact_mod_cast hrad_bd
      linarith
    have habc : (q₀ : ℝ) ^ (2 * e₀ + 1) < K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ)) :=
      lt_trans (by exact_mod_cast hC_gt) (hK A B C hA_pos hB_pos hsum hcop)
    have h48 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
    have h65_25 : ((6 / 5 : ℝ)) ^ 25 ≤ (10 : ℝ) ^ 2 := by norm_num
    have hpinch : (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 < (10 : ℝ) ^ 482 := by
      refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ (50 * e₀ + 300)) ?_ (by positivity)
      have hrad25 : ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25 <
          ((6 / 5 : ℝ)) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 300) := by
        calc ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25
              = ((radical (A * B * C) : ℝ) ^ 2 * (K' : ℝ)) ^ 25 := by ring
          _ < ((6 / 5 : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 12)) ^ 25 :=
              pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
          _ = ((6 / 5 : ℝ)) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 300) := by
              rw [mul_pow, ← pow_mul, show (2 * e₀ + 12) * 25 = 50 * e₀ + 300 by ring]
      calc ((q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25) * (q₀ : ℝ) ^ (50 * e₀ + 300)
            = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 48 * (K' : ℝ) ^ 25 := by
                rw [mul_right_comm, ← pow_add, ← pow_mul,
                  show (46 * e₀ - 252) + (50 * e₀ + 300) = (2 * e₀ + 1) * 48 by omega]
        _ < (K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ 48 * (K' : ℝ) ^ 25 :=
            mul_lt_mul_of_pos_right h48 (by positivity)
        _ = K (1 / 24) ^ 48 * (((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 25) := by
            rw [mul_pow, rpow_25_24_pow48_rwh _ (Nat.cast_nonneg _)]; ring
        _ < (10 : ℝ) ^ 480 * (((6 / 5 : ℝ)) ^ 25 * (q₀ : ℝ) ^ (50 * e₀ + 300)) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK48 (by positivity))
              (mul_lt_mul_of_pos_left hrad25 (by positivity))
        _ ≤ (10 : ℝ) ^ 482 * (q₀ : ℝ) ^ (50 * e₀ + 300) := by
            rw [← mul_assoc, show (10 : ℝ) ^ 482 = (10 : ℝ) ^ 480 * (10 : ℝ) ^ 2 by rw [← pow_add]]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h65_25 (by positivity)) (by positivity)
    by_cases hle27 : e₀ ≤ 27
    · have hquad : 715 ≤ (46 * e₀ - 227) * (29 - e₀) := by
        zify [show 6 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 227 ≤ 46 * e₀ by omega,
          show e₀ ≤ 29 by omega]
        nlinarith
      have hLHS_ge : (10 : ℝ) ^ 482 < (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 := by
        have hK'_r : (5 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
        have hK'q_r : (K' : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hK'_lt_q₀.le
        calc (10 : ℝ) ^ 482 < (10 : ℝ) ^ 488 := pow_lt_pow_right₀ (by norm_num) (by decide)
          _ < (5 : ℝ) ^ ((46 * e₀ - 227) * (29 - e₀)) := pow_ten_488_lt_five_pow_rwh hquad
          _ = ((5 : ℝ) ^ (29 - e₀)) ^ (46 * e₀ - 227) := by rw [← pow_mul, mul_comm]
          _ ≤ (K' : ℝ) ^ (46 * e₀ - 227) := pow_le_pow_left₀ (by positivity) hK'_r _
          _ = (K' : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 := by
              rw [← pow_add, show (46 * e₀ - 252) + 25 = 46 * e₀ - 227 by omega]
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'q_r _) (by positivity)
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · have hLHS_ge : (10 : ℝ) ^ 482 < (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 := by
        have h7_r : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq7
        have hK'1 : (1 : ℝ) ≤ (K' : ℝ) ^ 25 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K'))
        calc (10 : ℝ) ^ 482 < ((7 : ℝ) ^ 2) ^ 482 :=
              pow_lt_pow_left₀ (by norm_num : (10 : ℝ) < (7 : ℝ) ^ 2) (by positivity) (by decide)
          _ = (7 : ℝ) ^ 964 := by rw [← pow_mul]
          _ ≤ (7 : ℝ) ^ (46 * e₀ - 252) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) := pow_le_pow_left₀ (by positivity) h7_r _
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 25 := le_mul_of_one_le_right (by positivity) hK'1
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)

/-! ### Block 4 — `3 ∣ n` Slice (ii) `+4` Jump, Unconditional Slice (i) `2 rad² < 27 n`, & Slice (iii) Case 1b `1/2 + δ` -/

private theorem rpow_le_to_base_bound_rwh {q M δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (h : q ^ δ ≤ M) : q ≤ M ^ (1 / δ) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) h (div_nonneg zero_le_one hδ.le)
  rwa [← Real.rpow_mul hq.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1

/-- **[Block 4 — Theorem 4.1 (`3 ∣ n` Allowed Slice (ii) `+4` Jump & Powerful `e₀ = 2` Closure)]**:
Under `TruncatedVojtaSigmaSurfaceStmt` (with `3 ∣ n` allowed, unbounded `μ` and unbounded `g`):
1. `a = 1`, ALL `e₀ ≥ 3` (first `e₀ = 3` closure!), `s' ≤ q₀ ^ θ` (`θ < 2 * e₀ - 5`) → finite;
2. `a = 0`, ALL `e₀ ≥ 3`, `P.s ≤ q₀ ^ θ` (`θ < 2 * e₀ - 4`) → finite;
3. `e₀ = 2`, `IsPowerful g`, `θ < 2`, `(a = 0 ∧ P.s ≤ q₀ ^ θ) ∨ (a = 1 ∧ s' ≤ q₀ ^ (θ - 1))` → finite. -/
theorem tier_C_slice_ii_unbounded_g_hirzebruch_vojta_crush
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    (∀ (e₀ : ℕ), 3 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 5 →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          q₀ ∣ P.s * P.v ^ 2 → ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B) ∧
    (∀ (e₀ : ℕ), 3 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 4 →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          ¬ (q₀ ∣ P.s * P.v ^ 2) → (P.s : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B) ∧
    (∀ (θ : ℝ), θ < 2 →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) →
          IsPowerful (eulerGeneratorCofactor P q₀) →
          ((¬ (q₀ ∣ P.s * P.v ^ 2) ∧ (P.s : ℝ) ≤ (q₀ : ℝ) ^ θ) ∨
           (q₀ ∣ P.s * P.v ^ 2 ∧ ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ (θ - 1))) →
          n ≤ B) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `a = 1`, `3 ≤ e₀`, `θ < 2 * e₀ - 5`
    intro e₀ he3 θ hθ
    set δ : ℝ := (2 * (e₀ : ℝ) - 5 - θ) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨C, hC, hM⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ (by omega) (by linarith : 0 < δ / 2)
    set Q₀ : ℕ := max (Nat.floor ((16 * C ^ 2) ^ (1 / δ))) 1
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ he_eq hp_dvd ha1 hs'_bd ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he_eq]; exact hp_dvd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨s', _, hs_eq, _, _, _, _⟩⟩, _, _, _⟩ :=
      slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1
    have hs_div : P.s / q₀ = s' := by rw [hs_eq, Nat.mul_div_cancel_left _ hq₀_pr.pos]
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hg_eq : g = σ 1 (q₀ ^ (2 * e₀)) / P.p := by unfold g eulerGeneratorCofactor; rw [he_eq]
    have hg_pos_nat : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
    have hradg_le : (radical g : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hg_pos_nat (radical_dvd_self hg_pos_nat.ne').1
    have hpinch : (q₀ - 1) * g * (nonGeneratorExcess P q₀) ^ 2 < q₀ ^ 3 :=
      ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.2.2.1
        (not_lt_of_ge htierC)).2
    have hK'_pos : 1 ≤ nonGeneratorExcess P q₀ := by
      have := (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.1; omega
    have hg_lt_2q2 : g < 2 * q₀ ^ 2 := by
      have hq2 := hq₀_pr.two_le
      refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
      calc (q₀ - 1) * g ≤ (q₀ - 1) * g * (nonGeneratorExcess P q₀) ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hK'_pos 2)
        _ < q₀ ^ 3 := hpinch
        _ = q₀ * q₀ ^ 2 := by ring
        _ ≤ ((q₀ - 1) * 2) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
    have hs_le_r : (P.s : ℝ) ≤ (q₀ : ℝ) * (q₀ : ℝ) ^ θ := by
      rw [hs_eq, Nat.cast_mul, ← hs_div]
      exact mul_le_mul_of_nonneg_left hs'_bd hq_pos.le
    have hmaster := (hM n P q₀ hα1 hq₀ he_eq hp_dvd).2.2
    rw [← hg_eq] at hmaster
    have hq_δ : (q₀ : ℝ) ^ δ ≤ 16 * C ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (Real.rpow_pos_of_pos hq_pos (3 + θ)) hg_pos)
      have hL : (q₀ : ℝ) ^ δ * ((q₀ : ℝ) ^ (3 + θ) * (g : ℝ)) =
          (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * (δ / 2)) * (g : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hq_pos]; congr 2; dsimp only [δ]; ring
      have hR : (q₀ : ℝ) ^ 2 * ((q₀ : ℝ) * (q₀ : ℝ) ^ θ) = (q₀ : ℝ) ^ (3 + θ) := by
        rw [show (3 : ℝ) + θ = (2 : ℕ) + (1 + θ) by push_cast; ring,
          Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_add hq_pos, Real.rpow_one]
      rw [hL]
      calc (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * (δ / 2)) * (g : ℝ)
            ≤ 8 * C ^ 2 * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmaster
        _ ≤ 8 * C ^ 2 * (g : ℝ) ^ 2 * ((q₀ : ℝ) * (q₀ : ℝ) ^ θ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hradg_le 2) (by positivity))
              hs_le_r (Nat.cast_nonneg _) (by positivity)
        _ = 8 * C ^ 2 * (g : ℝ) * ((q₀ : ℝ) * (q₀ : ℝ) ^ θ) * (g : ℝ) := by ring
        _ ≤ 8 * C ^ 2 * (2 * (q₀ : ℝ) ^ 2) * ((q₀ : ℝ) * (q₀ : ℝ) ^ θ) * (g : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hg_lt_2q2.le) (by positivity)) (by positivity)) hg_pos.le
        _ = 16 * C ^ 2 * ((q₀ : ℝ) ^ (3 + θ) * (g : ℝ)) := by rw [← hR]; ring
    have hq₀_le : q₀ ≤ Q₀ :=
      le_trans (Nat.le_floor (rpow_le_to_base_bound_rwh hq_pos hδ hq_δ)) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le
  · -- Part 2: `a = 0`, `3 ≤ e₀`, `θ < 2 * e₀ - 4`
    intro e₀ he3 θ hθ
    set δ : ℝ := (2 * (e₀ : ℝ) - 4 - θ) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨C, hC, hM⟩ := hirzebruch_vojta_opn_master_ineq hTV e₀ (by omega) (by linarith : 0 < δ / 2)
    set Q₀ : ℕ := max (Nat.floor ((16 * C ^ 2) ^ (1 / δ))) 1
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ he_eq hp_dvd _ hs_bd ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he_eq]; exact hp_dvd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hg_eq : g = σ 1 (q₀ ^ (2 * e₀)) / P.p := by unfold g eulerGeneratorCofactor; rw [he_eq]
    have hg_pos_nat : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
    have hradg_le : (radical g : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hg_pos_nat (radical_dvd_self hg_pos_nat.ne').1
    have hpinch : (q₀ - 1) * g * (nonGeneratorExcess P q₀) ^ 2 < q₀ ^ 3 :=
      ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.2.2.1
        (not_lt_of_ge htierC)).2
    have hK'_pos : 1 ≤ nonGeneratorExcess P q₀ := by
      have hm_pos := m_pos_rwh P
      obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
      have hK_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
      have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.1
      rcases Nat.eq_zero_or_pos (nonGeneratorExcess P q₀) with h0 | hp
      · rw [h0, mul_zero] at hK_eq; omega
      · exact hp
    have hg_lt_2q2 : g < 2 * q₀ ^ 2 := by
      have hq2 := hq₀_pr.two_le
      refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
      calc (q₀ - 1) * g ≤ (q₀ - 1) * g * (nonGeneratorExcess P q₀) ^ 2 :=
            Nat.le_mul_of_pos_right _ (pow_pos hK'_pos 2)
        _ < q₀ ^ 3 := hpinch
        _ = q₀ * q₀ ^ 2 := by ring
        _ ≤ ((q₀ - 1) * 2) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
    have hmaster := (hM n P q₀ hα1 hq₀ he_eq hp_dvd).2.2
    rw [← hg_eq] at hmaster
    have hq_δ : (q₀ : ℝ) ^ δ ≤ 16 * C ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (mul_pos (Real.rpow_pos_of_pos hq_pos (2 + θ)) hg_pos)
      have hL : (q₀ : ℝ) ^ δ * ((q₀ : ℝ) ^ (2 + θ) * (g : ℝ)) =
          (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * (δ / 2)) * (g : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hq_pos]; congr 2; dsimp only [δ]; ring
      have hR : (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ θ = (q₀ : ℝ) ^ (2 + θ) := by
        rw [Real.rpow_add hq_pos, Real.rpow_two]
      rw [hL]
      calc (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * (δ / 2)) * (g : ℝ)
            ≤ 8 * C ^ 2 * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmaster
        _ ≤ 8 * C ^ 2 * (g : ℝ) ^ 2 * (q₀ : ℝ) ^ θ :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hradg_le 2) (by positivity))
              hs_bd (Nat.cast_nonneg _) (by positivity)
        _ = 8 * C ^ 2 * (g : ℝ) * (q₀ : ℝ) ^ θ * (g : ℝ) := by ring
        _ ≤ 8 * C ^ 2 * (2 * (q₀ : ℝ) ^ 2) * (q₀ : ℝ) ^ θ * (g : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by exact_mod_cast hg_lt_2q2.le) (by positivity)) (by positivity)) hg_pos.le
        _ = 16 * C ^ 2 * ((q₀ : ℝ) ^ (2 + θ) * (g : ℝ)) := by rw [← hR]; ring
    have hq₀_le : q₀ ≤ Q₀ :=
      le_trans (Nat.le_floor (rpow_le_to_base_bound_rwh hq_pos hδ hq_δ)) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le
  · -- Part 3: `e₀ = 2`, `IsPowerful g`, `θ < 2`
    intro θ hθ
    set δ : ℝ := (2 - θ) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨C, hC, hM⟩ := hirzebruch_vojta_opn_master_ineq hTV 2 le_rfl (by linarith : 0 < δ / 2)
    set Q₀ : ℕ := max (Nat.floor ((8 * C ^ 2) ^ (1 / δ))) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 2 + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ he_eq hp_dvd hpow hbranch ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he_eq]; exact hp_dvd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hg_eq : g = σ 1 (q₀ ^ 4) / P.p := by unfold g eulerGeneratorCofactor; rw [he_eq]
    have hg_pos_nat : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
    have hs_le_θ : (P.s : ℝ) ≤ (q₀ : ℝ) ^ θ := by
      rcases hbranch with ⟨_, hs⟩ | ⟨ha1, hs'⟩
      · exact hs
      · obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          ⟨s', _, hs_eq, _, _, _, _⟩⟩, _, _, _⟩ :=
          slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1
        have hs_div : P.s / q₀ = s' := by rw [hs_eq, Nat.mul_div_cancel_left _ hq₀_pr.pos]
        rw [hs_eq, Nat.cast_mul, ← hs_div]
        calc (q₀ : ℝ) * ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) * (q₀ : ℝ) ^ (θ - 1) :=
              mul_le_mul_of_nonneg_left hs' hq_pos.le
          _ = (q₀ : ℝ) ^ θ := by
              rw [show (q₀ : ℝ) * (q₀ : ℝ) ^ (θ - 1) = (q₀ : ℝ) ^ (1 : ℝ) * (q₀ : ℝ) ^ (θ - 1) by
                rw [Real.rpow_one], ← Real.rpow_add hq_pos, add_sub_cancel]
    have hmaster := (hM n P q₀ hα1 hq₀ he_eq hp_dvd).2.2
    rw [← hg_eq] at hmaster
    have hcancel : (q₀ : ℝ) ^ ((2 * (2 : ℕ) : ℝ) - 2 - 2 * (δ / 2)) ≤ 8 * C ^ 2 * (P.s : ℝ) :=
      radical_sq_dvd_imp_cancel (Real.rpow_nonneg hq_pos.le _) hg_pos_nat hpow
        (by linarith : (q₀ : ℝ) ^ ((2 * (2 : ℕ) : ℝ) - 2 - 2 * (δ / 2)) * (g : ℝ) ≤
          (8 * C ^ 2 * (P.s : ℝ)) * (radical g : ℝ) ^ 2)
    have hq_δ : (q₀ : ℝ) ^ δ ≤ 8 * C ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos θ)
      have hL : (q₀ : ℝ) ^ δ * (q₀ : ℝ) ^ θ = (q₀ : ℝ) ^ ((2 * (2 : ℕ) : ℝ) - 2 - 2 * (δ / 2)) := by
        rw [← Real.rpow_add hq_pos]; congr 1; dsimp only [δ]; push_cast; ring
      rw [hL]
      exact hcancel.trans (mul_le_mul_of_nonneg_left hs_le_θ (by positivity))
    have hq₀_le : q₀ ≤ Q₀ :=
      le_trans (Nat.le_floor (rpow_le_to_base_bound_rwh hq_pos hδ hq_δ)) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le

/-- **[Block 4 — Theorem 4.2 (Unconditional Slice (i) `2 rad² < 27 n` & Slice (iii) Case 1b `1/2 + δ`)]**:
1. **Slice (i) (`q₀ = 3`)**: 100% UNCONDITIONAL `2 * (radical n) ^ 2 < 27 * n` (even without assuming
   Tier C!);
2. **Slice (iii) Case 1b (`q₀ % 3 = 2, e_r = 2, q₀ ^ 2 ∣ σ 1 (r ^ 4)`)**: ZERO-`Poly`
   `(radical n : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 + δ)` under `EffectiveABCConjectureStmt K_abc` alone! -/
theorem tier_C_slice_i_unconditional_sqrt_and_slice_iii_case1b_half_plus_delta :
    (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → 3 ∈ P.m.primeFactors →
      P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
      2 * (radical n) ^ 2 < 27 * n) ∧
    (∀ (K_abc : ℝ → ℝ), EffectiveABCConjectureStmt K_abc → ∀ (δ : ℝ), 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → ∀ (q₀ r : ℕ), q₀ ∈ P.m.primeFactors →
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
          r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) := by
  constructor
  · -- Part 1: Unconditional Slice (i) `2 * (radical n)^2 < 27 * n`
    intro n hodd hperf P hα1 h3m hp_dvd
    by_cases htierC : n ≤ (radical n) ^ 2
    · have h1r : IsOneRestrained n :=
        (tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd).1
      have hfac3 : n.factorization 3 = 2 * P.m.factorization 3 := by
        have hm_pos := m_pos_rwh P
        conv_lhs => rw [n_eq_alpha_one_rwh P hα1]
        rw [Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul, P.hp_prime.factorization,
          Finsupp.single_eq_of_ne (by have := P.hp4; omega : 3 ≠ P.p), zero_add]
      exact (one_restrained_q0_three_tier_C_failure_repunit_anatomy hodd hperf h1r P
        (hfac3.symm ▸ hp_dvd) htierC).2.2.2.2.2.2.2
    · have := hperf.2; omega
  · -- Part 2: Zero-`Poly` Slice (iii) Case 1b `rad(n) ≤ C * n ^ (1 / 2 + δ)` under `EffectiveABC`
    intro K_abc hABC δ hδ
    set ε : ℝ := (2 / 5 : ℝ) * δ
    have hε : 0 < ε := by positivity
    have hK0_pos : 0 < K_abc ε := (hABC ε hε).1
    set C : ℝ := max 1 (2 * K_abc ε)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun n hodd hperf P hα1 q₀ r hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd ↦ ?_⟩
    have hn_pos_nat : 0 < n := hperf.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
    by_cases htierC : n ≤ (radical n) ^ 2
    · obtain ⟨he1, _, _, _, hK_lt_q₀, _, _, _, _, _, _⟩ :=
        slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
      obtain ⟨_, hr_dvd_K, hK1_ge3, hcase1b⟩ :=
        slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
      have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
      have hm_pos := m_pos_rwh P
      obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
      set K : ℕ := P.m / radical P.m
      have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
      have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
      have hr_lt_K : r < K := by
        have hfac := Nat.mul_div_cancel' hr_dvd_K
        calc r = r * 1 := (mul_one r).symm
          _ < r * (K / r) := Nat.mul_lt_mul_of_pos_left (by omega) hr_pr.pos
          _ = K := hfac
      have hr_lt_q₀ : (r : ℝ) < (q₀ : ℝ) := by exact_mod_cast lt_trans hr_lt_K hK_lt_q₀
      have hstep1 := (hcase1b K_abc hABC ε hε).1
      have hq_2m10 : (q₀ : ℝ) ^ (2 - 10 * ε) < (K_abc ε) ^ 2 * (r : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 2 ≠ 0)
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (12 * ε)).le
        have hL : (q₀ : ℝ) ^ (2 - 10 * ε) * (q₀ : ℝ) ^ (12 * ε) = ((q₀ : ℝ) ^ (1 + ε)) ^ 2 := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le]
          congr 1; push_cast; ring
        have hR : (K_abc ε * (r : ℝ) ^ (1 + 6 * ε)) ^ 2 =
            (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ (12 * ε) := by
          rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le,
            mul_assoc, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hr_pos]
          congr 2; push_cast; ring
        rw [hL]
        calc ((q₀ : ℝ) ^ (1 + ε)) ^ 2 < (K_abc ε * (r : ℝ) ^ (1 + 6 * ε)) ^ 2 := hsq
          _ = (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ (12 * ε) := hR
          _ < (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (q₀ : ℝ) ^ (12 * ε) :=
              mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr_pos.le hr_lt_q₀ (by linarith)) (by positivity)
      have hr2_rad2 : r ^ 2 * (radical n) ^ 2 < 2 * q₀ ^ 2 * n := by
        have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
        have hK2_rad2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
          calc K ^ 2 * (radical n) ^ 2 = P.p ^ 2 * (K * radical P.m) ^ 2 := by rw [hrad_n]; ring
            _ = P.p * (P.p * P.m ^ 2) := by rw [hKm]; ring
            _ = P.p * n := by rw [← n_eq_alpha_one_rwh P hα1]
        have hp_lt : P.p < 2 * q₀ ^ 2 := by
          have hp_le : P.p ≤ σ 1 (q₀ ^ 2) :=
            Nat.le_of_dvd (sigma_prime_pow_pos_rwh hq₀_pr 2) (by rwa [he1, mul_one] at hp_dvd)
          exact lt_of_le_of_lt hp_le (sigma_prime_pow_lt_two_mul_rwh hq₀_pr 2)
        calc r ^ 2 * (radical n) ^ 2 ≤ K ^ 2 * (radical n) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_lt_K.le 2)
          _ = P.p * n := hK2_rad2
          _ < 2 * q₀ ^ 2 * n := Nat.mul_lt_mul_of_pos_right hp_lt hn_pos_nat
      have hrad_sq : (radical n : ℝ) ^ 2 < 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε) * (n : ℝ) := by
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (2 - 10 * ε)).le
        have hq2_split : (q₀ : ℝ) ^ (10 * ε) * (q₀ : ℝ) ^ (2 - 10 * ε) = (q₀ : ℝ) ^ 2 := by
          rw [← Real.rpow_add hq_pos, show 10 * ε + (2 - 10 * ε) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        calc (radical n : ℝ) ^ 2 * (q₀ : ℝ) ^ (2 - 10 * ε)
              < (radical n : ℝ) ^ 2 * ((K_abc ε) ^ 2 * (r : ℝ) ^ 2) :=
                mul_lt_mul_of_pos_left hq_2m10 (pow_pos (by exact_mod_cast radical_pos_rwh n) 2)
          _ = (K_abc ε) ^ 2 * ((r : ℝ) ^ 2 * (radical n : ℝ) ^ 2) := by ring
          _ < (K_abc ε) ^ 2 * (2 * (q₀ : ℝ) ^ 2 * (n : ℝ)) :=
              mul_lt_mul_of_pos_left (by exact_mod_cast hr2_rad2) (by positivity)
          _ = (2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε) * (n : ℝ)) * (q₀ : ℝ) ^ (2 - 10 * ε) := by
              rw [← hq2_split]; ring
      have hq_10ε : (q₀ : ℝ) ^ (10 * ε) ≤ (n : ℝ) ^ (2 * δ) := by
        have hq2_le_n : (q₀ : ℝ) ^ 2 ≤ (n : ℝ) := by
          have hnat : q₀ ^ 2 ≤ n := by
            rw [n_eq_alpha_one_rwh P hα1]
            exact le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀)) 2)
              (Nat.le_mul_of_pos_left _ P.hp_prime.pos)
          exact_mod_cast hnat
        have h1 := Real.rpow_le_rpow (pow_nonneg hq_pos.le 2) hq2_le_n (by positivity : (0 : ℝ) ≤ 2 * δ)
        rw [← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq_pos.le] at h1
        rwa [show ((2 : ℕ) : ℝ) * (2 * δ) = 10 * ε by dsimp only [ε]; push_cast; ring] at h1
      have hrad_sq_final : (radical n : ℝ) ^ 2 ≤ (2 * K_abc ε * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 := by
        have hn_sq : ((n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 = (n : ℝ) ^ (2 * δ) * (n : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
            show ((1 : ℝ) / 2 + δ) * (2 : ℕ) = 2 * δ + 1 by push_cast; ring,
            Real.rpow_add hn_pos, Real.rpow_one]
        calc (radical n : ℝ) ^ 2 ≤ 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε) * (n : ℝ) := hrad_sq.le
          _ ≤ 2 * (K_abc ε) ^ 2 * (n : ℝ) ^ (2 * δ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_10ε (by positivity)) hn_pos.le
          _ ≤ 4 * (K_abc ε) ^ 2 * ((n : ℝ) ^ (2 * δ) * (n : ℝ)) := by
              have hpos : 0 ≤ (K_abc ε) ^ 2 * ((n : ℝ) ^ (2 * δ) * (n : ℝ)) := by positivity
              linarith
          _ = (2 * K_abc ε * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 := by rw [mul_pow, mul_pow, hn_sq]; ring
      exact (le_of_sq_le_sq_real_rwh (by positivity) hrad_sq_final).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · have hrad_lt_n : (radical n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
        exact_mod_cast (not_le.mp htierC).le
      exact (le_of_sq_le_sq_real_rwh (by positivity) hrad_lt_n).trans
        (by
          calc (n : ℝ) ^ ((1 : ℝ) / 2) = 1 * (n : ℝ) ^ ((1 : ℝ) / 2) := (one_mul _).symm
            _ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
                mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                  (by positivity) hC_pos.le)

/-! ### Block 5 — Anti-Spoof Filter (`descartes_and_voight_radical_wall_half_filter`) -/

/-- **[Block 5 — Anti-Spoof Certificate (`descartes_and_voight_radical_wall_half_filter`)]**:
Pure-`ℕ`/`ℤ` verification that Descartes' spoof `N = 198585576189 = 3²·7²·11²·13²·19²·61`
satisfies `3 ∣ N` and violates the Slice (i) `2 * rad² < 27 * N` bound (for BOTH its true radical
`3480477` and its spoof radical `3·7·11·13·22021`), while failing primality at `22021 = 19²·61`,
alongside Voight's negative spoof witness (`-127 + 1 < 0`). -/
theorem descartes_and_voight_radical_wall_half_filter :
    let N : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Perfect N ∧
    3 ∣ N ∧
    radical N = 3480477 ∧
    27 * N < 2 * (radical N) ^ 2 ∧
    27 * N < 2 * (3 * 7 * 11 * 13 * 22021) ^ 2 ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
    ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 := by
  intro N
  have hrad : radical N = 3480477 := descartesSpoof_tierC_final_three_slices_filter.2.2.1
  have hvoight_σ : σ 1 ((9 * 7 * 11 * 19) ^ 2) = 121 * 57 * 133 * 381 := by
    rw [show (9 * 7 * 11 * 19) ^ 2 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 by norm_num,
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_one_prime_pow_rwh (by norm_num : Nat.Prime 3) 4,
      sigma_one_prime_pow_rwh (by norm_num : Nat.Prime 7) 2,
      sigma_one_prime_pow_rwh (by norm_num : Nat.Prime 11) 2,
      sigma_one_prime_pow_rwh (by norm_num : Nat.Prime 19) 2]
    norm_num [Finset.sum_range_succ]
  exact ⟨descartesSpoof_isSpoofPerfect,
    descartesSpoof_tierC_final_three_slices_filter.2.1,
    ⟨66195192063, by decide⟩,
    hrad,
    by rw [hrad]; dsimp only [N]; norm_num,
    by dsimp only [N]; norm_num,
    by decide,
    descartesSpoof_tierC_final_three_slices_filter.2.2.2.2.2.1,
    by norm_num,
    by rw [hvoight_σ]; norm_num⟩

end Strategy.Proofs
