module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions
public import Strategy.Proofs.RadicalWallHalfZeroPolyHirzebruch
public import Strategy.Proofs.TierCFinalThreeSlicesDawn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.OneRestrainedKillAndOchemZelinsky
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.RadicalTierCConditionalCorridor
import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction

/-!
# Target D1 — Exact Tier C Slices (i), (ii), (iii) Closure Breakthroughs

This module establishes the Target D1 breakthroughs across all three surviving Exact Tier C
(`n ≤ (radical n) ^ 2`, `P.α = 1`) micro-slices in three modular blocks:

1. **Block 1 (`3 ∤ n` Slice (ii) Feedback, `e₀ ≥ 5` All-`a` Closure, & `e₀ ∈ {2, 3}` Closure)**:
   - `not_three_dvd_sigma_M12_feedback`: 100% unconditional pure-`ℕ` feedback bounds
     `q₀ ^ a * (radical (g * s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * K' ^ 5` and
     `q₀ ^ a * (radical g * radical (s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * s_{g,12} ^ 2 * K' ^ 6`;
   - `slice_ii_not3_total_finite_of_effective_abc_all_ge_five`: zero-`Poly` `EffectiveABC`-only
     finiteness for ALL `e₀ ≥ 5` (including `e₀ = 5, a = 0`) and unbounded-`e₀` `→ False` under
     `OchemRaoUpdatedLowerBoundStmt` + `K (1 / 48) ≤ 10 ^ 4`;
   - `slice_ii_not3_e0_three_a1_vojta_sg12`: zero-`Poly` `TruncatedVojta` bound
     `q₀ ^ (3 / 5 - 2 * ε) < 4 * C ^ 2 * s_{g,12} ^ 2` at `e₀ = 3, a = 1`;
   - `slice_ii_not3_e0_two_three_minimal_four_term`: `MinimalFourTermException` (+ `TruncatedVojta`)
     100% finiteness at `e₀ ∈ {2, 3}, a = 1` and sharp `K'` / `g` / `P.s` closures at `a = 0`.
2. **Block 2 (Slice (iii) Case 1b 3-Pronged Zero-`Poly` `EffectiveABC`-Only Closure)**:
   - `slice_iii_case1b_q0_cube_and_r_mod3_eq2_finite_zero_poly`;
   - `slice_iii_case1b_r_dvd_v_finite_zero_poly` (resultant identities);
   - `slice_iii_case1b_not_three_dvd_total_finite_zero_poly` (`t ∣ d_t^5 - 1` reciprocity miracle);
   - `slice_iii_case1b_surviving_pocket_zero_poly`.
3. **Block 3 (Slice (i) `r₀ ≠ 71, 103`, `max(S₁₁)` Dichotomy, `P.v = 1` Anatomy, & Anti-Spoof)**:
   - `slice_i_r0_ne_71_and_103_unconditional` (100% unconditional Pratt-certified elimination);
   - `slice_i_max_S11_dichotomy_and_prime_s_anatomy`;
   - `descartes_and_voight_slice_closure_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### Shared Pure-`ℕ` & `ℝ` Helpers -/

private theorem m_pos_td {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_td {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq; rwa [hα, pow_one] at h

private theorem p_add_one_eq_td {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h1 := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1

private theorem odd_of_dvd_odd_td {a b : ℕ} (hb : Odd b) (hd : a ∣ b) : Odd a := by
  rcases hd with ⟨k, rfl⟩; exact (Nat.odd_mul.mp hb).1

private theorem m_odd_td {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2 : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left (P.m ^ 2) _
  exact odd_of_dvd_odd_td hodd (dvd_trans (dvd_pow_self P.m (by decide)) hm2)

private theorem radical_pos_td (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_of_prime_dvd_td {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hrad_dvd : radical M ∣ M := (radical_dvd_self hM.ne').1
  exact Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩) hrad_dvd)

private theorem radical_mul_eq_radical_mul_gcd_td {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    radical a * radical b = radical (a * b) * radical (Nat.gcd a b) := by
  unfold radical
  have hunion : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have hinter : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext r
    simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨hr, ⟨h1, h2⟩, _⟩ ↦ ⟨⟨hr, h1, ha⟩, ⟨hr, h2, hb⟩⟩,
      fun ⟨⟨hr, h1, _⟩, ⟨_, h2, _⟩⟩ ↦ ⟨hr, ⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'⟩⟩
  rw [hunion, hinter, Finset.prod_union_inter]

private theorem sigma_one_prime_pow_td {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]; rfl

private theorem sigma_one_prime_sq_td {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow_td hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_one_ge_self_td {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self m hm.ne')

private theorem sigma_one_prod_prime_pow_td (S : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ S, r.Prime) :
    σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rw [sigma_one_apply]; decide
  | @insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow _ _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem no_prime_mod3_eq2_dvd_geom_sq_td {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (r : ℕ) : ¬ (q ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) = 0 := by
    have hc : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hc; exact hc
  have hr_ne0 : (r : ZMod q) ≠ 0 := fun h0 ↦ by rw [h0] at hzero; norm_num at hzero
  have hr_ne1 : (r : ZMod q) ≠ 1 := fun h1 ↦ by
    rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination hzero
    have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp h3)
    omega
  have hr3 : (r : ZMod q) ^ 3 = 1 :=
    sub_eq_zero.mp (by linear_combination ((r : ZMod q) - 1) * hzero)
  let u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
  have hu3 : u ^ 3 = 1 := by ext; simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hr_ne1 (by have := congrArg Units.val h1; simpa [u] using this)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hd := orderOf_dvd_card (x := u); rwa [hord3, hcard] at hd
  have hq2_le := hq.two_le; omega

private theorem nonGeneratorExcess_eq_prod_S2_td {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos := m_pos_td P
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
    have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact r hr] at hmul; omega
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hsub : K.primeFactors ⊆ P.m.primeFactors := fun r hr ↦
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_of_mem_primeFactors hr,
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨radical P.m, hKm.symm⟩⟩
    have h1 := (Nat.prod_factorization_pow_eq_self hK_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h1; rw [h1]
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

private theorem prime_exp_one_mod3_one_imp_three_dvd_n_td {n r : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr : r ∈ P.m.primeFactors) (he1 : P.m.factorization r = 1) (hr1 : r % 3 = 1) : 3 ∣ n := by
  have hm_pos := m_pos_td P
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have h3_dvd_σr : 3 ∣ σ 1 (r ^ 2) := by
    rw [sigma_one_prime_sq_td hr_pr]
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
    rw [← hσn]; conv_rhs => rw [n_eq_alpha_one_td P hα1]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← Nat.mul_div_cancel' hr2_dvd_m2, isMultiplicative_sigma.map_mul_of_coprime hcop_r]
    exact dvd_mul_right _ _
  exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (dvd_trans h3_dvd_σr hσr_dvd_2n)

private theorem prod_prime_pow_dvd_of_dvd_td {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hpr : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ^ f r ∣ M) :
    (∏ r ∈ S, r ^ f r) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) :=
      Nat.Coprime.prod_right fun r hr ↦
        ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun h ↦ ha (h ▸ hr))).pow _ _
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hs_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem q0_mod3_eq1_of_not3_ge2_td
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
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow (hq3 ▸ Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _)
  · exact h1
  · exfalso
    have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd h2).1
    omega

private theorem rpow_le_to_base_td {q M δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (h : q ^ δ ≤ M) : q ≤ M ^ (1 / δ) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) h (div_nonneg zero_le_one hδ.le)
  rwa [← Real.rpow_mul hq.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1

private theorem ochem_rao_K_prime_not3_lb_td
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    5 ^ (29 - P.m.factorization q₀) ≤ nonGeneratorExcess P q₀ := by
  have hm_pos := m_pos_td P
  have hm_odd := m_odd_td hodd P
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
    unfold bigOmega; rw [← pow_one q, hq.primeFactorsList_pow]; rfl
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
    conv_lhs => rw [n_eq_alpha_one_td P hα1]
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
  have hr_odd := odd_of_dvd_odd_td hm_odd hr_dvd_m
  have hr_ne3 : r ≠ 3 := fun h3r ↦ h3 (by
    conv_rhs => rw [n_eq_alpha_one_td P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow (h3r ▸ hr_dvd_m) (by decide)) _)
  rcases hr_odd with ⟨t, ht⟩; have := hr_pr.two_le; omega

/-! ### Block 1 — `3 ∤ n` Slice (ii) Feedback, `e₀ ≥ 5` (ALL `a`), & `e₀ ∈ {2, 3}` Closure -/

/-- **[Block 1 — Theorem 1 (100% Unconditional Pure-`ℕ` `σ(M₁₂²)` Feedback)]**:
For any `3 ∤ n` OPN with `P.α = 1`, `q₀ ∈ P.m.primeFactors`, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`,
`q₀ % 3 = 1`, and `¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2)`, letting `a := (P.s * P.v ^ 2).factorization q₀`,
`s₀ := P.s / q₀ ^ a`, `g := eulerGeneratorCofactor P q₀`, `K' := nonGeneratorExcess P q₀`, and
`s_{g,12}` the `{r ∈ P.m.primeFactors \ {q₀} | P.m.factorization r = 1}`-part of `Nat.gcd g s₀`:
1. `q₀ ^ a * (radical (g * s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * K' ^ 5`;
2. `q₀ ^ a * (radical g * radical (s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * s_{g,12} ^ 2 * K' ^ 6`. -/
theorem not_three_dvd_sigma_M12_feedback
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 1) (ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2)) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    let s₀ := P.s / q₀ ^ a
    let g := eulerGeneratorCofactor P q₀
    let K' := nonGeneratorExcess P q₀
    let s_g12 := ∏ r ∈ (Nat.gcd g s₀).primeFactors.filter
      (fun r ↦ r ∈ P.m.primeFactors.erase q₀ ∧ P.m.factorization r = 1), r
    q₀ ^ a * (radical (g * s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * K' ^ 5 ∧
    q₀ ^ a * (radical g * radical (s₀ * P.v)) ^ 2 ≤ q₀ ^ (2 * e₀) * s_g12 ^ 2 * K' ^ 6 := by
  intro e₀ a s₀ g K' s_g12
  have hm_pos := m_pos_td P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have h3_ndvd_m : ¬ (3 ∣ P.m) := fun h3m ↦ h3 (by
    conv_rhs => rw [n_eq_alpha_one_td P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
  -- Step 1: `a ≤ 1`, `P.s = q₀ ^ a * s₀`, `¬ q₀ ∣ s₀`, `¬ q₀ ∣ P.v`.
  have hsv2_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le : a ≤ 1 := by
    by_contra hgt
    exact ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr (by omega))
  have hq₀_ndvd_v : ¬ (q₀ ∣ P.v) := fun hqv ↦
    ha_le1 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqv 2) P.s)
  have hq₀a_dvd_s : q₀ ^ a ∣ P.s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      have hq_sv2 : q₀ ∣ P.s * P.v ^ 2 :=
        (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mpr (by omega)
      exact (hq₀_pr.dvd_mul.mp hq_sv2).resolve_right fun hv2 ↦ hq₀_ndvd_v (hq₀_pr.dvd_of_dvd_pow hv2)
  have hs_eq : q₀ ^ a * s₀ = P.s := Nat.mul_div_cancel' hq₀a_dvd_s
  have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hq₀a_dvd_s) (pow_pos hq₀_pr.pos a)
  have hq₀_ndvd_s₀ : ¬ (q₀ ∣ s₀) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · intro hqs
      have hq_sv2 : q₀ ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left (by rwa [← hs_eq, ha0, pow_zero, one_mul]) _
      have hv1 := (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp hq_sv2
      omega
    · intro hqs
      exact hq₀_pr.not_isUnit (P.hs_squarefree q₀
        (by rw [← hs_eq, ha1, pow_one]; exact mul_dvd_mul_left q₀ hqs))
  -- Step 2: Partition `P.m.primeFactors.erase q₀ = S₁₂ ∪ S₂` and derive the exact balance equation.
  set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁₂ := ∏ r ∈ S₁₂, r
  set M₂ := ∏ r ∈ S₂, r ^ P.m.factorization r
  have hdisj : Disjoint S₁₂ S₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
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
        h3 (prime_exp_one_mod3_one_imp_three_dvd_n_td hperf P hα1 hr_m heq1 h1)
      exact Or.inl ⟨hr, heq1, by omega⟩
  have hM₁₂_pos : 0 < M₁₂ := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hm_eq : P.m = q₀ ^ e₀ * M₁₂ * M₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀,
      herase, Finset.prod_union hdisj] at hfac
    have h1 : ∏ r ∈ S₁₂, r ^ P.m.factorization r = M₁₂ :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
    rw [h1, ← mul_assoc] at hfac; exact hfac
  have hcop_q_12 : Nat.Coprime (q₀ ^ e₀) M₁₂ :=
    (Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes hq₀_pr
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1).symm).pow_left e₀
  have hcop_q_2 : Nat.Coprime (q₀ ^ e₀) M₂ :=
    (Nat.Coprime.prod_right fun r hr ↦ ((Nat.coprime_primes hq₀_pr
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1).symm).pow_right _).pow_left e₀
  have hcop_12_2 : Nat.Coprime M₁₂ M₂ :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))).mpr
        (fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ ht))).pow_right _
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hbal : q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2) =
      q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hσm2 : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ (2 * e₀)) * σ 1 (M₁₂ ^ 2) * σ 1 (M₂ ^ 2) := by
      rw [hm_eq, mul_pow,
        isMultiplicative_sigma.map_mul_of_coprime ((hcop_q_2.mul_left hcop_12_2).pow 2 2),
        mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_q_12.pow 2 2),
        ← pow_mul, mul_comm e₀ 2]
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 2) P.hp_prime.pos) ?_
    have hL : 2 * P.p * (q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2)) = σ 1 n := by
      conv_rhs =>
        rw [n_eq_alpha_one_td P hα1, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm,
          p_add_one_eq_td P hα1, hσm2, ← hs_eq, ← hpg]
      ring
    have hR : 2 * P.p * (q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2) = 2 * n := by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      rw [hm_eq]; ring
    rw [hL, hR, hσn]
  have hmain_le : q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) ≤ q₀ ^ (2 * e₀) * M₂ ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hM₁₂_pos 2)
    calc q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * M₁₂ ^ 2
          ≤ q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * σ 1 (M₁₂ ^ 2) :=
            Nat.mul_le_mul_left _ (sigma_one_ge_self_td (pow_pos hM₁₂_pos 2))
      _ = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := hbal
      _ = q₀ ^ (2 * e₀) * M₂ ^ 2 * M₁₂ ^ 2 := by ring
  -- Step 3: Prime factor inclusion `(g * s₀ * P.v).primeFactors ⊆ S₁₂ ∪ S₂`.
  have hgsv_pos : 0 < g * s₀ * P.v := mul_pos (mul_pos hg_pos hs₀_pos) P.hv_pos
  have hcop_g_q₀ : Nat.Coprime g q₀ := hcof.2.2.2.1
  have hgsv_sub : (g * s₀ * P.v).primeFactors ⊆ S₁₂ ∪ S₂ := by
    intro r hr
    rw [← herase, Finset.mem_erase]
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by
      subst h
      rcases hr_pr.dvd_mul.mp hr_dvd with hgs | hv
      · rcases hr_pr.dvd_mul.mp hgs with hgd | hsd
        · exact (hq₀_pr.coprime_iff_not_dvd.mp hcop_g_q₀.symm) hgd
        · exact hq₀_ndvd_s₀ hsd
      · exact hq₀_ndvd_v hv
    have hr_dvd_m : r ∣ P.m := by
      rcases hr_pr.dvd_mul.mp hr_dvd with hgs | hv
      · rcases hr_pr.dvd_mul.mp hgs with hgd | hsd
        · have hidx : g ∣ P.index := hcof.2.2.2.2.2.1
          have hm2 : P.index ∣ P.m ^ 2 := ⟨P.s * P.v ^ 2, by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
          exact hr_pr.dvd_of_dvd_pow (dvd_trans hgd (dvd_trans hidx hm2))
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hsd ⟨q₀ ^ a, by rw [← hs_eq, mul_comm]⟩) P.u) P.v
      · exact dvd_mul_of_dvd_right hv (P.s * P.u)
    exact ⟨hr_ne_q₀, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_dvd_m⟩⟩
  -- Step 4: Split `radical (g * s₀ * P.v) = R₁₂ * R₂` and `radical (gcd g (s₀ * P.v)) = D₁₂ * D₂`.
  set F₁₂ := (g * s₀ * P.v).primeFactors.filter (· ∈ S₁₂)
  set F₂ := (g * s₀ * P.v).primeFactors.filter (· ∈ S₂)
  set R₁₂ := ∏ r ∈ F₁₂, r
  set R₂ := ∏ r ∈ F₂, r
  have hrad_split : radical (g * s₀ * P.v) = R₁₂ * R₂ := by
    have hdisjF : Disjoint F₁₂ F₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunionF : (g * s₀ * P.v).primeFactors = F₁₂ ∪ F₂ := by
      ext r; simp only [Finset.mem_union, F₁₂, F₂, Finset.mem_filter]
      refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
      rcases Finset.mem_union.mp (hgsv_sub hr) with h12 | h2
      · exact Or.inl ⟨hr, h12⟩
      · exact Or.inr ⟨hr, h2⟩
    unfold radical; rw [hunionF, Finset.prod_union hdisjF]
  set G := Nat.gcd g (s₀ * P.v)
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left _ hg_pos
  have hG_sub : G.primeFactors ⊆ (g * s₀ * P.v).primeFactors := fun r hr ↦
    (Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr
      ⟨Nat.prime_of_mem_primeFactors hr,
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (Nat.dvd_of_mem_primeFactors hr) (Nat.gcd_dvd_left _ _)) s₀) P.v⟩
  set G₁₂ := G.primeFactors.filter (· ∈ S₁₂)
  set G₂ := G.primeFactors.filter (· ∈ S₂)
  set D₁₂ := ∏ r ∈ G₁₂, r
  set D₂ := ∏ r ∈ G₂, r
  have hD_split : radical G = D₁₂ * D₂ := by
    have hdisjG : Disjoint G₁₂ G₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunionG : G.primeFactors = G₁₂ ∪ G₂ := by
      ext r; simp only [Finset.mem_union, G₁₂, G₂, Finset.mem_filter]
      refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
      rcases Finset.mem_union.mp (hgsv_sub (hG_sub hr)) with h12 | h2
      · exact Or.inl ⟨hr, h12⟩
      · exact Or.inr ⟨hr, h2⟩
    unfold radical; rw [hunionG, Finset.prod_union hdisjG]
  -- Step 5: Show `D₁₂ = s_g12` (no prime `r ∈ S₁₂` divides both `g` and `P.v`).
  have hD₁₂_eq : D₁₂ = s_g12 := by
    dsimp only [D₁₂, s_g12]; congr 1; ext r
    simp only [G₁₂, G, S₁₂, Finset.mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hr_pr, ⟨hrg, hrsv⟩, _⟩, ⟨hr_er, he1, _⟩⟩
      have hr_ndvd_v : ¬ (r ∣ P.v) := fun hrv ↦ by
        have hv_sum : P.m.factorization r =
            P.s.factorization r + P.u.factorization r + P.v.factorization r := by
          dsimp only [OddPerfectParams.m]
          rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
            Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
        have hvv : 1 ≤ P.v.factorization r := (hr_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mp hrv
        have hvs : P.s.factorization r = 0 := by omega
        have hvu : P.u.factorization r = 0 := by omega
        have hidx_pos : 0 < P.index := mul_pos P.hs_pos (pow_pos P.hu_pos 2)
        have hv_idx : P.index.factorization r = 0 := by
          dsimp only [OddPerfectParams.index]
          rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
            Nat.factorization_pow, smul_apply, smul_eq_mul, hvs, hvu]
        have hrg_idx : r ∣ P.index := dvd_trans hrg hcof.2.2.2.2.2.1
        have := (hr_pr.dvd_iff_one_le_factorization hidx_pos.ne').mp hrg_idx
        omega
      have hrs₀ : r ∣ s₀ := (hr_pr.dvd_mul.mp hrsv).resolve_right hr_ndvd_v
      exact ⟨⟨hr_pr, ⟨hrg, hrs₀⟩, (Nat.gcd_pos_of_pos_left s₀ hg_pos).ne'⟩, ⟨hr_er, he1⟩⟩
    · rintro ⟨⟨hr_pr, ⟨hrg, hrs₀⟩, _⟩, ⟨hr_er, he1⟩⟩
      have hr_m := Finset.mem_of_mem_erase hr_er
      have hne0 : r % 3 ≠ 0 := fun h0 ↦ h3_ndvd_m
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm ▸ Nat.dvd_of_mem_primeFactors hr_m)
      have hne1 : r % 3 ≠ 1 := fun h1 ↦
        h3 (prime_exp_one_mod3_one_imp_three_dvd_n_td hperf P hα1 hr_m he1 h1)
      exact ⟨⟨hr_pr, ⟨hrg, dvd_mul_of_dvd_left hrs₀ P.v⟩, hG_pos.ne'⟩, ⟨hr_er, he1, by omega⟩⟩
  -- Step 6: Divisibility `R₁₂ ^ 2 * (R₂ * D₂) ∣ g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)`.
  have hR₁₂_sq_dvd : R₁₂ ^ 2 ∣ g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2) := by
    have hR₁₂_dvd_M₁₂ : R₁₂ ∣ M₁₂ :=
      Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
    have hdiv_lhs : R₁₂ ^ 2 ∣ (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) := by
      have heq : (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2)) * (q₀ ^ a * σ 1 (M₁₂ ^ 2)) =
          q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := by rw [← hbal]; ring
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hR₁₂_dvd_M₁₂ 2) _) _
    have hσM₁₂_eq : σ 1 (M₁₂ ^ 2) = ∏ t ∈ S₁₂, (t ^ 2 + t + 1) := by
      have hp : M₁₂ ^ 2 = ∏ t ∈ S₁₂, t ^ 2 := (Finset.prod_pow S₁₂ 2 id).symm
      rw [hp, sigma_one_prod_prime_pow_td S₁₂ (fun _ ↦ 2)
        (fun t ht ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))]
      exact Finset.prod_congr rfl fun t ht ↦
        sigma_one_prime_sq_td (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1))
    have hcop : Nat.Coprime (R₁₂ ^ 2) (q₀ ^ a * σ 1 (M₁₂ ^ 2)) := by
      refine (Nat.Coprime.prod_left fun r hr ↦ ?_).pow_left 2
      have hr_S12 := (Finset.mem_filter.mp hr).2
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr_S12).1)
      have hr_ne_q := Finset.ne_of_mem_erase (Finset.mem_filter.mp hr_S12).1
      have hr_mod3 := (Finset.mem_filter.mp hr_S12).2.2
      refine Nat.Coprime.mul_right (((Nat.coprime_primes hr_pr hq₀_pr).mpr hr_ne_q).pow_right a) ?_
      rw [hσM₁₂_eq]
      exact Nat.Coprime.prod_right fun t _ ↦
        hr_pr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_td hr_pr hr_mod3 t)
    exact hcop.dvd_of_dvd_mul_right hdiv_lhs
  have hR₂D₂_dvd : R₂ * D₂ ∣ g * s₀ * P.v ^ 2 := by
    have hG₂_sub_F₂ : G₂ ⊆ F₂ := fun r hr ↦
      Finset.mem_filter.mpr ⟨hG_sub (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
    have hprod_eq : R₂ * D₂ = ∏ r ∈ F₂, r ^ (if r ∈ G₂ then 2 else 1) := by
      have h1 : D₂ = ∏ r ∈ F₂, if r ∈ G₂ then r else 1 := by
        dsimp only [D₂]; rw [← Finset.prod_filter]; congr 1; ext r
        simp only [Finset.mem_filter]; exact ⟨fun h ↦ ⟨hG₂_sub_F₂ h, h⟩, fun h ↦ h.2⟩
      rw [h1]; dsimp only [R₂]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> ring
    rw [hprod_eq]
    refine prod_prime_pow_dvd_of_dvd_td
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ ?_
    split_ifs with hrG
    · have hr_dvd_G := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hrG).1
      have hrg : r ∣ g := dvd_trans hr_dvd_G (Nat.gcd_dvd_left _ _)
      have hrsv : r ∣ s₀ * P.v := dvd_trans hr_dvd_G (Nat.gcd_dvd_right _ _)
      have hmul : r ^ 2 ∣ g * (s₀ * P.v) := by rw [sq]; exact mul_dvd_mul hrg hrsv
      exact dvd_trans hmul ⟨P.v, by ring⟩
    · rw [pow_one]
      exact dvd_trans (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1) ⟨P.v, by ring⟩
  have hcop_R₁₂_R₂D₂ : Nat.Coprime (R₁₂ ^ 2) (R₂ * D₂) := by
    have hc : ∀ r ∈ F₁₂, ∀ t ∈ F₂, Nat.Coprime r t := fun r hr t ht ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ht).1)).mpr fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hr).2 (h ▸ (Finset.mem_filter.mp ht).2)
    have hc1 : Nat.Coprime R₁₂ R₂ := Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦ hc r hr t ht
    have hc2 : Nat.Coprime R₁₂ D₂ := Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun t ht ↦
      hc r hr t (Finset.mem_filter.mpr ⟨hG_sub (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩)
    exact (hc1.mul_right hc2).pow_left 2
  have hprod_dvd : R₁₂ ^ 2 * (R₂ * D₂) ∣ g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2) :=
    hcop_R₁₂_R₂D₂.mul_dvd_of_dvd_of_dvd hR₁₂_sq_dvd (dvd_mul_of_dvd_left hR₂D₂_dvd _)
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := lt_of_lt_of_le (pow_pos hM₂_pos 2) (sigma_one_ge_self_td (pow_pos hM₂_pos 2))
  have hprod_le : R₁₂ ^ 2 * (R₂ * D₂) ≤ g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2) :=
    Nat.le_of_dvd (mul_pos (mul_pos (mul_pos hg_pos hs₀_pos) (pow_pos P.hv_pos 2)) hσM₂_pos) hprod_dvd
  -- Step 7: Bounds `M₂ ≤ K' ^ 2`, `R₂ ≤ K'`, `D₂ ≤ K'`.
  have hK'_eq : K' = ∏ r ∈ S₂, r ^ (P.m.factorization r - 1) := nonGeneratorExcess_eq_prod_S2_td P hq₀
  have hK'_pos : 0 < K' := by
    rw [hK'_eq]
    exact Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hM₂_le : M₂ ≤ K' ^ 2 := by
    rw [hK'_eq, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr ↦ ?_
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
    have he2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
    rw [← pow_mul]; exact Nat.pow_le_pow_right hr_pr.pos (by omega)
  have hsub_le_K' : ∀ T : Finset ℕ, T ⊆ S₂ → (∏ r ∈ T, r) ≤ K' := fun T hT ↦ by
    refine Nat.le_of_dvd hK'_pos ?_
    rw [hK'_eq]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
      (Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ by
        have he2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
        simpa only [pow_one] using pow_dvd_pow r (by omega : 1 ≤ P.m.factorization r - 1))
  have hR₂_le : R₂ ≤ K' := hsub_le_K' F₂ fun _ hr ↦ (Finset.mem_filter.mp hr).2
  have hD₂_le : D₂ ≤ K' := hsub_le_K' G₂ fun _ hr ↦ (Finset.mem_filter.mp hr).2
  have hD₂_pos : 0 < D₂ := Finset.prod_pos fun r hr ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  -- Step 8: Conclude both inequalities.
  constructor
  · have hR₁₂R₂_le : R₁₂ ^ 2 * R₂ ≤ g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2) :=
      le_trans (Nat.le_mul_of_pos_right _ hD₂_pos) (by rwa [← mul_assoc] at hprod_le)
    calc q₀ ^ a * (radical (g * s₀ * P.v)) ^ 2
          = q₀ ^ a * (R₁₂ ^ 2 * R₂) * R₂ := by rw [hrad_split]; ring
      _ ≤ (q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2))) * R₂ :=
          Nat.mul_le_mul_right R₂ (Nat.mul_le_mul_left (q₀ ^ a) hR₁₂R₂_le)
      _ ≤ (q₀ ^ (2 * e₀) * M₂ ^ 2) * K' := Nat.mul_le_mul hmain_le hR₂_le
      _ ≤ (q₀ ^ (2 * e₀) * (K' ^ 2) ^ 2) * K' :=
          Nat.mul_le_mul_right K' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₂_le 2))
      _ = q₀ ^ (2 * e₀) * K' ^ 5 := by ring
  · have hprod_rad : radical g * radical (s₀ * P.v) = (R₁₂ * R₂) * (s_g12 * D₂) := by
      rw [radical_mul_eq_radical_mul_gcd_td hg_pos.ne' (mul_ne_zero hs₀_pos.ne' P.hv_pos.ne'),
        ← mul_assoc, hrad_split, show Nat.gcd g (s₀ * P.v) = G from rfl, hD_split, hD₁₂_eq]
    calc q₀ ^ a * (radical g * radical (s₀ * P.v)) ^ 2
          = (q₀ ^ a * (R₁₂ ^ 2 * (R₂ * D₂))) * (s_g12 ^ 2 * R₂ * D₂) := by rw [hprod_rad]; ring
      _ ≤ (q₀ ^ a * (g * s₀ * P.v ^ 2 * σ 1 (M₂ ^ 2))) * (s_g12 ^ 2 * K' * K') :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (q₀ ^ a) hprod_le)
            (Nat.mul_le_mul (Nat.mul_le_mul_left (s_g12 ^ 2) hR₂_le) hD₂_le)
      _ ≤ (q₀ ^ (2 * e₀) * M₂ ^ 2) * (s_g12 ^ 2 * K' * K') := Nat.mul_le_mul_right _ hmain_le
      _ ≤ (q₀ ^ (2 * e₀) * (K' ^ 2) ^ 2) * (s_g12 ^ 2 * K' * K') :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₂_le 2))
      _ = q₀ ^ (2 * e₀) * s_g12 ^ 2 * K' ^ 6 := by ring

private theorem slice_ii_not3_feedback_abc_triple_td
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀) :
    let e₀ := P.m.factorization q₀
    let K' := nonGeneratorExcess P q₀
    q₀ % 3 = 1 ∧ 7 ≤ q₀ ∧ 5 ≤ K' ∧ K' < q₀ ∧
    ((∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
        q₀ ^ (2 * e₀) < C ∧ (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 8)) ∨
     (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
        q₀ ^ (2 * e₀ + 1) < C ∧ (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 11))) := by
  intro e₀ K'
  have hm_pos := m_pos_td P
  have hm_odd := m_odd_td hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd := odd_of_dvd_odd_td hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_mod3 : q₀ % 3 = 1 :=
    q0_mod3_eq1_of_not3_ge2_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd he2
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun ha2 ↦
    not_lt_of_ge htierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2)
  have hfb := (not_three_dvd_sigma_M12_feedback hodd hperf h3 P hα1 hq₀ hp_dvd hq₀_mod3 ha_le1).1
  have hng := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
    (not_lt_of_ge htierC)
  have hK'_lt_q₀ : K' < q₀ := hng.1
  have hpinch : (q₀ - 1) * eulerGeneratorCofactor P q₀ * K' ^ 2 < q₀ ^ 3 := hng.2
  have hK'_ge3 : 3 ≤ K' :=
    (slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 he2).1
  have hK'_dvd_m : K' ∣ P.m := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
    exact dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [hK_eq, mul_comm]⟩ ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
  have hK'_ge5 : 5 ≤ K' := by
    have hK'_odd := odd_of_dvd_odd_td hm_odd hK'_dvd_m
    have h3_ndvd_K' : ¬ (3 ∣ K') := fun h3K ↦ h3 (by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_trans h3K hK'_dvd_m) (by decide)) _)
    rcases hK'_odd with ⟨t, ht⟩
    have hne3 : K' ≠ 3 := fun h ↦ h3_ndvd_K' (h ▸ dvd_rfl)
    omega
  set g := eulerGeneratorCofactor P q₀
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have h2_dvd_q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  refine ⟨hq₀_mod3, hq₀_ge7, hK'_ge5, hK'_lt_q₀, ?_⟩
  by_cases ha1 : q₀ ∣ P.s * P.v ^ 2
  · left
    obtain ⟨_, _, _, _, _, h5K2_lt, hq61,
      ⟨μ, _, hμ6, _, _, _, _, _, _, _, _, h50, _, _,
        ⟨s', hs'_pos, hs_eq, hq_ndvd_v, hq_ndvd_s', habc_eq, habc_cop⟩⟩, _, _, _⟩ :=
      slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
    have ha_eq1 : (P.s * P.v ^ 2).factorization q₀ = 1 := by
      have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have h1 : 1 ≤ (P.s * P.v ^ 2).factorization q₀ :=
        (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp ha1
      have h2 : ¬ (2 ≤ (P.s * P.v ^ 2).factorization q₀) := fun h ↦
        ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr h)
      omega
    have hs₀_eq : P.s / q₀ = s' := by rw [hs_eq, Nat.mul_div_cancel_left _ hq₀_pr.pos]
    rw [ha_eq1, pow_one, hs₀_eq] at hfb
    set A : ℕ := q₀ ^ (2 * e₀)
    set B : ℕ := μ * (q₀ - 1) - 1
    set C : ℕ := 2 * (q₀ - 1) * g * s' * P.v ^ 2
    have hA_pos : 0 < A := pow_pos hq₀_pr.pos _
    have hB_pos : 0 < B := by
      have hq1_ge60 : 60 ≤ q₀ - 1 := Nat.le_sub_of_add_le hq61
      have hmul : 2 ≤ μ * (q₀ - 1) := le_trans (by decide : 2 ≤ 6 * 60) (Nat.mul_le_mul hμ6 hq1_ge60)
      exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hmul)
    have hq1_pos : 0 < q₀ - 1 := Nat.sub_pos_of_lt hq₀_pr.one_lt
    have hrad_le : radical (A * B * C) ≤ q₀ * B * (q₀ - 1) * radical (g * s' * P.v) := by
      refine radical_le_of_prime_dvd_td
        (mul_pos (mul_pos (mul_pos hq₀_pr.pos hB_pos) hq1_pos) (radical_pos_td _)) fun r hr hd ↦ ?_
      have hgsv_pos : 0 < g * s' * P.v := mul_pos (mul_pos hg_pos hs'_pos) P.hv_pos
      have hrad_dvd_of : ∀ x, r ∣ x → x ∣ g * s' * P.v → r ∣ radical (g * s' * P.v) := fun x hrx hxm ↦
        Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr ⟨hr, dvd_trans hrx hxm⟩)
      dsimp only [A, C] at hd
      rcases hr.dvd_mul.mp hd with hAB | hC
      · rcases hr.dvd_mul.mp hAB with hq | hB'
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hq) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB' _) _) _
      · rcases hr.dvd_mul.mp hC with h1 | hv2
        · rcases hr.dvd_mul.mp h1 with h2 | hs'd
          · rcases hr.dvd_mul.mp h2 with h3' | hgd
            · rcases hr.dvd_mul.mp h3' with h2d | hq1d
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2d h2_dvd_q1) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
            · exact dvd_mul_of_dvd_right (hrad_dvd_of g hgd ⟨s' * P.v, by ring⟩) _
          · exact dvd_mul_of_dvd_right (hrad_dvd_of s' hs'd ⟨g * P.v, by ring⟩) _
        · exact dvd_mul_of_dvd_right (hrad_dvd_of P.v (hr.dvd_of_dvd_pow hv2) ⟨g * s', by ring⟩) _
    have hB_K2 : B * K' ^ 2 < 2 * q₀ ^ 2 := by
      have hB_lt : B < μ * q₀ := lt_of_le_of_lt (Nat.sub_le _ 1)
        (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq₀_pr.pos one_pos) (lt_of_lt_of_le (by decide : 0 < 6) hμ6))
      have hmul : 50 * (B * K' ^ 2) < 50 * (2 * q₀ ^ 2) := by
        calc 50 * (B * K' ^ 2) ≤ 50 * (μ * q₀ * K' ^ 2) :=
              Nat.mul_le_mul_left 50 (Nat.mul_le_mul_right _ hB_lt.le)
          _ = (50 * μ * K' ^ 2) * q₀ := by ring
          _ < (51 * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h50 hq₀_pr.pos
          _ = 51 * q₀ ^ 2 := by ring
          _ < 100 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right (by decide : 51 < 100) (pow_pos hq₀_pr.pos 2)
          _ = 50 * (2 * q₀ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h4K'_lt_q₀ : 4 * K' < q₀ := by
      have h1 : 4 * K' ≤ 5 * K' ^ 2 := by
        calc 4 * K' ≤ 5 * K' := Nat.mul_le_mul_right K' (by decide)
          _ = 5 * (K' * 1) := by ring
          _ ≤ 5 * (K' * K') := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left K' (le_trans (by decide : 1 ≤ 5) hK'_ge5))
          _ = 5 * K' ^ 2 := by ring
      exact lt_of_le_of_lt h1 h5K2_lt
    have hK'_pos : 0 < K' := lt_of_lt_of_le (by decide : 0 < 5) hK'_ge5
    have hrad_sq_lt : (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 8) := by
      refine Nat.lt_of_mul_lt_mul_left (a := q₀) ?_
      calc q₀ * (radical (A * B * C)) ^ 2
            ≤ q₀ * (q₀ * B * (q₀ - 1) * radical (g * s' * P.v)) ^ 2 :=
              Nat.mul_le_mul_left q₀ (Nat.pow_le_pow_left hrad_le 2)
        _ = q₀ ^ 2 * B ^ 2 * (q₀ - 1) ^ 2 * (q₀ * (radical (g * s' * P.v)) ^ 2) := by ring
        _ ≤ q₀ ^ 2 * B ^ 2 * q₀ ^ 2 * (q₀ ^ (2 * e₀) * K' ^ 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le q₀ 1) 2)) hfb
        _ = q₀ ^ (2 * e₀ + 4) * (B * K' ^ 2) ^ 2 * K' := by
            rw [show 2 * e₀ + 4 = 2 * e₀ + 2 + 2 by omega, pow_add, pow_add]; ring
        _ < q₀ ^ (2 * e₀ + 4) * (2 * q₀ ^ 2) ^ 2 * K' :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left hB_K2 (by decide)) (pow_pos hq₀_pr.pos _)) hK'_pos
        _ = q₀ ^ (2 * e₀ + 8) * (4 * K') := by
            rw [show 2 * e₀ + 8 = 2 * e₀ + 4 + 4 by omega, pow_add]; ring
        _ < q₀ ^ (2 * e₀ + 8) * q₀ := Nat.mul_lt_mul_of_pos_left h4K'_lt_q₀ (pow_pos hq₀_pr.pos _)
        _ = q₀ * q₀ ^ (2 * e₀ + 8) := by ring
    exact ⟨A, B, C, hA_pos, hB_pos, habc_eq, habc_cop, habc_eq ▸ Nat.lt_add_of_pos_right hB_pos, hrad_sq_lt⟩
  · right
    have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd ha1
    rw [ha_eq0, pow_zero, one_mul, Nat.div_one] at hfb
    set A : ℕ := g * (q₀ - 1) - 1
    set B : ℕ := q₀ ^ (2 * e₀ + 1)
    set C : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
    have hA_pos : 0 < A := hcof.2.2.2.2.2.2.2.2.1
    have hsum : A + B = C := hcof.2.2.2.2.2.2.2.2.2.1
    have hB_pos : 0 < B := pow_pos hq₀_pr.pos _
    have hq₀_ndvd_g1 : ¬ (q₀ ∣ g + 1) := fun hd ↦ by
      have hp1 : q₀ ∣ P.p + 1 := hcof.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hd
      rw [p_add_one_eq_td P hα1, mul_assoc] at hp1
      have hcop2 : Nat.Coprime q₀ 2 := hq₀_pr.coprime_iff_not_dvd.mpr fun hd2 ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hq₀_pr Nat.prime_two).mp hd2; omega
      exact ha1 (hcop2.dvd_of_dvd_mul_left hp1)
    have hcop : Nat.Coprime A B := by
      refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqA ↦ ?_).symm.pow_right _
      have hsum_gq : A + (g + 1) = g * q₀ := by
        have h1 : 1 ≤ g * (q₀ - 1) := mul_pos hg_pos (by omega)
        have h2 : g * (q₀ - 1) + g = g * q₀ := by zify [show 1 ≤ q₀ by omega]; ring
        dsimp only [A]; omega
      exact hq₀_ndvd_g1 ((Nat.dvd_add_right hqA).mp (hsum_gq ▸ dvd_mul_left q₀ g))
    have hrad_le : radical (A * B * C) ≤ q₀ * A * (q₀ - 1) * radical (g * P.s * P.v) := by
      refine radical_le_of_prime_dvd_td
        (mul_pos (mul_pos (mul_pos hq₀_pr.pos hA_pos) (by omega)) (radical_pos_td _)) fun r hr hd ↦ ?_
      have hgsv_pos : 0 < g * P.s * P.v := mul_pos (mul_pos hg_pos P.hs_pos) P.hv_pos
      have hrad_dvd_of : ∀ x, r ∣ x → x ∣ g * P.s * P.v → r ∣ radical (g * P.s * P.v) := fun x hrx hxm ↦
        Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr ⟨hr, dvd_trans hrx hxm⟩)
      dsimp only [B, C] at hd
      rcases hr.dvd_mul.mp hd with hAB | hC
      · rcases hr.dvd_mul.mp hAB with hA' | hq
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hA' _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hq) _) _) _
      · rcases hr.dvd_mul.mp hC with h1 | hv2
        · rcases hr.dvd_mul.mp h1 with h2 | hsd
          · rcases hr.dvd_mul.mp h2 with h3' | hq1d
            · rcases hr.dvd_mul.mp h3' with h2d | hgd
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2d h2_dvd_q1) _) _
              · exact dvd_mul_of_dvd_right (hrad_dvd_of g hgd ⟨P.s * P.v, by ring⟩) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
          · exact dvd_mul_of_dvd_right (hrad_dvd_of P.s hsd ⟨g * P.v, by ring⟩) _
        · exact dvd_mul_of_dvd_right (hrad_dvd_of P.v (hr.dvd_of_dvd_pow hv2) ⟨g * P.s, by ring⟩) _
    have hA_K2 : A * K' ^ 2 < q₀ ^ 3 := by
      have hA_lt : A < (q₀ - 1) * g := by
        dsimp only [A]; rw [mul_comm (q₀ - 1) g]; exact Nat.sub_lt (mul_pos hg_pos (by omega)) one_pos
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hA_lt (pow_pos (by omega) 2)) hpinch.le
    have hrad_sq_lt : (radical (A * B * C)) ^ 2 < q₀ ^ (2 * e₀ + 11) := by
      calc (radical (A * B * C)) ^ 2
            ≤ (q₀ * A * (q₀ - 1) * radical (g * P.s * P.v)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = q₀ ^ 2 * A ^ 2 * (q₀ - 1) ^ 2 * (radical (g * P.s * P.v)) ^ 2 := by ring
        _ ≤ q₀ ^ 2 * A ^ 2 * q₀ ^ 2 * (q₀ ^ (2 * e₀) * K' ^ 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) hfb
        _ = q₀ ^ (2 * e₀ + 4) * (A * K' ^ 2) ^ 2 * K' := by
            rw [show 2 * e₀ + 4 = 2 * e₀ + 2 + 2 by omega, pow_add, pow_add]; ring
        _ < q₀ ^ (2 * e₀ + 4) * (q₀ ^ 3) ^ 2 * q₀ :=
            Nat.mul_lt_mul_of_lt_of_le'
              (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hA_K2 (by decide)) (pow_pos hq₀_pr.pos _))
              hK'_lt_q₀.le (by omega)
        _ = q₀ ^ (2 * e₀ + 11) := by
            rw [← pow_mul, ← pow_add, ← pow_succ]
    exact ⟨A, B, C, hA_pos, hB_pos, hsum, hcop, by omega, hrad_sq_lt⟩

private theorem rpow_49_48_pow96_td (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 + (1 / 48 : ℝ))) ^ (96 : ℕ) = (x ^ 2) ^ 49 := by
  rw [← Real.rpow_natCast (x ^ _) 96, ← Real.rpow_mul hx,
    show (1 + (1 / 48 : ℝ)) * (96 : ℕ) = ((98 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]

/-- **[Block 1 — Theorem 2 (`3 ∤ n` Slice (ii) Total `e₀ ≥ 5` Closure under `EffectiveABC` Alone)]**:
Powered by `not_three_dvd_sigma_M12_feedback` (ZERO `Poly`, ZERO `TruncatedVojta`!):
1. For EVERY `e₀ ≥ 5` (covering BOTH `a = 0` and `a = 1`, including `e₀ = 5, a = 0`!),
   `3 ∤ n` Exact Tier C Slice (ii) has `∃ B : ℕ, n ≤ B`;
2. Under `OchemRaoUpdatedLowerBoundStmt` + `K (1 / 48) ≤ (10 : ℝ) ^ 4`, EVERY `3 ∤ n`
   Exact Tier C Slice (ii) OPN with UNBOUNDED `5 ≤ P.m.factorization q₀` (both `a = 0` and `a = 1`)
   gives `False`! -/
theorem slice_ii_not3_total_finite_of_effective_abc_all_ge_five
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∀ (e₀ : ℕ), 5 ≤ e₀ →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → n ≤ B) ∧
    (OchemRaoUpdatedLowerBoundStmt → K (1 / 48) ≤ (10 : ℝ) ^ 4 →
      ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          5 ≤ P.m.factorization q₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → False) := by
  constructor
  · intro e₀ he5
    set ε : ℝ := 1 / (4 * (e₀ : ℝ) + 22)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨hK_pos, hK⟩ := hABC ε hε_pos
    set Q₀ : ℕ := max (Nat.floor ((K ε) ^ 4)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf h3 htierC P hα1 q₀ hq₀ he_eq hp_dvd ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := he_eq ▸ hp_dvd
    obtain ⟨_, _, _, _, hbranch⟩ :=
      slice_ii_not3_feedback_abc_triple_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
    rw [he_eq] at hbranch
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq₀).one_le
    have hstep : ∀ (m d : ℕ), (1 : ℝ) / 2 + (d : ℝ) * (1 + ε) ≤ 2 * (m : ℝ) →
        (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
          q₀ ^ m < C ∧ (radical (A * B * C)) ^ 2 < q₀ ^ d) → (q₀ : ℝ) < (K ε) ^ 4 := by
      rintro m d hexp ⟨A, B, C, hA, hB, hsum, hcop, hC_gt, hrad_lt⟩
      have habc : (q₀ : ℝ) ^ m < K ε * (radical (A * B * C) : ℝ) ^ (1 + ε) :=
        lt_trans (by exact_mod_cast hC_gt) (hK A B C hA hB hsum hcop)
      have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
      have hrad_r : ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 < (q₀ : ℝ) ^ ((d : ℝ) * (1 + ε)) := by
        have hr2 : (radical (A * B * C) : ℝ) ^ 2 < (q₀ : ℝ) ^ d := by exact_mod_cast hrad_lt
        calc ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2
              = ((radical (A * B * C) : ℝ) ^ 2) ^ (1 + ε) := by
                  rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
                    ← Real.rpow_natCast (radical _ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
                  congr 1; ring
          _ < ((q₀ : ℝ) ^ d) ^ (1 + ε) := Real.rpow_lt_rpow (by positivity) hr2 (by linarith)
          _ = (q₀ : ℝ) ^ ((d : ℝ) * (1 + ε)) := by
                rw [← Real.rpow_natCast (q₀ : ℝ) d, ← Real.rpow_mul hq_pos.le]
      have hq_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < (K ε) ^ 2 := by
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((d : ℝ) * (1 + ε))).le
        calc (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ ((d : ℝ) * (1 + ε))
              = (q₀ : ℝ) ^ ((1 : ℝ) / 2 + (d : ℝ) * (1 + ε)) := (Real.rpow_add hq_pos _ _).symm
          _ ≤ (q₀ : ℝ) ^ (2 * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
          _ = ((q₀ : ℝ) ^ m) ^ 2 := by
                rw [← Real.rpow_natCast (q₀ : ℝ) m, ← Real.rpow_natCast (_ ^ _) 2,
                  ← Real.rpow_mul hq_pos.le, mul_comm]; push_cast; rfl
          _ < (K ε * (radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := hsq
          _ = (K ε) ^ 2 * ((radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := mul_pow _ _ 2
          _ < (K ε) ^ 2 * (q₀ : ℝ) ^ ((d : ℝ) * (1 + ε)) :=
              mul_lt_mul_of_pos_left hrad_r (pow_pos hK_pos 2)
      have hq_sq := pow_lt_pow_left₀ hq_half (by positivity) (by decide : 2 ≠ 0)
      have hL : ((q₀ : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (q₀ : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]; norm_num
      rw [hL, ← pow_mul] at hq_sq; exact hq_sq
    have hq_lt : (q₀ : ℝ) < (K ε) ^ 4 := by
      have he5_r : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he5
      have hmul : (2 * (e₀ : ℝ) + 11) * ε = 1 / 2 := by
        dsimp only [ε]; field_simp [show 4 * (e₀ : ℝ) + 22 ≠ 0 by positivity]; ring
      rcases hbranch with h1 | h2
      · refine hstep (2 * e₀) (2 * e₀ + 8) ?_ h1
        push_cast
        have hlt : (2 * (e₀ : ℝ) + 8) * ε ≤ 1 / 2 := by
          have : (2 * (e₀ : ℝ) + 8) * ε ≤ (2 * (e₀ : ℝ) + 11) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
          linarith
        linarith
      · refine hstep (2 * e₀ + 1) (2 * e₀ + 11) ?_ h2
        push_cast; linarith
    have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le
  · intro hORu hK4 n q₀ hodd hperf h3 htierC P hα1 hq₀ he5 hp_dvd
    set e₀ := P.m.factorization q₀
    set K' := nonGeneratorExcess P q₀
    have hK'_or : 5 ^ (29 - e₀) ≤ K' :=
      ochem_rao_K_prime_not3_lb_td hORu hodd hperf h3 P hα1 hq₀ hp_dvd
    obtain ⟨_, hq7, _, hK'_lt_q₀, hbranch⟩ :=
      slice_ii_not3_feedback_abc_triple_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd (by omega)
    obtain ⟨hK_pos, hK⟩ := hABC (1 / 48 : ℝ) (by norm_num)
    have hK96 : K (1 / 48) ^ 96 ≤ (10 : ℝ) ^ 384 := by
      calc K (1 / 48) ^ 96 ≤ ((10 : ℝ) ^ 4) ^ 96 := pow_le_pow_left₀ hK_pos.le hK4 96
        _ = (10 : ℝ) ^ 384 := by rw [← pow_mul]
    have hq_pow_lt : (q₀ : ℝ) ^ (94 * e₀ - 443) < (10 : ℝ) ^ 384 := by
      have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ q₀)
      have hcore : ∀ (m d : ℕ), 94 * e₀ - 443 + 49 * d ≤ 96 * m →
          (∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
            q₀ ^ m < C ∧ (radical (A * B * C)) ^ 2 < q₀ ^ d) →
          (q₀ : ℝ) ^ (94 * e₀ - 443) < (10 : ℝ) ^ 384 := by
        rintro m d hexp ⟨A, B, C, hA, hB, hsum, hcop, hC_gt, hrad_lt⟩
        have habc : (q₀ : ℝ) ^ m < K (1 / 48) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 48 : ℝ)) :=
          lt_trans (by exact_mod_cast hC_gt) (hK A B C hA hB hsum hcop)
        have h96 := pow_lt_pow_left₀ habc (by positivity) (by decide : 96 ≠ 0)
        refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ (49 * d)) ?_ (by positivity)
        have hrad49 : ((radical (A * B * C) : ℝ) ^ 2) ^ 49 < (q₀ : ℝ) ^ (49 * d) := by
          have hr2 : (radical (A * B * C) : ℝ) ^ 2 < (q₀ : ℝ) ^ d := by exact_mod_cast hrad_lt
          calc ((radical (A * B * C) : ℝ) ^ 2) ^ 49 < ((q₀ : ℝ) ^ d) ^ 49 :=
                pow_lt_pow_left₀ hr2 (by positivity) (by decide)
            _ = (q₀ : ℝ) ^ (49 * d) := by rw [← pow_mul, mul_comm]
        calc (q₀ : ℝ) ^ (94 * e₀ - 443) * (q₀ : ℝ) ^ (49 * d)
              = (q₀ : ℝ) ^ (94 * e₀ - 443 + 49 * d) := (pow_add _ _ _).symm
          _ ≤ (q₀ : ℝ) ^ (96 * m) := pow_le_pow_right₀ hq_ge1 hexp
          _ = ((q₀ : ℝ) ^ m) ^ 96 := by rw [← pow_mul, mul_comm]
          _ < (K (1 / 48) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 48 : ℝ))) ^ 96 := h96
          _ = K (1 / 48) ^ 96 * ((radical (A * B * C) : ℝ) ^ 2) ^ 49 := by
                rw [mul_pow, rpow_49_48_pow96_td _ (Nat.cast_nonneg _)]
          _ < (10 : ℝ) ^ 384 * (q₀ : ℝ) ^ (49 * d) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK96 (by positivity))
                (mul_lt_mul_of_pos_left hrad49 (by positivity))
      rcases hbranch with h1 | h2
      · exact hcore (2 * e₀) (2 * e₀ + 8) (by omega) h1
      · exact hcore (2 * e₀ + 1) (2 * e₀ + 11) (by omega) h2
    by_cases hle27 : e₀ ≤ 27
    · have hquad : 648 ≤ (94 * e₀ - 443) * (29 - e₀) := by
        zify [show 5 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 443 ≤ 94 * e₀ by omega,
          show e₀ ≤ 29 by omega]
        nlinarith
      have hLHS : (10 : ℝ) ^ 384 < (q₀ : ℝ) ^ (94 * e₀ - 443) := by
        have hK'_r : (5 : ℝ) ^ (29 - e₀) ≤ (q₀ : ℝ) := by exact_mod_cast le_trans hK'_or hK'_lt_q₀.le
        calc (10 : ℝ) ^ 384 < (10 : ℝ) ^ 432 := pow_lt_pow_right₀ (by norm_num) (by decide)
          _ = ((10 : ℝ) ^ 2) ^ 216 := by rw [← pow_mul]
          _ < ((5 : ℝ) ^ 3) ^ 216 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
          _ = (5 : ℝ) ^ 648 := by rw [← pow_mul]
          _ ≤ (5 : ℝ) ^ ((94 * e₀ - 443) * (29 - e₀)) := pow_le_pow_right₀ (by norm_num) hquad
          _ = ((5 : ℝ) ^ (29 - e₀)) ^ (94 * e₀ - 443) := by rw [← pow_mul, mul_comm]
          _ ≤ (q₀ : ℝ) ^ (94 * e₀ - 443) := pow_le_pow_left₀ (by positivity) hK'_r _
      exact lt_irrefl _ (lt_trans hLHS hq_pow_lt)
    · have hLHS : (10 : ℝ) ^ 384 < (q₀ : ℝ) ^ (94 * e₀ - 443) := by
        have h7_r : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq7
        calc (10 : ℝ) ^ 384 < ((7 : ℝ) ^ 2) ^ 384 :=
              pow_lt_pow_left₀ (by norm_num : (10 : ℝ) < (7 : ℝ) ^ 2) (by positivity) (by decide)
          _ = (7 : ℝ) ^ 768 := by rw [← pow_mul]
          _ ≤ (7 : ℝ) ^ (94 * e₀ - 443) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (q₀ : ℝ) ^ (94 * e₀ - 443) := pow_le_pow_left₀ (by positivity) h7_r _
      exact lt_irrefl _ (lt_trans hLHS hq_pow_lt)

/-- **[Block 1 — Theorem 3 (Zero-`Poly` `TruncatedVojta` `e₀ = 3, a = 1` `s_{g,12}` Bound)]**:
For `3 ∤ n` Exact Tier C Slice (ii) at `e₀ = 3, a = 1` (`q₀ ∣ P.s`), letting `g := eulerGeneratorCofactor P q₀`,
`s₀ := P.s / q₀`, and `s_{g,12}` the `{r ∈ P.m.primeFactors \ {q₀} | P.m.factorization r = 1}`-part of
`Nat.gcd g s₀`:
1. For every `ε > 0`, `∃ C > 0` such that `(q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * ε) < 4 * C ^ 2 * (s_{g,12} : ℝ) ^ 2`;
2. For every `δ > 0`, `∃ B : ℕ` bounding `n ≤ B` whenever `(s_{g,12} : ℝ) ≤ (q₀ : ℝ) ^ ((3 : ℝ) / 10 - δ)`
   (in particular whenever `s_{g,12} = 1`!). -/
theorem slice_ii_not3_e0_three_a1_vojta_sg12
    (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → q₀ ∣ P.s →
          let g := eulerGeneratorCofactor P q₀
          let s_g12 := ∏ r ∈ (Nat.gcd g (P.s / q₀)).primeFactors.filter
            (fun r ↦ r ∈ P.m.primeFactors.erase q₀ ∧ P.m.factorization r = 1), r
          (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * ε) < 4 * C ^ 2 * (s_g12 : ℝ) ^ 2) ∧
    (∀ δ : ℝ, 0 < δ → ∃ B : ℕ,
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → q₀ ∣ P.s →
          let g := eulerGeneratorCofactor P q₀
          let s_g12 := ∏ r ∈ (Nat.gcd g (P.s / q₀)).primeFactors.filter
            (fun r ↦ r ∈ P.m.primeFactors.erase q₀ ∧ P.m.factorization r = 1), r
          ((s_g12 : ℝ) ≤ (q₀ : ℝ) ^ ((3 : ℝ) / 10 - δ) ∨ s_g12 = 1) → n ≤ B) := by
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → q₀ ∣ P.s →
          let g := eulerGeneratorCofactor P q₀
          let s_g12 := ∏ r ∈ (Nat.gcd g (P.s / q₀)).primeFactors.filter
            (fun r ↦ r ∈ P.m.primeFactors.erase q₀ ∧ P.m.factorization r = 1), r
          (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * ε) < 4 * C ^ 2 * (s_g12 : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨C, hC, hM⟩ := hirzebruch_vojta_opn_master_ineq hTV 3 (by decide) hε
    refine ⟨C, hC, fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd hq_s ↦ ?_⟩
    intro g s_g12
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he3]
    have ha1 : q₀ ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left hq_s _
    have ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun ha2 ↦
      not_lt_of_ge htierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd' ha2)
    have ha_eq1 : (P.s * P.v ^ 2).factorization q₀ = 1 := by
      have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have h1 := (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp ha1
      have h2 : ¬ (2 ≤ (P.s * P.v ^ 2).factorization q₀) := fun h ↦
        ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr h)
      omega
    have hq₀_mod3 : q₀ % 3 = 1 :=
      q0_mod3_eq1_of_not3_ge2_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
    have hfb := (not_three_dvd_sigma_M12_feedback hodd hperf h3 P hα1 hq₀ hp_dvd' hq₀_mod3 ha_le1).2
    rw [he3, ha_eq1, pow_one] at hfb
    set s₀ := P.s / q₀
    have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hq_s) hq₀_pr.pos
    have hrad_p1 : radical (P.p + 1) ≤ 2 * q₀ * radical (s₀ * P.v) := by
      refine radical_le_of_prime_dvd_td
        (mul_pos (mul_pos (by decide) hq₀_pr.pos) (radical_pos_td _)) fun r hr hd ↦ ?_
      rw [p_add_one_eq_td P hα1, ← Nat.mul_div_cancel' hq_s] at hd
      have hrad_of : ∀ x, r ∣ x → x ∣ s₀ * P.v → r ∣ radical (s₀ * P.v) := fun x hrx hxm ↦
        Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hs₀_pos.ne' P.hv_pos.ne')).mpr
          ⟨hr, dvd_trans hrx hxm⟩)
      rcases hr.dvd_mul.mp hd with h1 | hv2
      · rcases hr.dvd_mul.mp h1 with h2 | hqs
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
        · rcases hr.dvd_mul.mp hqs with hqd | hs₀d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqd _) _
          · exact dvd_mul_of_dvd_right (hrad_of s₀ hs₀d (dvd_mul_right s₀ P.v)) _
      · exact dvd_mul_of_dvd_right (hrad_of P.v (hr.dvd_of_dvd_pow hv2) (dvd_mul_left P.v s₀)) _
    have htv := (hM n P q₀ hα1 hq₀ he3 hp_dvd).1
    have hg_eq : g = σ 1 (q₀ ^ 6) / P.p := by unfold g eulerGeneratorCofactor; rw [he3]
    rw [← hg_eq] at htv
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hstep1 : (q₀ : ℝ) ^ (4 - ε) ≤ 2 * C * ((radical g : ℝ) * (radical (s₀ * P.v) : ℝ)) := by
      refine le_of_mul_le_mul_left ?_ hq_pos
      have hL : (q₀ : ℝ) * (q₀ : ℝ) ^ (4 - ε) = (q₀ : ℝ) ^ ((2 * (3 : ℕ) : ℝ) - 1 - ε) := by
        calc (q₀ : ℝ) * (q₀ : ℝ) ^ (4 - ε)
              = (q₀ : ℝ) ^ (1 : ℝ) * (q₀ : ℝ) ^ (4 - ε) := by rw [Real.rpow_one]
          _ = (q₀ : ℝ) ^ (1 + (4 - ε)) := (Real.rpow_add hq_pos _ _).symm
          _ = (q₀ : ℝ) ^ ((2 * (3 : ℕ) : ℝ) - 1 - ε) := by congr 1; push_cast; ring
      rw [hL]
      calc (q₀ : ℝ) ^ ((2 * (3 : ℕ) : ℝ) - 1 - ε)
            ≤ C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) := htv
        _ ≤ C * (radical g : ℝ) * (2 * (q₀ : ℝ) * (radical (s₀ * P.v) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hrad_p1) (by positivity)
        _ = (q₀ : ℝ) * (2 * C * ((radical g : ℝ) * (radical (s₀ * P.v) : ℝ))) := by ring
    have hsq := pow_le_pow_left₀ (by positivity) hstep1 2
    have hK'10 : 4 * (nonGeneratorExcess P q₀) ^ 10 < q₀ ^ 4 :=
      (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.2.2.2.2.2.1 he3
    set K' := nonGeneratorExcess P q₀
    have hK'_pos : (0 : ℝ) < (K' : ℝ) := by
      have := (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.1
      exact_mod_cast (by omega : 0 < K')
    have hK'6 : (K' : ℝ) ^ 6 < (q₀ : ℝ) ^ ((12 : ℝ) / 5) := by
      have h10 : (K' : ℝ) ^ 10 < (q₀ : ℝ) ^ 4 := by
        have hc : 4 * (K' : ℝ) ^ 10 < (q₀ : ℝ) ^ 4 := by exact_mod_cast hK'10
        linarith [pow_pos hK'_pos 10]
      have hr := Real.rpow_lt_rpow (by positivity) h10 (by norm_num : (0 : ℝ) < 3 / 5)
      rw [← Real.rpow_natCast (K' : ℝ) 10, ← Real.rpow_mul hK'_pos.le,
        ← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_mul hq_pos.le] at hr
      have hL : ((10 : ℕ) : ℝ) * (3 / 5 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
      have hR : ((4 : ℕ) : ℝ) * (3 / 5 : ℝ) = (12 : ℝ) / 5 := by norm_num
      rw [hL, Real.rpow_natCast, hR] at hr; exact hr
    have hs_g12_pos : (0 : ℝ) < (s_g12 : ℝ) := by
      have : 0 < s_g12 := Finset.prod_pos fun r hr ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
      exact_mod_cast this
    refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((42 : ℝ) / 5)).le
    have hL_eq : (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * ε) * (q₀ : ℝ) ^ ((42 : ℝ) / 5) =
        (q₀ : ℝ) * ((q₀ : ℝ) ^ (4 - ε)) ^ 2 := by
      calc (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * ε) * (q₀ : ℝ) ^ ((42 : ℝ) / 5)
            = (q₀ : ℝ) ^ (1 + (4 - ε) * ((2 : ℕ) : ℝ)) := by
                rw [← Real.rpow_add hq_pos]; congr 1; push_cast; ring
        _ = (q₀ : ℝ) ^ (1 : ℝ) * (q₀ : ℝ) ^ ((4 - ε) * ((2 : ℕ) : ℝ)) := Real.rpow_add hq_pos _ _
        _ = (q₀ : ℝ) * ((q₀ : ℝ) ^ (4 - ε)) ^ 2 := by
              rw [Real.rpow_one, Real.rpow_mul hq_pos.le, Real.rpow_natCast]
    have hR_eq : (q₀ : ℝ) ^ 6 * (q₀ : ℝ) ^ ((12 : ℝ) / 5) = (q₀ : ℝ) ^ ((42 : ℝ) / 5) := by
      rw [← Real.rpow_natCast (q₀ : ℝ) 6, ← Real.rpow_add hq_pos]; congr 1; norm_num
    rw [hL_eq]
    calc (q₀ : ℝ) * ((q₀ : ℝ) ^ (4 - ε)) ^ 2
          ≤ (q₀ : ℝ) * (2 * C * ((radical g : ℝ) * (radical (s₀ * P.v) : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hq_pos.le
      _ = 4 * C ^ 2 * ((q₀ : ℝ) * ((radical g : ℝ) * (radical (s₀ * P.v) : ℝ)) ^ 2) := by ring
      _ ≤ 4 * C ^ 2 * ((q₀ : ℝ) ^ 6 * (s_g12 : ℝ) ^ 2 * (K' : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hfb) (by positivity)
      _ < 4 * C ^ 2 * ((q₀ : ℝ) ^ 6 * (s_g12 : ℝ) ^ 2 * (q₀ : ℝ) ^ ((12 : ℝ) / 5)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hK'6 (by positivity)) (by positivity)
      _ = (4 * C ^ 2 * (s_g12 : ℝ) ^ 2) * (q₀ : ℝ) ^ ((42 : ℝ) / 5) := by rw [← hR_eq]; ring
  refine ⟨hpart1, fun δ hδ ↦ ?_⟩
  set δ' : ℝ := min δ (1 / 10)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨C, hC, hbd⟩ := hpart1 (δ' / 2) (by linarith)
  set Q₀ : ℕ := max (Nat.floor ((4 * C ^ 2) ^ (1 / δ'))) 1
  set R : ℕ := 9 * Q₀ ^ (2 * 3 + 4)
  refine ⟨(R ^ R) ^ 2, fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd hq_s hcond ↦ ?_⟩
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
  set s_g12 := ∏ r ∈ (Nat.gcd (eulerGeneratorCofactor P q₀) (P.s / q₀)).primeFactors.filter
    (fun r ↦ r ∈ P.m.primeFactors.erase q₀ ∧ P.m.factorization r = 1), r
  have hs_bd : (s_g12 : ℝ) ≤ (q₀ : ℝ) ^ ((3 : ℝ) / 10 - δ') := by
    rcases hcond with hle | h1
    · exact hle.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 10 : ℝ)]))
    · rw [h1, Nat.cast_one]
      have hexp : (0 : ℝ) ≤ (3 : ℝ) / 10 - δ' := by linarith [min_le_right δ (1 / 10 : ℝ)]
      exact Real.one_le_rpow hq_ge1 hexp
  have hmain := hbd n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd hq_s
  have hq_δ' : (q₀ : ℝ) ^ δ' ≤ 4 * C ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((3 : ℝ) / 5 - 2 * δ'))
    have hL : (q₀ : ℝ) ^ δ' * (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * δ') =
        (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * (δ' / 2)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    have hs_sq : (s_g12 : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ ((3 : ℝ) / 5 - 2 * δ') := by
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_bd 2
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le] at h2
      rwa [show ((3 : ℝ) / 10 - δ') * ((2 : ℕ) : ℝ) = (3 : ℝ) / 5 - 2 * δ' by push_cast; ring] at h2
    rw [hL]
    exact hmain.le.trans (mul_le_mul_of_nonneg_left hs_sq (by positivity))
  have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor (rpow_le_to_base_td hq_pos hδ' hq_δ')) (le_max_left _ _)
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ (he3 ▸ hp_dvd) hq₀_le he3.le

private theorem four_term_slice_ii_not3_setup_td
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀)
    {c C : ℝ} (hc : 1 < c) (hC : 0 < C)
    {P_exc : MvPolynomial (Fin 2) ℚ}
    (hM4_bd : ∀ x₀ x₁ x₂ x₃ : ℤ, x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 →
      x₀ + x₁ + x₂ + x₃ = 0 → x₀ + x₁ ≠ 0 → x₀ + x₂ ≠ 0 → x₀ + x₃ ≠ 0 →
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) P_exc ≠ 0 →
      (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) : ℝ) ≤
        C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c)
    (hP_nz : let e₀ := P.m.factorization q₀; let g := eulerGeneratorCofactor P q₀
      MvPolynomial.aeval (fun i : Fin 2 ↦
        if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)
        else (-1 : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) P_exc ≠ 0) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    let K' := nonGeneratorExcess P q₀
    a ≤ 1 ∧ q₀ % 3 = 1 ∧ 7 ≤ q₀ ∧
    ((q₀ : ℝ) ^ (4 * e₀ + 2) <
      C ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 4 - a) * (K' : ℝ) ^ 5) ^ c) := by
  intro e₀ a K'
  have hm_odd := m_odd_td hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd := odd_of_dvd_odd_td hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_mod3 : q₀ % 3 = 1 :=
    q0_mod3_eq1_of_not3_ge2_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd he2
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have ha_le1 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun ha2 ↦
    not_lt_of_ge htierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2)
  have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le : a ≤ 1 := by
    by_contra hgt
    exact ha_le1 ((hq₀_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr (by omega))
  set g := eulerGeneratorCofactor P q₀
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hsum_nat : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
    hcof.2.2.2.2.2.2.2.2.2.1
  have hgq_ge1 : 1 ≤ g * (q₀ - 1) := mul_pos hg_pos (by omega)
  set x₀ : ℤ := ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ)
  set x₁ : ℤ := ((g * (q₀ - 1) : ℕ) : ℤ)
  set x₂ : ℤ := -1
  set x₃ : ℤ := -((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℤ)
  have hx₀_ne : x₀ ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero _ hq₀_pr.ne_zero)
  have hx₁_ne : x₁ ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hx₂_ne : x₂ ≠ 0 := by decide
  have hx₃_ne : x₃ ≠ 0 := neg_ne_zero.mpr (Int.natCast_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hg_pos.ne') (by omega))
      P.hs_pos.ne') (pow_ne_zero 2 P.hv_pos.ne')))
  have hgcd1 : Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 := by
    have : x₂.natAbs = 1 := rfl
    rw [this, Nat.gcd_one_left, Nat.gcd_one_right, Nat.gcd_one_right]
  have hsum_z : x₀ + x₁ + x₂ + x₃ = 0 := by
    have hz : ((g * (q₀ - 1) - 1 : ℕ) : ℤ) + ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) =
        ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℤ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_sub hgq_ge1, Nat.cast_one] at hz
    dsimp only [x₀, x₁, x₂, x₃]; linarith
  have hx01 : x₀ + x₁ ≠ 0 := by
    have h0 : (0 : ℤ) < x₀ := Int.natCast_pos.mpr (pow_pos hq₀_pr.pos _)
    have h1 : (0 : ℤ) < x₁ := Int.natCast_pos.mpr (by omega)
    linarith
  have hx02 : x₀ + x₂ ≠ 0 := by
    have h2 : (2 : ℤ) ≤ x₀ := by
      have : 2 ≤ q₀ ^ (2 * e₀ + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) q₀)
      dsimp only [x₀]; exact_mod_cast this
    dsimp only [x₂]; linarith
  have hx03 : x₀ + x₃ ≠ 0 := by
    have h12 : (2 : ℤ) ≤ x₁ := by
      have : 2 ≤ g * (q₀ - 1) := (by decide : 2 ≤ 1 * 6).trans (Nat.mul_le_mul hg_pos (by omega))
      dsimp only [x₁]; exact_mod_cast this
    dsimp only [x₂] at hsum_z; linarith
  have haeval_eq :
      (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) =
      (fun i : Fin 2 ↦
        if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)
        else (-1 : ℚ) / (q₀ : ℚ) ^ (2 * e₀ + 1)) := by
    funext i; dsimp only [x₀, x₁, x₂]; split_ifs <;> push_cast <;> rfl
  have hbd := hM4_bd x₀ x₁ x₂ x₃ hx₀_ne hx₁_ne hx₂_ne hx₃_ne hgcd1 hsum_z hx01 hx02 hx03
    (haeval_eq ▸ hP_nz)
  set s₀ := P.s / q₀ ^ a
  have hq₀a_dvd_s : q₀ ^ a ∣ P.s := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      have hq_sv2 : q₀ ∣ P.s * P.v ^ 2 :=
        (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mpr (by omega)
      exact (hq₀_pr.dvd_mul.mp hq_sv2).resolve_right fun hv2 ↦
        ha_le1 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq₀_pr.dvd_of_dvd_pow hv2) 2) P.s)
  have hs_eq : q₀ ^ a * s₀ = P.s := Nat.mul_div_cancel' hq₀a_dvd_s
  have hs₀_pos : 0 < s₀ := Nat.div_pos (Nat.le_of_dvd P.hs_pos hq₀a_dvd_s) (pow_pos hq₀_pr.pos a)
  have h2_dvd_q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hrad_le : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤
      q₀ * (q₀ - 1) * radical (g * s₀ * P.v) := by
    refine radical_le_of_prime_dvd_td
      (mul_pos (mul_pos hq₀_pr.pos (by omega)) (radical_pos_td _)) fun r hr hd ↦ ?_
    have hgsv_pos : 0 < g * s₀ * P.v := mul_pos (mul_pos hg_pos hs₀_pos) P.hv_pos
    have hrad_of : ∀ x, r ∣ x → x ∣ g * s₀ * P.v → r ∣ radical (g * s₀ * P.v) := fun x hrx hxm ↦
      Finset.dvd_prod_of_mem id ((Nat.mem_primeFactors_of_ne_zero hgsv_pos.ne').mpr ⟨hr, dvd_trans hrx hxm⟩)
    have hnat : x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs =
        q₀ ^ (2 * e₀ + 1) * (g * (q₀ - 1)) * 1 * (2 * g * (q₀ - 1) * (q₀ ^ a * s₀) * P.v ^ 2) := by
      dsimp only [x₀, x₁, x₂, x₃]
      simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one, hs_eq]
    rw [hnat, mul_one] at hd
    rcases hr.dvd_mul.mp hd with h1 | h3'
    · rcases hr.dvd_mul.mp h1 with hq | hgq1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hq) _) _
      · rcases hr.dvd_mul.mp hgq1 with hgd | hq1d
        · exact dvd_mul_of_dvd_right (hrad_of g hgd ⟨s₀ * P.v, by ring⟩) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
    · rcases hr.dvd_mul.mp h3' with h4 | hv2
      · rcases hr.dvd_mul.mp h4 with h5 | hqs
        · rcases hr.dvd_mul.mp h5 with h6 | hq1d
          · rcases hr.dvd_mul.mp h6 with h2d | hgd
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2d h2_dvd_q1) _) _
            · exact dvd_mul_of_dvd_right (hrad_of g hgd ⟨s₀ * P.v, by ring⟩) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _
        · rcases hr.dvd_mul.mp hqs with hqa | hs₀d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hqa) _) _
          · exact dvd_mul_of_dvd_right (hrad_of s₀ hs₀d ⟨g * P.v, by ring⟩) _
      · exact dvd_mul_of_dvd_right (hrad_of P.v (hr.dvd_of_dvd_pow hv2) ⟨g * s₀, by ring⟩) _
  have hfb := (not_three_dvd_sigma_M12_feedback hodd hperf h3 P hα1 hq₀ hp_dvd hq₀_mod3 ha_le1).1
  have hrad_sq_lt : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs)) ^ 2 <
      q₀ ^ (2 * e₀ + 4 - a) * K' ^ 5 := by
    refine Nat.lt_of_mul_lt_mul_left (a := q₀ ^ a) ?_
    calc q₀ ^ a * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs)) ^ 2
          ≤ q₀ ^ a * (q₀ * (q₀ - 1) * radical (g * s₀ * P.v)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le 2)
      _ = q₀ ^ 2 * (q₀ - 1) ^ 2 * (q₀ ^ a * (radical (g * s₀ * P.v)) ^ 2) := by ring
      _ < q₀ ^ 2 * q₀ ^ 2 * (q₀ ^ (2 * e₀) * K' ^ 5) :=
          Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (pow_pos hq₀_pr.pos 2))
            hfb (mul_pos (pow_pos hq₀_pr.pos _) (pow_pos (radical_pos_td _) 2))
      _ = q₀ ^ a * (q₀ ^ (2 * e₀ + 4 - a) * K' ^ 5) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add,
            show 2 + 2 + 2 * e₀ = a + (2 * e₀ + 4 - a) by omega]
  have hx0_le : (q₀ : ℝ) ^ (2 * e₀ + 1) ≤
      C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c := by
    have hnat : q₀ ^ (2 * e₀ + 1) ≤ max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) := by
      have : x₀.natAbs = q₀ ^ (2 * e₀ + 1) := by dsimp only [x₀]; exact Int.natAbs_natCast _
      rw [← this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans (by exact_mod_cast hnat) hbd
  have hsq := pow_le_pow_left₀ (by positivity) hx0_le 2
  have hrad_r : ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 2 <
      ((q₀ : ℝ) ^ (2 * e₀ + 4 - a) * (K' : ℝ) ^ 5) ^ c := by
    have hr2 : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ 2 <
        (q₀ : ℝ) ^ (2 * e₀ + 4 - a) * (K' : ℝ) ^ 5 := by exact_mod_cast hrad_sq_lt
    calc ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 2
          = ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ 2) ^ c := by
              rw [← Real.rpow_natCast (_ ^ c) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
                ← Real.rpow_natCast (radical _ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
              congr 1; ring
      _ < ((q₀ : ℝ) ^ (2 * e₀ + 4 - a) * (K' : ℝ) ^ 5) ^ c :=
          Real.rpow_lt_rpow (by positivity) hr2 (by linarith)
  refine ⟨ha_le, hq₀_mod3, hq₀_ge7, ?_⟩
  calc (q₀ : ℝ) ^ (4 * e₀ + 2)
        = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 2 := by rw [← pow_mul, show (2 * e₀ + 1) * 2 = 4 * e₀ + 2 by ring]
    _ ≤ (C * (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 2 := hsq
    _ = C ^ 2 * ((radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ^ c) ^ 2 := mul_pow _ _ 2
    _ < C ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 4 - a) * (K' : ℝ) ^ 5) ^ c :=
        mul_lt_mul_of_pos_left hrad_r (pow_pos hC 2)

/-- **[Block 1 — Theorem 4 (`MinimalFourTermException` + `TruncatedVojta` `e₀ ∈ {2, 3}` Closure)]**:
Under `MinimalFourTermExceptionStmt` (+ `TruncatedVojtaSigmaSurfaceStmt` for the `P.s` bound at
`e₀ = 3, a = 0`), off the fixed nonzero plane curve `P_exc(g(q₀-1)/q₀^{2e₀+1}, -1/q₀^{2e₀+1}) = 0`:
1. **`e₀ = 3, a = 1` (`q₀ ∣ P.s`)**: 100% FINITE (`c = 13 / 11`, `(q₀ : ℝ) ^ (1 / 2) < C`);
2. **`e₀ = 2, a = 1` (`q₀ ∣ P.s`)**: 100% FINITE (`c = 14 / 13`, `(q₀ : ℝ) ^ (1 / 3) < C`);
3. **`e₀ = 3, a = 0`**: FINITE for ALL `K' ≤ q₀ ^ (4/5 - δ)`, hence ALL `g ≥ 2 * q₀ ^ (2/5 + 2*δ)`,
   AND ALL `P.s ≤ q₀ ^ (18/5 - 3*δ)` (when coupled with `TruncatedVojta`);
4. **`e₀ = 2, a = 0`**: FINITE for ALL `K' ≤ q₀ ^ (2/5 - δ)`, hence ALL `g ≥ 2 * q₀ ^ (6/5 + 2*δ)`. -/
theorem slice_ii_not3_e0_two_three_minimal_four_term
    (hM4 : MinimalFourTermExceptionStmt) (hTV : TruncatedVojtaSigmaSurfaceStmt) :
    -- (1) `e₀ = 3, a = 1`: 100% finite (`c = 13/11`, `q₀^(1/2) < C`)
    (∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ) (B : ℕ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → q₀ ∣ P.s →
          let g := eulerGeneratorCofactor P q₀
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 7
            else (-1 : ℚ) / (q₀ : ℚ) ^ 7) P_exc ≠ 0 →
          (q₀ : ℝ) ^ ((1 : ℝ) / 2) < C ∧ n ≤ B) ∧
    -- (2) `e₀ = 2, a = 1`: 100% finite (`c = 14/13`, `q₀^(1/3) < C`)
    (∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ) (B : ℕ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) → q₀ ∣ P.s →
          let g := eulerGeneratorCofactor P q₀
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 5
            else (-1 : ℚ) / (q₀ : ℚ) ^ 5) P_exc ≠ 0 →
          (q₀ : ℝ) ^ ((1 : ℝ) / 3) < C ∧ n ≤ B) ∧
    -- (3) `e₀ = 3, a = 0`: `K' ≤ q₀^(4/5 - δ)` ∨ `g ≥ 2 q₀^(2/5 + 2δ)` ∨ `P.s ≤ q₀^(18/5 - 3δ)`
    (∀ δ : ℝ, 0 < δ → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (B : ℕ), P_exc ≠ 0 ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 3 → P.p ∣ σ 1 (q₀ ^ 6) → ¬ (q₀ ∣ P.s * P.v ^ 2) →
          let g := eulerGeneratorCofactor P q₀
          let K' := nonGeneratorExcess P q₀
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 7
            else (-1 : ℚ) / (q₀ : ℚ) ^ 7) P_exc ≠ 0 →
          ((K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ) ∨
           2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ) ≤ (g : ℝ) ∨
           (P.s : ℝ) ≤ (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ)) → n ≤ B) ∧
    -- (4) `e₀ = 2, a = 0`: `K' ≤ q₀^(2/5 - δ)` ∨ `g ≥ 2 q₀^(6/5 + 2δ)`
    (∀ δ : ℝ, 0 < δ → ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (B : ℕ), P_exc ≠ 0 ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.s * P.v ^ 2) →
          let g := eulerGeneratorCofactor P q₀
          let K' := nonGeneratorExcess P q₀
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then ((g * (q₀ - 1) : ℕ) : ℚ) / (q₀ : ℚ) ^ 5
            else (-1 : ℚ) / (q₀ : ℚ) ^ 5) P_exc ≠ 0 →
          ((K' : ℝ) ≤ (q₀ : ℝ) ^ ((2 : ℝ) / 5 - δ) ∨
           2 * (q₀ : ℝ) ^ ((6 : ℝ) / 5 + 2 * δ) ≤ (g : ℝ)) → n ≤ B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `e₀ = 3, a = 1`, `c = 13 / 11`
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 (13 / 11 : ℝ) (by norm_num)
    set Q₀ : ℕ := max (Nat.floor (C ^ 2)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 3 + 4)
    refine ⟨P_exc, C, (R ^ R) ^ 2, hP_ne, hC,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd hq_s hP_nz ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he3]
    have ha1 : q₀ ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left hq_s _
    obtain ⟨ha_le, _, _, hcore⟩ :=
      four_term_slice_ii_not3_setup_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
        (by norm_num : (1 : ℝ) < 13 / 11) hC hbd (by simpa only [he3] using hP_nz)
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have ha_eq1 : (P.s * P.v ^ 2).factorization q₀ = 1 := by
      have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have := (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp ha1; omega
    rw [he3, ha_eq1] at hcore
    have hK'10 : 4 * (nonGeneratorExcess P q₀) ^ 10 < q₀ ^ 4 :=
      (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.2.2.2.2.2.1 he3
    have hK'5 : ((nonGeneratorExcess P q₀ : ℝ) ^ 5) < (q₀ : ℝ) ^ 2 := by
      have hc : (nonGeneratorExcess P q₀ : ℝ) ^ 10 < (q₀ : ℝ) ^ 4 := by
        have h' : 4 * (nonGeneratorExcess P q₀ : ℝ) ^ 10 < (q₀ : ℝ) ^ 4 := by exact_mod_cast hK'10
        linarith [pow_nonneg (Nat.cast_nonneg (nonGeneratorExcess P q₀) : (0 : ℝ) ≤ _) 10]
      nlinarith [pow_nonneg (Nat.cast_nonneg (nonGeneratorExcess P q₀) : (0 : ℝ) ≤ _) 5,
        pow_nonneg (Nat.cast_nonneg q₀ : (0 : ℝ) ≤ _) 2]
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq14 : (q₀ : ℝ) ^ 14 < C ^ 2 * (q₀ : ℝ) ^ 13 := by
      have hmul : (q₀ : ℝ) ^ 9 * (nonGeneratorExcess P q₀ : ℝ) ^ 5 < (q₀ : ℝ) ^ 11 := by
        calc (q₀ : ℝ) ^ 9 * (nonGeneratorExcess P q₀ : ℝ) ^ 5 < (q₀ : ℝ) ^ 9 * (q₀ : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_left hK'5 (pow_pos hq_pos 9)
          _ = (q₀ : ℝ) ^ 11 := by ring
      have hrp : ((q₀ : ℝ) ^ 9 * (nonGeneratorExcess P q₀ : ℝ) ^ 5) ^ (13 / 11 : ℝ) < (q₀ : ℝ) ^ 13 := by
        calc ((q₀ : ℝ) ^ 9 * (nonGeneratorExcess P q₀ : ℝ) ^ 5) ^ (13 / 11 : ℝ)
              < ((q₀ : ℝ) ^ 11) ^ (13 / 11 : ℝ) :=
                Real.rpow_lt_rpow (by positivity) hmul (by norm_num)
          _ = (q₀ : ℝ) ^ 13 := by
                rw [← Real.rpow_natCast (q₀ : ℝ) 11, ← Real.rpow_mul hq_pos.le,
                  show ((11 : ℕ) : ℝ) * (13 / 11 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact lt_trans (by simpa only [show 4 * 3 + 2 = 14 by decide, show 2 * 3 + 4 - 1 = 9 by decide] using hcore)
        (mul_lt_mul_of_pos_left hrp (pow_pos hC 2))
    have hq_lt : (q₀ : ℝ) < C ^ 2 := by
      refine lt_of_mul_lt_mul_right (a := (q₀ : ℝ) ^ 13) ?_ (by positivity)
      rwa [← pow_succ']
    have hq_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < C := by
      have h := Real.rpow_lt_rpow hq_pos.le hq_lt (by norm_num : (0 : ℝ) < 1 / 2)
      rwa [← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact ⟨hq_half, alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd'
      (le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)) he3.le⟩
  · -- Part 2: `e₀ = 2, a = 1`, `c = 14 / 13`
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 (14 / 13 : ℝ) (by norm_num)
    set Q₀ : ℕ := max (Nat.floor (C ^ 3)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 2 + 4)
    refine ⟨P_exc, C, (R ^ R) ^ 2, hP_ne, hC,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he2 hp_dvd hq_s hP_nz ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he2]
    have ha1 : q₀ ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left hq_s _
    obtain ⟨ha_le, _, _, hcore⟩ :=
      four_term_slice_ii_not3_setup_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
        (by norm_num : (1 : ℝ) < 14 / 13) hC hbd (by simpa only [he2] using hP_nz)
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have ha_eq1 : (P.s * P.v ^ 2).factorization q₀ = 1 := by
      have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      have := (hq₀_pr.dvd_iff_one_le_factorization hsv2_pos.ne').mp ha1; omega
    rw [he2, ha_eq1] at hcore
    have hK'6 : 3 * (nonGeneratorExcess P q₀) ^ 6 < q₀ ^ 2 :=
      (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.2.2.2.2.1 he2
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hK'_pos : (0 : ℝ) < (nonGeneratorExcess P q₀ : ℝ) := by
      have := (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.1
      exact_mod_cast (by omega : 0 < nonGeneratorExcess P q₀)
    have hK'5 : (nonGeneratorExcess P q₀ : ℝ) ^ 5 < (q₀ : ℝ) ^ ((5 : ℝ) / 3) := by
      have h6 : (nonGeneratorExcess P q₀ : ℝ) ^ 6 < (q₀ : ℝ) ^ 2 := by
        have hc : 3 * (nonGeneratorExcess P q₀ : ℝ) ^ 6 < (q₀ : ℝ) ^ 2 := by exact_mod_cast hK'6
        linarith [pow_pos hK'_pos 6]
      have hr := Real.rpow_lt_rpow (by positivity) h6 (by norm_num : (0 : ℝ) < 5 / 6)
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hK'_pos.le,
        ← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq_pos.le] at hr
      have hL : ((6 : ℕ) : ℝ) * (5 / 6 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      have hR : ((2 : ℕ) : ℝ) * (5 / 6 : ℝ) = (5 : ℝ) / 3 := by norm_num
      rw [hL, Real.rpow_natCast, hR] at hr; exact hr
    have hq10 : (q₀ : ℝ) ^ 10 < C ^ 2 * (q₀ : ℝ) ^ ((28 : ℝ) / 3) := by
      have hmul : (q₀ : ℝ) ^ 7 * (nonGeneratorExcess P q₀ : ℝ) ^ 5 < (q₀ : ℝ) ^ ((26 : ℝ) / 3) := by
        calc (q₀ : ℝ) ^ 7 * (nonGeneratorExcess P q₀ : ℝ) ^ 5
              < (q₀ : ℝ) ^ 7 * (q₀ : ℝ) ^ ((5 : ℝ) / 3) := mul_lt_mul_of_pos_left hK'5 (pow_pos hq_pos 7)
          _ = (q₀ : ℝ) ^ ((26 : ℝ) / 3) := by
                rw [← Real.rpow_natCast (q₀ : ℝ) 7, ← Real.rpow_add hq_pos]; congr 1; norm_num
      have hrp : ((q₀ : ℝ) ^ 7 * (nonGeneratorExcess P q₀ : ℝ) ^ 5) ^ (14 / 13 : ℝ) <
          (q₀ : ℝ) ^ ((28 : ℝ) / 3) := by
        calc ((q₀ : ℝ) ^ 7 * (nonGeneratorExcess P q₀ : ℝ) ^ 5) ^ (14 / 13 : ℝ)
              < ((q₀ : ℝ) ^ ((26 : ℝ) / 3)) ^ (14 / 13 : ℝ) :=
                Real.rpow_lt_rpow (by positivity) hmul (by norm_num)
          _ = (q₀ : ℝ) ^ ((28 : ℝ) / 3) := by rw [← Real.rpow_mul hq_pos.le]; congr 1; norm_num
      exact lt_trans (by simpa only [show 4 * 2 + 2 = 10 by decide, show 2 * 2 + 4 - 1 = 7 by decide] using hcore)
        (mul_lt_mul_of_pos_left hrp (pow_pos hC 2))
    have hq_23 : (q₀ : ℝ) ^ ((2 : ℝ) / 3) < C ^ 2 := by
      refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((28 : ℝ) / 3)).le
      rwa [← Real.rpow_add hq_pos, show (2 : ℝ) / 3 + 28 / 3 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hq_13 : (q₀ : ℝ) ^ ((1 : ℝ) / 3) < C := by
      have h := Real.rpow_lt_rpow (by positivity) hq_23 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le] at h
      rwa [show ((2 : ℝ) / 3) * (1 / 2) = 1 / 3 by norm_num,
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hq_lt : (q₀ : ℝ) < C ^ 3 := by
      have h := pow_lt_pow_left₀ hq_13 (by positivity) (by decide : 3 ≠ 0)
      rwa [← Real.rpow_natCast (_ ^ _) 3, ← Real.rpow_mul hq_pos.le,
        show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
    exact ⟨hq_13, alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd'
      (le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)) he2.le⟩
  · -- Part 3: `e₀ = 3, a = 0`
    intro δ hδ
    set δ₁ : ℝ := min δ (1 / 2)
    have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
    set c : ℝ := 1 + δ₁ / 4
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 c (by dsimp only [c]; linarith)
    obtain ⟨C_tv, hC_tv, hM_tv⟩ := hirzebruch_vojta_opn_master_ineq hTV 3 (by decide) (by linarith : 0 < δ / 4)
    set Q₁ : ℕ := max (Nat.floor ((C ^ 2) ^ (1 / δ₁))) 1
    set Q₂ : ℕ := max (Nat.floor ((16 * C_tv ^ 2) ^ (2 / δ))) 1
    set Q₀ : ℕ := max Q₁ Q₂
    set R : ℕ := 9 * Q₀ ^ (2 * 3 + 4)
    refine ⟨P_exc, (R ^ R) ^ 2, hP_ne,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he3 hp_dvd ha0 hP_nz hcond ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he3]
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    set g := eulerGeneratorCofactor P q₀
    set K' := nonGeneratorExcess P q₀
    have hg_pos_nat : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd').1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
    have hK'_of_g : 2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ) ≤ (g : ℝ) →
        (K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ) := fun hg_ge ↦ by
      have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
        ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.2.2.1
          (not_lt_of_ge htierC)).2
      have hgK2 : g * K' ^ 2 < 2 * q₀ ^ 2 := by
        have hq2 := hq₀_pr.two_le
        refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
        calc (q₀ - 1) * (g * K' ^ 2) = (q₀ - 1) * g * K' ^ 2 := by ring
          _ < q₀ ^ 3 := hpinch
          _ = q₀ * q₀ ^ 2 := by ring
          _ ≤ (2 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
      have hsq_lt : (K' : ℝ) ^ 2 < ((q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ)) ^ 2 := by
        refine lt_of_mul_lt_mul_left (a := 2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ)) ?_ (by positivity)
        have hR : 2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ) * ((q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ)) ^ 2 =
            2 * (q₀ : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le, mul_assoc,
            ← Real.rpow_add hq_pos,
            show ((2 : ℝ) / 5 + 2 * δ) + ((4 : ℝ) / 5 - δ) * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
              push_cast; ring, Real.rpow_natCast]
        rw [hR]
        calc 2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ) * (K' : ℝ) ^ 2
              ≤ (g : ℝ) * (K' : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hg_ge (sq_nonneg _)
          _ < 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hgK2
      nlinarith [Real.rpow_nonneg hq_pos.le ((4 : ℝ) / 5 - δ)]
    have hK'_or_small : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ) ∨ q₀ ≤ Q₂ := by
      rcases hcond with hK_bd | hg_bd | hs_bd
      · exact Or.inl hK_bd
      · exact Or.inl (hK'_of_g hg_bd)
      · by_cases hbig : 16 * C_tv ^ 2 ≤ (q₀ : ℝ) ^ (δ / 2)
        · left; apply hK'_of_g
          have hmtv := (hM_tv n P q₀ hα1 hq₀ he3 hp_dvd).2.2
          have hg_eq : g = σ 1 (q₀ ^ 6) / P.p := by unfold g eulerGeneratorCofactor; rw [he3]
          rw [← hg_eq] at hmtv
          have hradg_le : (radical g : ℝ) ≤ (g : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hg_pos_nat (radical_dvd_self hg_pos_nat.ne').1
          have h1 : (q₀ : ℝ) ^ ((4 : ℝ) - δ / 2) ≤ 8 * C_tv ^ 2 * (g : ℝ) * (P.s : ℝ) := by
            refine le_of_mul_le_mul_right ?_ hg_pos
            calc (q₀ : ℝ) ^ ((4 : ℝ) - δ / 2) * (g : ℝ)
                  = (q₀ : ℝ) ^ ((2 * (3 : ℕ) : ℝ) - 2 - 2 * (δ / 4)) * (g : ℝ) := by
                      congr 2; push_cast; ring
              _ ≤ 8 * C_tv ^ 2 * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmtv
              _ ≤ 8 * C_tv ^ 2 * (g : ℝ) ^ 2 * (P.s : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (Nat.cast_nonneg _) hradg_le 2) (by positivity)) (Nat.cast_nonneg _)
              _ = (8 * C_tv ^ 2 * (g : ℝ) * (P.s : ℝ)) * (g : ℝ) := by ring
          refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 8 * C_tv ^ 2 * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) by positivity)
          have hL : 8 * C_tv ^ 2 * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) *
              (2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ)) ≤ (q₀ : ℝ) ^ ((4 : ℝ) - δ / 2) := by
            calc 8 * C_tv ^ 2 * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) *
                  (2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ))
                  = (16 * C_tv ^ 2) * (q₀ : ℝ) ^ ((4 : ℝ) - δ) := by
                      have hp : (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ) =
                          (q₀ : ℝ) ^ ((4 : ℝ) - δ) := by
                        rw [← Real.rpow_add hq_pos]; congr 1; ring
                      rw [← hp]; ring
              _ ≤ (q₀ : ℝ) ^ (δ / 2) * (q₀ : ℝ) ^ ((4 : ℝ) - δ) :=
                  mul_le_mul_of_nonneg_right hbig (by positivity)
              _ = (q₀ : ℝ) ^ ((4 : ℝ) - δ / 2) := by rw [← Real.rpow_add hq_pos]; congr 1; ring
          calc 8 * C_tv ^ 2 * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) *
                (2 * (q₀ : ℝ) ^ ((2 : ℝ) / 5 + 2 * δ))
                ≤ (q₀ : ℝ) ^ ((4 : ℝ) - δ / 2) := hL
            _ ≤ 8 * C_tv ^ 2 * (g : ℝ) * (P.s : ℝ) := h1
            _ ≤ 8 * C_tv ^ 2 * (g : ℝ) * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) :=
                mul_le_mul_of_nonneg_left hs_bd (by positivity)
            _ = 8 * C_tv ^ 2 * (q₀ : ℝ) ^ ((18 : ℝ) / 5 - 3 * δ) * (g : ℝ) := by ring
        · right
          have hlt : (q₀ : ℝ) ^ (δ / 2) ≤ 16 * C_tv ^ 2 := le_of_not_ge hbig
          have hq_le := rpow_le_to_base_td hq_pos (by linarith : 0 < δ / 2) hlt
          rw [show (1 : ℝ) / (δ / 2) = 2 / δ by field_simp] at hq_le
          exact le_trans (Nat.le_floor hq_le) (le_max_left _ _)
    have hq₀_le : q₀ ≤ Q₀ := by
      rcases hK'_or_small with hK_bd | hq_Q2
      · obtain ⟨_, _, _, hcore⟩ :=
          four_term_slice_ii_not3_setup_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
            (by dsimp only [c]; linarith) hC hbd (by simpa only [he3] using hP_nz)
        have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd ha0
        rw [he3, ha_eq0] at hcore
        have hK_bd1 : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((4 : ℝ) / 5 - δ₁) :=
          hK_bd.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 2 : ℝ)]))
        have hK5 : (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ ((4 : ℝ) - 5 * δ₁) := by
          have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_bd1 5
          rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 5, ← Real.rpow_mul hq_pos.le] at h5
          rwa [show ((4 : ℝ) / 5 - δ₁) * ((5 : ℕ) : ℝ) = 4 - 5 * δ₁ by push_cast; ring] at h5
        have hq_δ₁ : (q₀ : ℝ) ^ δ₁ ≤ C ^ 2 := by
          have hexp : (14 - 5 * δ₁) * c ≤ 14 - δ₁ := by
            have hδ1_le : δ₁ ≤ 1 / 2 := min_le_right _ _
            dsimp only [c]; nlinarith
          refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (14 - δ₁))
          have hL : (q₀ : ℝ) ^ δ₁ * (q₀ : ℝ) ^ (14 - δ₁) = (q₀ : ℝ) ^ 14 := by
            rw [← Real.rpow_add hq_pos, show δ₁ + (14 - δ₁) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hR : ((q₀ : ℝ) ^ 10 * (K' : ℝ) ^ 5) ^ c ≤ (q₀ : ℝ) ^ (14 - δ₁) := by
            have h1 : (q₀ : ℝ) ^ 10 * (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ (14 - 5 * δ₁) := by
              calc (q₀ : ℝ) ^ 10 * (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ 10 * (q₀ : ℝ) ^ (4 - 5 * δ₁) :=
                    mul_le_mul_of_nonneg_left hK5 (by positivity)
                _ = (q₀ : ℝ) ^ (14 - 5 * δ₁) := by
                    rw [← Real.rpow_natCast (q₀ : ℝ) 10, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
            calc ((q₀ : ℝ) ^ 10 * (K' : ℝ) ^ 5) ^ c
                  ≤ ((q₀ : ℝ) ^ (14 - 5 * δ₁)) ^ c := Real.rpow_le_rpow (by positivity) h1 (by dsimp only [c]; linarith)
              _ = (q₀ : ℝ) ^ ((14 - 5 * δ₁) * c) := (Real.rpow_mul hq_pos.le _ _).symm
              _ ≤ (q₀ : ℝ) ^ (14 - δ₁) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
          rw [hL]
          have hcore' : (q₀ : ℝ) ^ 14 < C ^ 2 * ((q₀ : ℝ) ^ 10 * (K' : ℝ) ^ 5) ^ c := by
            simpa only [show 4 * 3 + 2 = 14 by decide, show 2 * 3 + 4 - 0 = 10 by decide] using hcore
          exact hcore'.le.trans (mul_le_mul_of_nonneg_left hR (by positivity))
        exact le_trans (le_trans (Nat.le_floor (rpow_le_to_base_td hq_pos hδ₁ hq_δ₁)) (le_max_left _ _))
          (le_max_left Q₁ Q₂)
      · exact le_trans hq_Q2 (le_max_right Q₁ Q₂)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he3.le
  · -- Part 4: `e₀ = 2, a = 0`
    intro δ hδ
    set δ₁ : ℝ := min δ (1 / 4)
    have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
    set c : ℝ := 1 + δ₁ / 3
    obtain ⟨P_exc, C, hP_ne, hC, hbd⟩ := hM4 c (by dsimp only [c]; linarith)
    set Q₀ : ℕ := max (Nat.floor ((C ^ 2) ^ (1 / δ₁))) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 2 + 4)
    refine ⟨P_exc, (R ^ R) ^ 2, hP_ne,
      fun n q₀ hodd hperf h3 htierC P hα1 hq₀ he2 hp_dvd ha0 hP_nz hcond ↦ ?_⟩
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he2]
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    set g := eulerGeneratorCofactor P q₀
    set K' := nonGeneratorExcess P q₀
    have hK_bd : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((2 : ℝ) / 5 - δ) := by
      rcases hcond with hK | hg_ge
      · exact hK
      · have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
          ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd').2.2.2.1
            (not_lt_of_ge htierC)).2
        have hgK2 : g * K' ^ 2 < 2 * q₀ ^ 2 := by
          have hq2 := hq₀_pr.two_le
          refine Nat.lt_of_mul_lt_mul_left (a := q₀ - 1) ?_
          calc (q₀ - 1) * (g * K' ^ 2) = (q₀ - 1) * g * K' ^ 2 := by ring
            _ < q₀ ^ 3 := hpinch
            _ = q₀ * q₀ ^ 2 := by ring
            _ ≤ (2 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
        have hsq_lt : (K' : ℝ) ^ 2 < ((q₀ : ℝ) ^ ((2 : ℝ) / 5 - δ)) ^ 2 := by
          refine lt_of_mul_lt_mul_left (a := 2 * (q₀ : ℝ) ^ ((6 : ℝ) / 5 + 2 * δ)) ?_ (by positivity)
          have hR : 2 * (q₀ : ℝ) ^ ((6 : ℝ) / 5 + 2 * δ) * ((q₀ : ℝ) ^ ((2 : ℝ) / 5 - δ)) ^ 2 =
              2 * (q₀ : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le, mul_assoc,
              ← Real.rpow_add hq_pos,
              show ((6 : ℝ) / 5 + 2 * δ) + ((2 : ℝ) / 5 - δ) * ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
                push_cast; ring, Real.rpow_natCast]
          rw [hR]
          calc 2 * (q₀ : ℝ) ^ ((6 : ℝ) / 5 + 2 * δ) * (K' : ℝ) ^ 2
                ≤ (g : ℝ) * (K' : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hg_ge (sq_nonneg _)
            _ < 2 * (q₀ : ℝ) ^ 2 := by exact_mod_cast hgK2
        nlinarith [Real.rpow_nonneg hq_pos.le ((2 : ℝ) / 5 - δ)]
    obtain ⟨_, _, _, hcore⟩ :=
      four_term_slice_ii_not3_setup_td hodd hperf h3 htierC P hα1 hq₀ hp_dvd' (by omega)
        (by dsimp only [c]; linarith) hC hbd (by simpa only [he2] using hP_nz)
    have ha_eq0 : (P.s * P.v ^ 2).factorization q₀ = 0 := Nat.factorization_eq_zero_of_not_dvd ha0
    rw [he2, ha_eq0] at hcore
    have hK_bd1 : (K' : ℝ) ≤ (q₀ : ℝ) ^ ((2 : ℝ) / 5 - δ₁) :=
      hK_bd.trans (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith [min_le_left δ (1 / 4 : ℝ)]))
    have hK5 : (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ ((2 : ℝ) - 5 * δ₁) := by
      have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_bd1 5
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 5, ← Real.rpow_mul hq_pos.le] at h5
      rwa [show ((2 : ℝ) / 5 - δ₁) * ((5 : ℕ) : ℝ) = 2 - 5 * δ₁ by push_cast; ring] at h5
    have hq_δ₁ : (q₀ : ℝ) ^ δ₁ ≤ C ^ 2 := by
      have hexp : (10 - 5 * δ₁) * c ≤ 10 - δ₁ := by
        have hδ1_le : δ₁ ≤ 1 / 4 := min_le_right _ _
        dsimp only [c]; nlinarith
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hq_pos (10 - δ₁))
      have hL : (q₀ : ℝ) ^ δ₁ * (q₀ : ℝ) ^ (10 - δ₁) = (q₀ : ℝ) ^ 10 := by
        rw [← Real.rpow_add hq_pos, show δ₁ + (10 - δ₁) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hR : ((q₀ : ℝ) ^ 8 * (K' : ℝ) ^ 5) ^ c ≤ (q₀ : ℝ) ^ (10 - δ₁) := by
        have h1 : (q₀ : ℝ) ^ 8 * (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ (10 - 5 * δ₁) := by
          calc (q₀ : ℝ) ^ 8 * (K' : ℝ) ^ 5 ≤ (q₀ : ℝ) ^ 8 * (q₀ : ℝ) ^ (2 - 5 * δ₁) :=
                mul_le_mul_of_nonneg_left hK5 (by positivity)
            _ = (q₀ : ℝ) ^ (10 - 5 * δ₁) := by
                rw [← Real.rpow_natCast (q₀ : ℝ) 8, ← Real.rpow_add hq_pos]; congr 1; push_cast; ring
        calc ((q₀ : ℝ) ^ 8 * (K' : ℝ) ^ 5) ^ c
              ≤ ((q₀ : ℝ) ^ (10 - 5 * δ₁)) ^ c := Real.rpow_le_rpow (by positivity) h1 (by dsimp only [c]; linarith)
          _ = (q₀ : ℝ) ^ ((10 - 5 * δ₁) * c) := (Real.rpow_mul hq_pos.le _ _).symm
          _ ≤ (q₀ : ℝ) ^ (10 - δ₁) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp
      rw [hL]
      have hcore' : (q₀ : ℝ) ^ 10 < C ^ 2 * ((q₀ : ℝ) ^ 8 * (K' : ℝ) ^ 5) ^ c := by
        simpa only [show 4 * 2 + 2 = 10 by decide, show 2 * 2 + 4 - 0 = 8 by decide] using hcore
      exact hcore'.le.trans (mul_le_mul_of_nonneg_left hR (by positivity))
    have hq₀_le : q₀ ≤ Q₀ := le_trans (Nat.le_floor (rpow_le_to_base_td hq_pos hδ₁ hq_δ₁)) (le_max_left _ _)
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he2.le

/-! ### Block 2 — Slice (iii) Case 1b 3-Pronged Zero-`Poly` `EffectiveABC`-Only Closure -/

private theorem sigma_one_coprime_proper_div_lt_two_mul_td {n d : ℕ}
    (hperf : Nat.Perfect n) (hd_pos : 0 < d) (hd_dvd : d ∣ n)
    (hcop : Nat.Coprime d (n / d)) (hd_lt : d < n) :
    σ 1 d < 2 * d := by
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hq_gt1 : 1 < n / d := by
    have hm : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    by_contra hle; have : n / d ≤ 1 := by omega
    have : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d this
    omega
  have hσq_gt : n / d < σ 1 (n / d) := by
    rw [sigma_one_apply]
    have hsub : ({1, n / d} : Finset ℕ) ⊆ (n / d).divisors := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self _ (by omega)
    have hle := Finset.sum_le_sum_of_subset (f := id) hsub
    rw [Finset.sum_pair (by omega : 1 ≠ n / d)] at hle; simp only [id] at hle; omega
  have hσd_pos : 0 < σ 1 d := lt_of_lt_of_le hd_pos (sigma_one_ge_self_td hd_pos)
  have hmul : σ 1 d * (n / d) < (2 * d) * (n / d) := by
    calc σ 1 d * (n / d) < σ 1 d * σ 1 (n / d) := Nat.mul_lt_mul_of_pos_left hσq_gt hσd_pos
      _ = σ 1 (d * (n / d)) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = 2 * (d * (n / d)) := by rw [Nat.mul_div_cancel' hd_dvd, hσn]
      _ = (2 * d) * (n / d) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem slice_iii_case1b_balance_td
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hq₀_mod3 : q₀ % 3 = 2)
    (hr : r ∈ P.m.primeFactors) (hr2 : P.m.factorization r = 2) (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4)) :
    let g := eulerGeneratorCofactor P q₀
    let K₁ := (P.m / radical P.m) / r
    let T₃ := if P.m.factorization 3 = 1 then 3 else 1
    let S₁₁ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 1)
    let S₁₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 2)
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s)
    let M₁₁ := ∏ s ∈ S₁₁, s
    let M₁₂ := ∏ s ∈ S₁₂, s
    let M₂' := ∏ s ∈ S₂.erase r, s ^ P.m.factorization s
    (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂' ^ 2) =
      q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 ∧
    σ 1 (T₃ ^ 2) = (if P.m.factorization 3 = 1 then 13 else 1) ∧
    σ 1 (M₁₁ ^ 2) = ∏ s ∈ S₁₁, (s ^ 2 + s + 1) ∧
    σ 1 (M₁₂ ^ 2) = ∏ s ∈ S₁₂, (s ^ 2 + s + 1) ∧
    M₂' ≤ K₁ ^ 2 ∧ σ 1 (M₂' ^ 2) < 2 * K₁ ^ 4 ∧
    P.p + 1 < 2 * q₀ ^ 2 ∧ (P.s * P.v ^ 2) * g < q₀ ^ 2 ∧
    (¬ (3 ∣ n) → T₃ = 1 ∧ S₁₁ = ∅ ∧ 5 ≤ K₁ ∧ σ 1 (M₁₂ ^ 2) ∣ r ^ 4 * M₂' ^ 2) := by
  intro g K₁ T₃ S₁₁ S₁₂ S₂ M₁₁ M₁₂ M₂'
  have hm_pos := m_pos_td P
  have hm_odd := m_odd_td hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  obtain ⟨he1, _, hK_eq_K', _, hK_lt_q₀, _, _, _, hq₀_ge53, _, _⟩ :=
    slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
  obtain ⟨_, hr_dvd_K, hK₁_ge3, _⟩ :=
    slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by subst h; omega
  have hr_S2 : r ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne_q₀, hr⟩, by omega⟩
  set S₃ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 0)
  have hS₃_eq : S₃ = if P.m.factorization 3 = 1 then {3} else ∅ := by
    split_ifs with h3
    · ext s; simp only [S₃, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hs_m⟩, _, hs0⟩ ↦
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hs_m)).mp
            (Nat.dvd_of_mod_eq_zero hs0)).symm, fun h ↦ ?_⟩
      subst h
      have h3m : 3 ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
      exact ⟨⟨hq₀_ne3.symm, h3m⟩, h3, by decide⟩
    · rw [Finset.filter_eq_empty_iff]
      intro s hs ⟨he1s, hs0⟩
      have hs3 : s = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs))).mp (Nat.dvd_of_mod_eq_zero hs0)).symm
      exact h3 (hs3 ▸ he1s)
  have hprod_S₃ : ∏ s ∈ S₃, s ^ P.m.factorization s = T₃ := by
    rw [hS₃_eq]; dsimp only [T₃]; split_ifs with h3
    · simp only [Finset.prod_singleton, h3, pow_one]
    · simp only [Finset.prod_empty]
  have hσT₃ : σ 1 (T₃ ^ 2) = if P.m.factorization 3 = 1 then 13 else 1 := by
    dsimp only [T₃]; split_ifs
    · rw [sigma_one_prime_sq_td Nat.prime_three]; decide
    · rw [one_pow, sigma_one_apply]; decide
  have hd3_11 : Disjoint S₃ S₁₁ := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hd311_12 : Disjoint (S₃ ∪ S₁₁) S₁₂ := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    have := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with ha | hb
    · have := (Finset.mem_filter.mp ha).2.2; omega
    · have := (Finset.mem_filter.mp hb).2.2; omega
  have hd1_2 : Disjoint (S₃ ∪ S₁₁ ∪ S₁₂) S₂ := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    have := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1' | h12
    · rcases Finset.mem_union.mp h1' with h3 | h11
      · have := (Finset.mem_filter.mp h3).2.1; omega
      · have := (Finset.mem_filter.mp h11).2.1; omega
    · have := (Finset.mem_filter.mp h12).2.1; omega
  have herase : P.m.primeFactors.erase q₀ = S₃ ∪ S₁₁ ∪ S₁₂ ∪ S₂ := by
    ext s; simp only [Finset.mem_union, S₃, S₁₁, S₁₂, S₂, Finset.mem_filter]
    refine ⟨fun hs ↦ ?_, fun h ↦ by rcases h with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    have hs_m := Finset.mem_of_mem_erase hs
    have hs_pr := Nat.prime_of_mem_primeFactors hs_m
    have he1s : 1 ≤ P.m.factorization s :=
      (hs_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs_m)
    by_cases h2 : 2 ≤ P.m.factorization s
    · exact Or.inr ⟨hs, h2⟩
    · have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2m
      · exact Or.inl (Or.inl (Or.inl ⟨hs, by omega, h0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hs, by omega, h1⟩))
      · exact Or.inl (Or.inr ⟨hs, by omega, h2m⟩)
  have hprod_S₂ : ∏ s ∈ S₂, s ^ P.m.factorization s = r ^ 2 * M₂' := by
    rw [← Finset.mul_prod_erase S₂ _ hr_S2, hr2]
  have hm_eq : P.m = q₀ * T₃ * M₁₁ * M₁₂ * r ^ 2 * M₂' := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀,
      he1, pow_one, herase, Finset.prod_union hd1_2, Finset.prod_union hd311_12,
      Finset.prod_union hd3_11, hprod_S₃, hprod_S₂] at hfac
    have h11 : ∏ s ∈ S₁₁, s ^ P.m.factorization s = M₁₁ :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
    have h12 : ∏ s ∈ S₁₂, s ^ P.m.factorization s = M₁₂ :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
    rw [h11, h12] at hfac; linarith [hfac]
  have hσM₁₁ : σ 1 (M₁₁ ^ 2) = ∏ s ∈ S₁₁, (s ^ 2 + s + 1) := by
    rw [show M₁₁ ^ 2 = ∏ s ∈ S₁₁, s ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm,
      sigma_one_prod_prime_pow_td S₁₁ (fun _ ↦ 2)
        (fun s hs ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))]
    exact Finset.prod_congr rfl fun s hs ↦
      sigma_one_prime_sq_td (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))
  have hσM₁₂ : σ 1 (M₁₂ ^ 2) = ∏ s ∈ S₁₂, (s ^ 2 + s + 1) := by
    rw [show M₁₂ ^ 2 = ∏ s ∈ S₁₂, s ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm,
      sigma_one_prod_prime_pow_td S₁₂ (fun _ ↦ 2)
        (fun s hs ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))]
    exact Finset.prod_congr rfl fun s hs ↦
      sigma_one_prime_sq_td (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))
  have hσm2 : σ 1 (P.m ^ 2) =
      σ 1 (q₀ ^ 2) * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂' ^ 2) := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hm2_prod : P.m ^ 2 = ∏ s ∈ P.m.primeFactors, s ^ (2 * P.m.factorization s) := by
      conv_lhs => rw [hfac]
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
    rw [hm2_prod, sigma_one_prod_prime_pow_td _ _ fun s hs ↦ Nat.prime_of_mem_primeFactors hs,
      ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, he1, mul_one, herase,
      Finset.prod_union hd1_2, Finset.prod_union hd311_12, Finset.prod_union hd3_11,
      ← Finset.mul_prod_erase S₂ _ hr_S2, hr2]
    have h3 : ∏ s ∈ S₃, σ 1 (s ^ (2 * P.m.factorization s)) = σ 1 (T₃ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_td S₃ _ fun s hs ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)]
      congr 1; rw [← hprod_S₃, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
    have h11 : ∏ s ∈ S₁₁, σ 1 (s ^ (2 * P.m.factorization s)) = σ 1 (M₁₁ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_td S₁₁ _ fun s hs ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)]
      congr 1; rw [show M₁₁ ^ 2 = ∏ s ∈ S₁₁, s ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm]
      exact Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, mul_one]
    have h12 : ∏ s ∈ S₁₂, σ 1 (s ^ (2 * P.m.factorization s)) = σ 1 (M₁₂ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_td S₁₂ _ fun s hs ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)]
      congr 1; rw [show M₁₂ ^ 2 = ∏ s ∈ S₁₂, s ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm]
      exact Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, mul_one]
    have h2' : ∏ s ∈ S₂.erase r, σ 1 (s ^ (2 * P.m.factorization s)) = σ 1 (M₂' ^ 2) := by
      rw [← sigma_one_prod_prime_pow_td (S₂.erase r) _ fun s hs ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)]
      congr 1; dsimp only [M₂']; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
    rw [h3, h11, h12, h2']; ring
  have hpg : P.p * g = σ 1 (q₀ ^ 2) := by
    have h := (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.1
    rwa [he1, mul_one] at h
  have hbal : (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂' ^ 2) =
      q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 2) P.hp_prime.pos) ?_
    have hL : 2 * P.p * ((P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) *
        σ 1 (r ^ 4) * σ 1 (M₂' ^ 2)) = σ 1 n := by
      conv_rhs =>
        rw [n_eq_alpha_one_td P hα1, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm,
          p_add_one_eq_td P hα1, hσm2, ← hpg]
      ring
    have hR : 2 * P.p * (q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2) = 2 * n := by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      rw [hm_eq]; ring
    rw [hL, hR, hσn]
  -- `K₁ = ∏ s ∈ S₂.erase r, s ^ (e_s - 1)`, `M₂' ≤ K₁ ^ 2`, `σ(M₂'^2) < 2 * K₁ ^ 4`.
  have hK₁_eq : K₁ = ∏ s ∈ S₂.erase r, s ^ (P.m.factorization s - 1) := by
    have hK_prod : P.m / radical P.m = ∏ s ∈ S₂, s ^ (P.m.factorization s - 1) := by
      rw [hK_eq_K', nonGeneratorExcess_eq_prod_S2_td P hq₀]
    dsimp only [K₁]; rw [hK_prod, ← Finset.mul_prod_erase S₂ _ hr_S2, hr2,
      show 2 - 1 = 1 by decide, pow_one, Nat.mul_div_cancel_left _ hr_pr.pos]
  have hM₂'_le : M₂' ≤ K₁ ^ 2 := by
    rw [hK₁_eq, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun s hs ↦ ?_
    have hs_S2 := Finset.mem_of_mem_erase hs
    have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs_S2).1)
    have he2 := (Finset.mem_filter.mp hs_S2).2
    rw [← pow_mul]; exact Nat.pow_le_pow_right hs_pr.pos (by omega)
  have hM₂'_pos : 0 < M₂' := Finset.prod_pos fun s hs ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)).pos _
  have hσM₂'_lt : σ 1 (M₂' ^ 2) < 2 * K₁ ^ 4 := by
    have hM₂'_dvd_m : M₂' ∣ P.m := ⟨q₀ * T₃ * M₁₁ * M₁₂ * r ^ 2, by rw [hm_eq]; ring⟩
    have hM₂'2_dvd_n : M₂' ^ 2 ∣ n := by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hM₂'_dvd_m 2) P.p
    have hM₂'_cop_quot : Nat.Coprime M₂' (P.m / M₂') := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      refine Nat.Coprime.prod_left fun s hs ↦ ?_
      have hs_m := Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1
      have hs_pr := Nat.prime_of_mem_primeFactors hs_m
      refine (hs_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left _
      have hpow : s ^ (P.m.factorization s + 1) ∣ P.m := by
        conv_rhs => rw [← Nat.mul_div_cancel' hM₂'_dvd_m]
        rw [pow_succ]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun x ↦ x ^ P.m.factorization x) hs) hd
      have := (hs_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hpow; omega
    have hq_eq : n / M₂' ^ 2 = P.p * (P.m / M₂') ^ 2 := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hM₂'_pos 2) ?_
      rw [Nat.mul_div_cancel' hM₂'2_dvd_n]
      calc n = P.p * P.m ^ 2 := n_eq_alpha_one_td P hα1
        _ = P.p * (M₂' * (P.m / M₂')) ^ 2 := by rw [Nat.mul_div_cancel' hM₂'_dvd_m]
        _ = M₂' ^ 2 * (P.p * (P.m / M₂') ^ 2) := by ring
    have hcop_n : Nat.Coprime (M₂' ^ 2) (n / M₂' ^ 2) := by
      rw [hq_eq]
      exact (((P.hcop.coprime_dvd_right hM₂'_dvd_m).symm).mul_right (hM₂'_cop_quot.pow_right 2)).pow_left 2
    have hlt_n : M₂' ^ 2 < n := lt_of_le_of_ne (Nat.le_of_dvd hperf.2 hM₂'2_dvd_n) fun heq ↦ by
      have hp_dvd_m2 : P.p ∣ M₂' ^ 2 := by
        rw [heq]; conv_rhs => rw [n_eq_alpha_one_td P hα1]
        exact dvd_mul_right P.p (P.m ^ 2)
      exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (dvd_trans (P.hp_prime.dvd_of_dvd_pow hp_dvd_m2) hM₂'_dvd_m)
    have hlt2 := sigma_one_coprime_proper_div_lt_two_mul_td hperf (pow_pos hM₂'_pos 2) hM₂'2_dvd_n hcop_n hlt_n
    calc σ 1 (M₂' ^ 2) < 2 * M₂' ^ 2 := hlt2
      _ ≤ 2 * (K₁ ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂'_le 2)
      _ = 2 * K₁ ^ 4 := by ring
  -- `P.p + 1 < 2 * q₀ ^ 2` and `(P.s * P.v ^ 2) * g < q₀ ^ 2`.
  have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
    have h := hp_dvd; rw [he1, mul_one, sigma_one_prime_sq_td hq₀_pr] at h
    exact Nat.le_of_dvd (by positivity) h
  have hp1_lt : P.p + 1 < 2 * q₀ ^ 2 := by
    have hq2 : q₀ + 2 < q₀ ^ 2 := by
      calc q₀ + 2 < q₀ + q₀ := Nat.add_lt_add_left (by omega : 2 < q₀) q₀
        _ = 2 * q₀ := by ring
        _ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ (by omega : 2 ≤ q₀)
        _ = q₀ ^ 2 := (sq q₀).symm
    omega
  have hpinch : (q₀ - 1) * g * (P.m / radical P.m) ^ 2 < q₀ ^ 3 := by
    have h := ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
    rwa [← hK_eq_K'] at h
  have hg_lt : 2 * g < q₀ ^ 2 := by
    have hK_ge3 : 3 ≤ P.m / radical P.m :=
      (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).2.2.2.1
    have h9 : 9 ≤ (P.m / radical P.m) ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hK_ge3 2)
    have hmul : q₀ * (2 * g) < q₀ * q₀ ^ 2 := by
      have h2q : q₀ ≤ 2 * (q₀ - 1) := by omega
      calc q₀ * (2 * g) ≤ (2 * (q₀ - 1)) * (2 * g) := Nat.mul_le_mul_right _ h2q
        _ = (q₀ - 1) * g * 4 := by ring
        _ ≤ (q₀ - 1) * g * 9 := Nat.mul_le_mul_left _ (by decide)
        _ ≤ (q₀ - 1) * g * (P.m / radical P.m) ^ 2 := Nat.mul_le_mul_left _ h9
        _ < q₀ ^ 3 := hpinch
        _ = q₀ * q₀ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hsvg_lt : (P.s * P.v ^ 2) * g < q₀ ^ 2 := by
    have h2eq : 2 * ((P.s * P.v ^ 2) * g) = q₀ ^ 2 + q₀ + 1 + g := by
      have hp1 := p_add_one_eq_td P hα1
      calc 2 * ((P.s * P.v ^ 2) * g) = g * (P.p + 1) := by rw [hp1]; ring
        _ = P.p * g + g := by ring
        _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg, sigma_one_prime_sq_td hq₀_pr]
    have h2q1 : 2 * (q₀ + 1) < q₀ ^ 2 := by
      calc 2 * (q₀ + 1) < 3 * q₀ := by omega
        _ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ (by omega : 3 ≤ q₀)
        _ = q₀ ^ 2 := (sq q₀).symm
    omega
  -- `¬ 3 ∣ n` branch.
  have hnot3 : ¬ (3 ∣ n) → T₃ = 1 ∧ S₁₁ = ∅ ∧ 5 ≤ K₁ ∧ σ 1 (M₁₂ ^ 2) ∣ r ^ 4 * M₂' ^ 2 := fun h3 ↦ by
    have h3m : ¬ (3 ∣ P.m) := fun h ↦ h3 (by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _)
    have hv3 : P.m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3m
    have hT₃1 : T₃ = 1 := by dsimp only [T₃]; simp only [hv3, zero_ne_one, ↓reduceIte]
    have hS₁₁_emp : S₁₁ = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro s hs ⟨he1s, hs1⟩
      exact h3 (prime_exp_one_mod3_one_imp_three_dvd_n_td hperf P hα1 (Finset.mem_of_mem_erase hs) he1s hs1)
    have hK₁_dvd_m : K₁ ∣ P.m := by
      obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
      have hK_fac : K₁ * r = P.m / radical P.m := by
        dsimp only [K₁]; rw [mul_comm, Nat.mul_div_cancel' hr_dvd_K]
      exact dvd_trans ⟨r, hK_fac.symm⟩ ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
    have hK₁_ge5 : 5 ≤ K₁ := by
      have hK₁_odd := odd_of_dvd_odd_td hm_odd hK₁_dvd_m
      have hne3 : K₁ ≠ 3 := fun h ↦ h3m (h ▸ hK₁_dvd_m)
      rcases hK₁_odd with ⟨t, ht⟩; omega
    have hσM₁₂_dvd : σ 1 (M₁₂ ^ 2) ∣ r ^ 4 * M₂' ^ 2 := by
      have hM₁₁_1 : M₁₁ = 1 := by dsimp only [M₁₁]; rw [hS₁₁_emp, Finset.prod_empty]
      have hdvd_rhs : σ 1 (M₁₂ ^ 2) ∣ (q₀ ^ 2 * M₁₂ ^ 2) * (r ^ 4 * M₂' ^ 2) := by
        have heq : (q₀ ^ 2 * M₁₂ ^ 2) * (r ^ 4 * M₂' ^ 2) =
            q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by rw [hT₃1, hM₁₁_1]; ring
        rw [heq, ← hbal]
        exact ⟨(P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂' ^ 2), by ring⟩
      have hcop_q : Nat.Coprime (σ 1 (M₁₂ ^ 2)) (q₀ ^ 2) := by
        rw [hσM₁₂]
        exact (Nat.Coprime.prod_left fun s _ ↦
          (hq₀_pr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_td hq₀_pr hq₀_mod3 s)).symm).pow_right 2
      have hcop_M12 : Nat.Coprime (σ 1 (M₁₂ ^ 2)) (M₁₂ ^ 2) := by
        rw [hσM₁₂]
        refine (Nat.Coprime.prod_right fun t ht ↦ Nat.Coprime.prod_left fun s _ ↦ ?_).pow_right 2
        have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht).1)
        exact (ht_pr.coprime_iff_not_dvd.mpr
          (no_prime_mod3_eq2_dvd_geom_sq_td ht_pr (Finset.mem_filter.mp ht).2.2 s)).symm
      exact (hcop_q.mul_right hcop_M12).dvd_of_dvd_mul_left hdvd_rhs
    exact ⟨hT₃1, hS₁₁_emp, hK₁_ge5, hσM₁₂_dvd⟩
  exact ⟨hbal, hσT₃, hσM₁₁, hσM₁₂, hM₂'_le, hσM₂'_lt, hp1_lt, hsvg_lt, hnot3⟩

/-- **[Block 2 — Theorem 5 (Slice (iii) Case 1b: `q₀ ^ 3 ∣ σ(r^4)` & `r % 3 = 2` Zero-`Poly` Closure)]**:
Under `EffectiveABCConjectureStmt K_abc` alone (ZERO `Poly`, `3 ∣ n` allowed!):
1. `q₀ ^ 3 ∣ σ 1 (r ^ 4) → (q₀ : ℝ) < 4 * K_abc (1 / 8) ^ 2` (hence `∃ B, n ≤ B`);
2. `r % 3 = 2 → (q₀ : ℝ) < 32 * (max 1 (K_abc (1 / 60))) ^ 8` (hence `∃ B, n ≤ B`). -/
theorem slice_iii_case1b_q0_cube_and_r_mod3_eq2_finite_zero_poly
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 3 ∣ σ 1 (r ^ 4) →
        (q₀ : ℝ) < 4 * K_abc (1 / 8) ^ 2) ∧
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, P.m.factorization r = 2 ∧ q₀ ^ 3 ∣ σ 1 (r ^ 4)) → n ≤ B) ∧
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        r % 3 = 2 → (q₀ : ℝ) < 32 * (max 1 (K_abc (1 / 60))) ^ 8) ∧
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, P.m.factorization r = 2 ∧ q₀ ^ 2 ∣ σ 1 (r ^ 4) ∧ r % 3 = 2) →
        n ≤ B) := by
  have hpart1 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 3 ∣ σ 1 (r ^ 4) →
        (q₀ : ℝ) < 4 * K_abc (1 / 8) ^ 2 := by
    intro n q₀ r hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq3_dvd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4) := dvd_trans (pow_dvd_pow q₀ (by decide : 2 ≤ 3)) hq3_dvd
    obtain ⟨_, _, _, _, hK_lt_q₀, _, _, _, _, _, _⟩ :=
      slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
    obtain ⟨_, hr_dvd_K, hK₁_ge3, _⟩ :=
      slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    have hr_lt_q₀ : r < q₀ :=
      lt_trans (by rw [← Nat.mul_div_cancel' hr_dvd_K]; exact lt_mul_of_one_lt_right hr_pr.pos (by omega)) hK_lt_q₀
    rcases hq3_dvd with ⟨u, hu⟩
    have hσ_pos : 0 < σ 1 (r ^ 4) := lt_of_lt_of_le (pow_pos hr_pr.pos 4) (sigma_one_ge_self_td (pow_pos hr_pr.pos 4))
    have hu_pos : 0 < u := by rcases Nat.eq_zero_or_pos u with rfl | hp; (rw [mul_zero] at hu; omega); exact hp
    set b : ℕ := (r - 1) * q₀ ^ 3 * u
    set c : ℕ := r ^ 5
    have hr2_le := hr_pr.two_le
    have hb_pos : 0 < b := mul_pos (mul_pos (by omega) (pow_pos hq₀_pr.pos 3)) hu_pos
    have hsum : 1 + b = c := by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_pr 4
      rw [hu] at hgeom; dsimp only [b, c]; rw [mul_assoc]; exact hgeom
    have hrad_le : radical (1 * b * c) ≤ (r - 1) * q₀ * u * r := by
      refine radical_le_of_prime_dvd_td (mul_pos (mul_pos (mul_pos (by omega) hq₀_pr.pos) hu_pos) hr_pr.pos)
        fun p hp hd ↦ ?_
      rw [one_mul] at hd; dsimp only [b, c] at hd
      rcases hp.dvd_mul.mp hd with hbd | hcd
      · rcases hp.dvd_mul.mp hbd with h1 | hud
        · rcases hp.dvd_mul.mp h1 with hr1d | hq3d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1d _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hq3d) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hud _) _
      · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hcd) _
    have hq2_rad_lt : q₀ ^ 2 * radical (1 * b * c) < r ^ 6 := by
      calc q₀ ^ 2 * radical (1 * b * c) ≤ q₀ ^ 2 * ((r - 1) * q₀ * u * r) := Nat.mul_le_mul_left _ hrad_le
        _ = b * r := by dsimp only [b]; ring
        _ < c * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pr.pos
        _ = r ^ 6 := by dsimp only [c]; ring
    obtain ⟨hK_pos, hK⟩ := hABC (1 / 8 : ℝ) (by norm_num)
    have habc := hK 1 b c one_pos hb_pos hsum (Nat.coprime_one_left b)
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
    have hrad_div : (radical (1 * b * c) : ℝ) < (r : ℝ) ^ 6 / (q₀ : ℝ) ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hq_pos 2), mul_comm]; exact_mod_cast hq2_rad_lt
    have hq_half : (q₀ : ℝ) ^ ((1 : ℝ) / 2) < K_abc (1 / 8) := by
      refine lt_of_mul_lt_mul_right ?_ (mul_pos (Real.rpow_pos_of_pos hq_pos ((7 : ℝ) / 4)) (pow_pos hr_pos 5)).le
      have h1 : (r : ℝ) ^ 5 < K_abc (1 / 8) * ((r : ℝ) ^ 6 / (q₀ : ℝ) ^ 2) ^ ((9 : ℝ) / 8) := by
        have hc_r : (c : ℝ) = (r : ℝ) ^ 5 := by dsimp only [c]; push_cast; rfl
        rw [hc_r, show (1 : ℝ) + 1 / 8 = 9 / 8 by norm_num] at habc
        exact lt_trans habc (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Nat.cast_nonneg _) hrad_div (by norm_num)) hK_pos)
      have hmul := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hq_pos ((9 : ℝ) / 4))
      have hL : (q₀ : ℝ) ^ ((1 : ℝ) / 2) * ((q₀ : ℝ) ^ ((7 : ℝ) / 4) * (r : ℝ) ^ 5) =
          (q₀ : ℝ) ^ ((9 : ℝ) / 4) * (r : ℝ) ^ 5 := by
        rw [← mul_assoc, ← Real.rpow_add hq_pos]; congr 2; norm_num
      have hR : (q₀ : ℝ) ^ ((9 : ℝ) / 4) * (K_abc (1 / 8) * ((r : ℝ) ^ 6 / (q₀ : ℝ) ^ 2) ^ ((9 : ℝ) / 8)) =
          K_abc (1 / 8) * ((r : ℝ) ^ ((7 : ℝ) / 4) * (r : ℝ) ^ 5) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq_pos.le,
          show ((2 : ℕ) : ℝ) * (9 / 8 : ℝ) = (9 : ℝ) / 4 by norm_num,
          ← Real.rpow_natCast (r : ℝ) 6, ← Real.rpow_mul hr_pos.le]
        have hqne : (q₀ : ℝ) ^ ((9 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
        have hr_id : (r : ℝ) ^ (((6 : ℕ) : ℝ) * (9 / 8 : ℝ)) = (r : ℝ) ^ ((7 : ℝ) / 4) * (r : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast (r : ℝ) 5, ← Real.rpow_add hr_pos]; congr 1; norm_num
        rw [hr_id]; field_simp [hqne]
      rw [hL]
      calc (q₀ : ℝ) ^ ((9 : ℝ) / 4) * (r : ℝ) ^ 5
            < K_abc (1 / 8) * ((r : ℝ) ^ ((7 : ℝ) / 4) * (r : ℝ) ^ 5) := hR ▸ hmul
        _ < K_abc (1 / 8) * ((q₀ : ℝ) ^ ((7 : ℝ) / 4) * (r : ℝ) ^ 5) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
              (Real.rpow_lt_rpow hr_pos.le (by exact_mod_cast hr_lt_q₀) (by norm_num)) (by positivity)) hK_pos
    have hsq := pow_lt_pow_left₀ hq_half (by positivity) (by decide : 2 ≠ 0)
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hq_pos.le,
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    nlinarith [pow_pos hK_pos 2]
  have hpart3 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        r % 3 = 2 → (q₀ : ℝ) < 32 * (max 1 (K_abc (1 / 60))) ^ 8 := by
    intro n q₀ r hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd hr_mod3
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨hbal, hσT₃, hσM₁₁, hσM₁₂, _, hσM₂'_lt, hp1_lt, _, _⟩ :=
      slice_iii_case1b_balance_td hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    obtain ⟨_, _, _, _, hK_lt_q₀, _, _, _, _, _, _⟩ :=
      slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
    obtain ⟨_, hr_dvd_K, hK₁_ge3, h1b⟩ :=
      slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    obtain ⟨hstep1, hstep2⟩ := h1b K_abc hABC (1 / 60 : ℝ) (by norm_num)
    set M : ℝ := max 1 (K_abc (1 / 60))
    have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hKM : K_abc (1 / 60) ≤ M := le_max_right _ _
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hq_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
    have hstep1M : (q₀ : ℝ) ^ ((61 : ℝ) / 60) < M * (r : ℝ) ^ ((11 : ℝ) / 10) := by
      have h1 : (q₀ : ℝ) ^ ((61 : ℝ) / 60) < K_abc (1 / 60) * (r : ℝ) ^ ((11 : ℝ) / 10) := by
        simpa only [show (1 : ℝ) + 1 / 60 = 61 / 60 by norm_num,
          show (1 : ℝ) + 6 * (1 / 60 : ℝ) = 11 / 10 by norm_num] using hstep1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hKM (by positivity))
    -- `r ^ 4 ∣ (P.s * P.v ^ 2) * g * σ(M₂'^2)` since `r % 3 = 2`.
    set g := eulerGeneratorCofactor P q₀
    set K₁ := (P.m / radical P.m) / r
    set S₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s)
    set M₂' := ∏ s ∈ S₂.erase r, s ^ P.m.factorization s
    have hr4_dvd : r ^ 4 ∣ (P.s * P.v ^ 2) * (g * σ 1 (M₂' ^ 2)) := by
      set T₃ := if P.m.factorization 3 = 1 then 3 else 1
      set S₁₁ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 1)
      set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 2)
      set M₁₁ := ∏ s ∈ S₁₁, s
      set M₁₂ := ∏ s ∈ S₁₂, s
      have hdiv : r ^ 4 ∣ ((P.s * P.v ^ 2) * (g * σ 1 (M₂' ^ 2))) *
          (σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4)) := by
        have heq : ((P.s * P.v ^ 2) * (g * σ 1 (M₂' ^ 2))) *
            (σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4)) =
            q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by rw [← hbal]; ring
        rw [heq]; exact ⟨q₀ ^ 2 * T₃ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 * M₂' ^ 2, by ring⟩
      have hcT : Nat.Coprime r (σ 1 (T₃ ^ 2)) := by
        rw [hσT₃]; split_ifs
        · exact hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
            have := (Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp hd; omega
        · exact Nat.coprime_one_right r
      have hc11 : Nat.Coprime r (σ 1 (M₁₁ ^ 2)) := by
        rw [hσM₁₁]; exact Nat.Coprime.prod_right fun s _ ↦
          hr_pr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_td hr_pr hr_mod3 s)
      have hc12 : Nat.Coprime r (σ 1 (M₁₂ ^ 2)) := by
        rw [hσM₁₂]; exact Nat.Coprime.prod_right fun s _ ↦
          hr_pr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_td hr_pr hr_mod3 s)
      have hcr4 : Nat.Coprime r (σ 1 (r ^ 4)) := hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
        rw [sigma_one_prime_pow_td hr_pr 4, Finset.sum_range_succ'] at hd
        simp only [pow_zero] at hd
        have hd_sum : r ∣ ∑ i ∈ Finset.range 4, r ^ (i + 1) :=
          Finset.dvd_sum fun i _ ↦ dvd_pow_self r (Nat.succ_ne_zero i)
        exact hr_pr.not_dvd_one ((Nat.dvd_add_right hd_sum).mp hd)
      exact (((hcT.mul_right hc11).mul_right hc12).mul_right hcr4).pow_left 4 |>.dvd_of_dvd_mul_right hdiv
    by_cases hr3 : r ^ 3 ∣ P.s * P.v ^ 2
    · -- Handles both `v_r(P.v) = 2` (so `r^4 ∣ P.s*P.v^2`) and `v_r(P.s*P.v^2) = 3` directly!
      have hr3_lt : r ^ 3 < q₀ ^ 2 := by
        have hle : r ^ 3 ≤ P.s * P.v ^ 2 := Nat.le_of_dvd (mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hr3
        have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by rw [p_add_one_eq_td P hα1, mul_assoc]
        omega
      have hr_lt : (r : ℝ) < (q₀ : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 := Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hr3_lt : (r : ℝ) ^ 3 < (q₀ : ℝ) ^ 2)
          (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_natCast (r : ℝ) 3, ← Real.rpow_mul hr_pos.le,
          ← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq_pos.le] at h1
        simpa only [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] using h1
      have hq_17 : (q₀ : ℝ) ^ ((17 : ℝ) / 60) < M := by
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((11 : ℝ) / 15)).le
        have hL : (q₀ : ℝ) ^ ((17 : ℝ) / 60) * (q₀ : ℝ) ^ ((11 : ℝ) / 15) = (q₀ : ℝ) ^ ((61 : ℝ) / 60) := by
          rw [← Real.rpow_add hq_pos]; congr 1; norm_num
        have hR : (r : ℝ) ^ ((11 : ℝ) / 10) < (q₀ : ℝ) ^ ((11 : ℝ) / 15) := by
          calc (r : ℝ) ^ ((11 : ℝ) / 10) < ((q₀ : ℝ) ^ ((2 : ℝ) / 3)) ^ ((11 : ℝ) / 10) :=
                Real.rpow_lt_rpow hr_pos.le hr_lt (by norm_num)
            _ = (q₀ : ℝ) ^ ((11 : ℝ) / 15) := by rw [← Real.rpow_mul hq_pos.le]; congr 1; norm_num
        rw [hL]; exact lt_trans hstep1M (mul_lt_mul_of_pos_left hR (by linarith))
      have hq_18 : (q₀ : ℝ) ^ ((1 : ℝ) / 8) < M :=
        lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)) hq_17
      have h8 := pow_lt_pow_left₀ hq_18 (by positivity) (by decide : 8 ≠ 0)
      rw [← Real.rpow_natCast (_ ^ _) 8, ← Real.rpow_mul hq_pos.le,
        show ((1 : ℝ) / 8) * ((8 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h8
      nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 8]
    · -- `v_r(P.s * P.v^2) ≤ 2` ⇒ `r ^ 2 ∣ g * σ(M₂'^2)` ⇒ `r ^ 2 < 2 * (g * K₁^2)^2`.
      have hg_pos : 0 < g :=
        (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
      have hM₂'_pos : 0 < M₂' := Finset.prod_pos fun s hs ↦ pow_pos (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)).pos _
      have hσM₂'_pos : 0 < σ 1 (M₂' ^ 2) :=
        lt_of_lt_of_le (pow_pos hM₂'_pos 2) (sigma_one_ge_self_td (pow_pos hM₂'_pos 2))
      have hr2_dvd : r ^ 2 ∣ g * σ 1 (M₂' ^ 2) := by
        have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
        have hle2 : (P.s * P.v ^ 2).factorization r ≤ 2 := by
          by_contra hgt; exact hr3 ((hr_pr.pow_dvd_iff_le_factorization hsv2_pos.ne').mpr (by omega))
        have hv4 := (hr_pr.pow_dvd_iff_le_factorization
          (mul_ne_zero hsv2_pos.ne' (mul_ne_zero hg_pos.ne' hσM₂'_pos.ne'))).mp hr4_dvd
        rw [Nat.factorization_mul hsv2_pos.ne' (mul_ne_zero hg_pos.ne' hσM₂'_pos.ne'), add_apply] at hv4
        exact (hr_pr.pow_dvd_iff_le_factorization (mul_ne_zero hg_pos.ne' hσM₂'_pos.ne')).mpr (by omega)
      have hr2_lt_nat : r ^ 2 < 2 * (g * K₁ ^ 2) ^ 2 := by
        calc r ^ 2 ≤ g * σ 1 (M₂' ^ 2) := Nat.le_of_dvd (mul_pos hg_pos hσM₂'_pos) hr2_dvd
          _ < g * (2 * K₁ ^ 4) := Nat.mul_lt_mul_of_pos_left hσM₂'_lt hg_pos
          _ = 2 * g * K₁ ^ 4 := by ring
          _ ≤ 2 * g ^ 2 * K₁ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by nlinarith))
          _ = 2 * (g * K₁ ^ 2) ^ 2 := by ring
      have hgK1_lt : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * M ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 6) := by
        have h2 : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * K_abc (1 / 60) ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 6) := by
          simpa only [show (10 : ℝ) * (1 / 60 : ℝ) = 1 / 6 by norm_num] using hstep2
        exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hABC _ (by norm_num)).1.le hKM 2) (by norm_num))
          (by positivity))
      have hr2_lt : (r : ℝ) ^ 2 < 8 * M ^ 4 * (q₀ : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (r : ℝ) ^ 2 < 2 * ((g * K₁ ^ 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hr2_lt_nat
          _ < 2 * (2 * M ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hgK1_lt (Nat.cast_nonneg _) (by decide)) (by norm_num)
          _ = 8 * M ^ 4 * (q₀ : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2,
                ← Real.rpow_mul hq_pos.le, show ((1 : ℝ) / 6) * ((2 : ℕ) : ℝ) = 1 / 3 by norm_num]; ring
      have hq_53 : (q₀ : ℝ) ^ ((5 : ℝ) / 3) < 8 ^ ((11 : ℝ) / 10) * M ^ ((32 : ℝ) / 5) := by
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((11 : ℝ) / 30)).le
        have hsq := pow_lt_pow_left₀ hstep1M (by positivity) (by decide : 2 ≠ 0)
        have hL : (q₀ : ℝ) ^ ((5 : ℝ) / 3) * (q₀ : ℝ) ^ ((11 : ℝ) / 30) = ((q₀ : ℝ) ^ ((61 : ℝ) / 60)) ^ 2 := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le]
          congr 1; norm_num
        have hR : (M * (r : ℝ) ^ ((11 : ℝ) / 10)) ^ 2 = M ^ 2 * ((r : ℝ) ^ 2) ^ ((11 : ℝ) / 10) := by
          rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le,
            ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul hr_pos.le]; congr 2; ring
        have hR2 : M ^ 2 * (8 * M ^ 4 * (q₀ : ℝ) ^ ((1 : ℝ) / 3)) ^ ((11 : ℝ) / 10) =
            (8 ^ ((11 : ℝ) / 10) * M ^ ((32 : ℝ) / 5)) * (q₀ : ℝ) ^ ((11 : ℝ) / 30) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast M 4, ← Real.rpow_mul (by linarith),
            ← Real.rpow_mul hq_pos.le, show ((1 : ℝ) / 3) * (11 / 10 : ℝ) = 11 / 30 by norm_num]
          have hM_comb : M ^ 2 * M ^ (((4 : ℕ) : ℝ) * (11 / 10 : ℝ)) = M ^ ((32 : ℝ) / 5) := by
            rw [← Real.rpow_natCast M 2, ← Real.rpow_add (by linarith)]; congr 1; norm_num
          calc M ^ 2 * (8 ^ ((11 : ℝ) / 10) * M ^ (((4 : ℕ) : ℝ) * (11 / 10 : ℝ)) * (q₀ : ℝ) ^ ((11 : ℝ) / 30))
                = 8 ^ ((11 : ℝ) / 10) * (M ^ 2 * M ^ (((4 : ℕ) : ℝ) * (11 / 10 : ℝ))) * (q₀ : ℝ) ^ ((11 : ℝ) / 30) := by ring
            _ = _ := by rw [hM_comb]
        rw [hL, ← hR2]
        calc ((q₀ : ℝ) ^ ((61 : ℝ) / 60)) ^ 2 < M ^ 2 * ((r : ℝ) ^ 2) ^ ((11 : ℝ) / 10) := hR ▸ hsq
          _ < M ^ 2 * (8 * M ^ 4 * (q₀ : ℝ) ^ ((1 : ℝ) / 3)) ^ ((11 : ℝ) / 10) :=
              mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hr2_lt (by norm_num)) (by positivity)
      have h8_le : (8 : ℝ) ^ ((11 : ℝ) / 10) ≤ 32 := by
        calc (8 : ℝ) ^ ((11 : ℝ) / 10) ≤ (8 : ℝ) ^ ((5 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (3 : ℕ)) ^ ((5 : ℝ) / 3) := by norm_num
          _ = 32 := by
              rw [← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num),
                show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      have hM_le : M ^ ((32 : ℝ) / 5) ≤ M ^ 8 := by
        rw [← Real.rpow_natCast M 8]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      calc (q₀ : ℝ) = (q₀ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (q₀ : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
        _ < 8 ^ ((11 : ℝ) / 10) * M ^ ((32 : ℝ) / 5) := hq_53
        _ ≤ 32 * M ^ 8 := mul_le_mul h8_le hM_le (by positivity) (by norm_num)
  refine ⟨hpart1, ?_, hpart3, ?_⟩
  · set Q₀ : ℕ := max (Nat.floor (4 * K_abc (1 / 8) ^ 2)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq3⟩ ↦ ?_⟩
    have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
    have hbd := hpart1 hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq3
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd
      (le_trans (Nat.le_floor hbd.le) (le_max_left _ _)) he1.le
  · set Q₀ : ℕ := max (Nat.floor (32 * (max 1 (K_abc (1 / 60))) ^ 8)) 1
    set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
    refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2, hrmod⟩ ↦ ?_⟩
    have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
    have hbd := hpart3 hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2 hrmod
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd
      (le_trans (Nat.le_floor hbd.le) (le_max_left _ _)) he1.le

private theorem slice_iii_resultant_identities_td (D r A₀ : ℤ) :
    let L := D * (A₀ + D) * r + (A₀ ^ 2 + A₀ * D + D ^ 2)
    let Lbar := (A₀ ^ 2 + A₀ * D + D ^ 2) - D * (A₀ + D) * r
    D ^ 2 * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) =
      L + (D * r ^ 2 - A₀) * (D * r ^ 2 + A₀ + D * r + D) ∧
    D * (A₀ ^ 4 + A₀ ^ 3 * D + A₀ ^ 2 * D ^ 2 + A₀ * D ^ 3 + D ^ 4) =
      D * Lbar * L + D ^ 2 * (A₀ + D) ^ 2 * (D * r ^ 2 - A₀) := by
  constructor <;> ring

/-- **[Block 2 — Theorem 6 (Slice (iii) Case 1b: `r ∣ P.v` Zero-`Poly` Resultant Closure)]**:
Under `EffectiveABCConjectureStmt K_abc` alone (ZERO `Poly`, `3 ∣ n` allowed!), via the exact
`ring`-verified resultant identities for `(D, r, A₀)` with `D * r ^ 2 = q₀ ^ 2 + q₀ + 1 + g` and
`A₀ = q₀ + g + 1`:
`r ∣ P.v → (q₀ : ℝ) ^ ((1 : ℝ) / 2) < 405 * K_abc (1 / 80) ^ 8` (hence `∃ B, n ≤ B`). -/
theorem slice_iii_case1b_r_dvd_v_finite_zero_poly
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        r ∣ P.v → (q₀ : ℝ) ^ ((1 : ℝ) / 2) < 405 * K_abc (1 / 80) ^ 8) ∧
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, P.m.factorization r = 2 ∧ q₀ ^ 2 ∣ σ 1 (r ^ 4) ∧ r ∣ P.v) →
        n ≤ B) := by
  have hpart1 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        r ∣ P.v → (q₀ : ℝ) ^ ((1 : ℝ) / 2) < 405 * K_abc (1 / 80) ^ 8 := by
    intro n q₀ r hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd hr_v
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨he1, ha0, _, _, hK_lt_q₀, _, _, _, hq₀_ge53, _, _⟩ :=
      slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
    obtain ⟨_, hr_dvd_K, hK₁_ge3, h1b⟩ :=
      slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    obtain ⟨hstep1, hstep2⟩ := h1b K_abc hABC (1 / 80 : ℝ) (by norm_num)
    set g := eulerGeneratorCofactor P q₀
    set K₁ := (P.m / radical P.m) / r
    have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hg_pos : 0 < g := hcof.1
    have hpg : P.p * g = q₀ ^ 2 + q₀ + 1 := by
      have h := hcof.2.1; rwa [he1, mul_one, sigma_one_prime_sq_td hq₀_pr] at h
    rcases hr_v with ⟨v', hv'⟩
    have hv'_pos : 0 < v' := by rcases Nat.eq_zero_or_pos v' with rfl | hp; (rw [mul_zero] at hv'; have := P.hv_pos; omega); exact hp
    set D : ℕ := 2 * g * P.s * v' ^ 2
    have hD_pos : 0 < D := mul_pos (mul_pos (mul_pos (by decide) hg_pos) P.hs_pos) (pow_pos hv'_pos 2)
    have hDr2 : D * r ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
      have hp1 := p_add_one_eq_td P hα1
      calc D * r ^ 2 = g * (2 * P.s * (r * v') ^ 2) := by dsimp only [D]; ring
        _ = g * (P.p + 1) := by rw [← hv', ← hp1]
        _ = P.p * g + g := by ring
        _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg]
    -- Resultant identities in `ℤ` give `q₀ ∣ Φ₅(g + 1, D)`.
    have hq₀_dvd_Φ5 : q₀ ∣ (g + 1) ^ 4 + (g + 1) ^ 3 * D + (g + 1) ^ 2 * D ^ 2 + (g + 1) * D ^ 3 + D ^ 4 := by
      set A₀ : ℤ := ((q₀ + g + 1 : ℕ) : ℤ)
      obtain ⟨hid1, hid2⟩ := slice_iii_resultant_identities_td (D : ℤ) (r : ℤ) A₀
      have hdiff : (D : ℤ) * (r : ℤ) ^ 2 - A₀ = (q₀ : ℤ) ^ 2 := by
        have hc : ((D * r ^ 2 : ℕ) : ℤ) = ((q₀ ^ 2 + q₀ + 1 + g : ℕ) : ℤ) := by exact_mod_cast hDr2
        dsimp only [A₀]; push_cast at hc ⊢; linarith
      have hq2_Φr : (q₀ : ℤ) ^ 2 ∣ (r : ℤ) ^ 4 + (r : ℤ) ^ 3 + (r : ℤ) ^ 2 + (r : ℤ) + 1 := by
        have hnat : q₀ ^ 2 ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
          rw [sigma_one_prime_pow_td hr_pr 4] at hq2_dvd
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            show 1 + r + r ^ 2 + r ^ 3 + r ^ 4 = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 by ring] using hq2_dvd
        exact_mod_cast hnat
      set L : ℤ := (D : ℤ) * (A₀ + (D : ℤ)) * (r : ℤ) + (A₀ ^ 2 + A₀ * (D : ℤ) + (D : ℤ) ^ 2)
      have hq2_L : (q₀ : ℤ) ^ 2 ∣ L := by
        have h1 : (q₀ : ℤ) ^ 2 ∣ L + (q₀ : ℤ) ^ 2 * ((D : ℤ) * (r : ℤ) ^ 2 + A₀ + (D : ℤ) * (r : ℤ) + (D : ℤ)) := by
          dsimp only [L]; conv_rhs => rw [← hdiff, ← hid1]
          exact dvd_mul_of_dvd_right hq2_Φr _
        exact (dvd_add_left (dvd_mul_right _ _)).mp h1
      have hq2_DΦ : (q₀ : ℤ) ^ 2 ∣ (D : ℤ) * (A₀ ^ 4 + A₀ ^ 3 * (D : ℤ) + A₀ ^ 2 * (D : ℤ) ^ 2 +
          A₀ * (D : ℤ) ^ 3 + (D : ℤ) ^ 4) := by
        rw [hid2, hdiff]
        exact dvd_add (dvd_mul_of_dvd_right hq2_L _) (dvd_mul_left _ _)
      have hq_DΦ : (q₀ : ℤ) ∣ (D : ℤ) * (A₀ ^ 4 + A₀ ^ 3 * (D : ℤ) + A₀ ^ 2 * (D : ℤ) ^ 2 +
          A₀ * (D : ℤ) ^ 3 + (D : ℤ) ^ 4) := dvd_trans (dvd_pow_self _ (by decide)) hq2_DΦ
      have hq_ndvd_D : ¬ (q₀ ∣ D) := fun hd ↦ by
        have hq_2 : ¬ (q₀ ∣ 2) := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
        have hq_g : ¬ (q₀ ∣ g) := hq₀_pr.coprime_iff_not_dvd.mp hcof.2.2.2.1.symm
        rcases hq₀_pr.dvd_mul.mp hd with h1 | hv2
        · rcases hq₀_pr.dvd_mul.mp h1 with h2 | hs
          · rcases hq₀_pr.dvd_mul.mp h2 with h2d | hgd
            · exact hq_2 h2d
            · exact hq_g hgd
          · exact ha0 (dvd_mul_of_dvd_left hs _)
        · exact ha0 (dvd_trans (dvd_pow_self q₀ (by decide : 2 ≠ 0))
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_trans (hq₀_pr.dvd_of_dvd_pow hv2)
              (show v' ∣ P.v from ⟨r, by rw [hv', mul_comm]⟩)) 2) P.s))
      have hq_ΦA : (q₀ : ℤ) ∣ A₀ ^ 4 + A₀ ^ 3 * (D : ℤ) + A₀ ^ 2 * (D : ℤ) ^ 2 +
          A₀ * (D : ℤ) ^ 3 + (D : ℤ) ^ 4 := by
        rcases (Nat.prime_iff_prime_int.mp hq₀_pr).dvd_or_dvd hq_DΦ with hD | hΦ
        · exact absurd (Int.natCast_dvd_natCast.mp hD) hq_ndvd_D
        · exact hΦ
      have hsub_dvd : (q₀ : ℤ) ∣
          (A₀ ^ 4 + A₀ ^ 3 * (D : ℤ) + A₀ ^ 2 * (D : ℤ) ^ 2 + A₀ * (D : ℤ) ^ 3 + (D : ℤ) ^ 4) -
          (((g + 1 : ℕ) : ℤ) ^ 4 + ((g + 1 : ℕ) : ℤ) ^ 3 * (D : ℤ) + ((g + 1 : ℕ) : ℤ) ^ 2 * (D : ℤ) ^ 2 +
            ((g + 1 : ℕ) : ℤ) * (D : ℤ) ^ 3 + (D : ℤ) ^ 4) := by
        refine ⟨(q₀ : ℤ) ^ 3 + (4 * ((g + 1 : ℕ) : ℤ) + (D : ℤ)) * (q₀ : ℤ) ^ 2 +
          (6 * ((g + 1 : ℕ) : ℤ) ^ 2 + 3 * ((g + 1 : ℕ) : ℤ) * (D : ℤ) + (D : ℤ) ^ 2) * (q₀ : ℤ) +
          (4 * ((g + 1 : ℕ) : ℤ) ^ 3 + 3 * ((g + 1 : ℕ) : ℤ) ^ 2 * (D : ℤ) +
            2 * ((g + 1 : ℕ) : ℤ) * (D : ℤ) ^ 2 + (D : ℤ) ^ 3), ?_⟩
        dsimp only [A₀]; push_cast; ring
      have hq_Φg : (q₀ : ℤ) ∣ ((g + 1 : ℕ) : ℤ) ^ 4 + ((g + 1 : ℕ) : ℤ) ^ 3 * (D : ℤ) +
          ((g + 1 : ℕ) : ℤ) ^ 2 * (D : ℤ) ^ 2 + ((g + 1 : ℕ) : ℤ) * (D : ℤ) ^ 3 + (D : ℤ) ^ 4 := by
        have := dvd_sub hq_ΦA hsub_dvd; simpa only [sub_sub_cancel] using this
      exact_mod_cast hq_Φg
    -- Bound both `g + 1` and `D` by `3 * K_abc (1 / 80) ^ 2 * q₀ ^ (1 / 8)`.
    have hq_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
    have hK_pos : 0 < K_abc (1 / 80) := (hABC (1 / 80 : ℝ) (by norm_num)).1
    set B_bd : ℝ := 3 * K_abc (1 / 80) ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 8)
    have hg1_lt : ((g + 1 : ℕ) : ℝ) < B_bd := by
      have h2 : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * K_abc (1 / 80) ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 8) := by
        simpa only [show (10 : ℝ) * (1 / 80 : ℝ) = 1 / 8 by norm_num] using hstep2
      have hle : g + 1 ≤ g * K₁ ^ 2 := by
        have hK1_9 : 9 ≤ K₁ ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hK₁_ge3 2)
        calc g + 1 ≤ g * 2 := by omega
          _ ≤ g * 9 := Nat.mul_le_mul_left g (by decide)
          _ ≤ g * K₁ ^ 2 := Nat.mul_le_mul_left g hK1_9
      have hle_r : ((g + 1 : ℕ) : ℝ) ≤ ((g * K₁ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
      have hpos : 0 < K_abc (1 / 80) ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 8) := by positivity
      dsimp only [B_bd]; linarith
    have hD_lt : (D : ℝ) < B_bd := by
      have hr_lt_q₀ : r < q₀ :=
        lt_trans (by rw [← Nat.mul_div_cancel' hr_dvd_K]; exact lt_mul_of_one_lt_right hr_pr.pos (by omega)) hK_lt_q₀
      have hq158 : (q₀ : ℝ) ^ ((15 : ℝ) / 8) < K_abc (1 / 80) ^ 2 * (r : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 2 ≠ 0)
        refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((12 : ℝ) / 80)).le
        have hL : (q₀ : ℝ) ^ ((15 : ℝ) / 8) * (q₀ : ℝ) ^ ((12 : ℝ) / 80) =
            ((q₀ : ℝ) ^ (1 + (1 / 80 : ℝ))) ^ 2 := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq_pos.le]
          congr 1; norm_num
        have hR : (K_abc (1 / 80) * (r : ℝ) ^ (1 + 6 * (1 / 80 : ℝ))) ^ 2 =
            K_abc (1 / 80) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ ((12 : ℝ) / 80) := by
          rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ _) 2, ← Real.rpow_mul hr_pos.le,
            mul_assoc, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hr_pos]; congr 2; norm_num
        rw [hL]
        calc ((q₀ : ℝ) ^ (1 + (1 / 80 : ℝ))) ^ 2 < (K_abc (1 / 80) * (r : ℝ) ^ (1 + 6 * (1 / 80 : ℝ))) ^ 2 := hsq
          _ = K_abc (1 / 80) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ ((12 : ℝ) / 80) := hR
          _ < K_abc (1 / 80) ^ 2 * (r : ℝ) ^ 2 * (q₀ : ℝ) ^ ((12 : ℝ) / 80) :=
              mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr_pos.le (by exact_mod_cast hr_lt_q₀) (by norm_num))
                (by positivity)
      have hDr2_lt : D * r ^ 2 < 3 * q₀ ^ 2 := by
        have hsvg := (slice_iii_case1b_balance_td hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd).2.2.2.2.2.2.2.1
        have hg_lt : g < q₀ ^ 2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left g (mul_pos P.hs_pos (pow_pos P.hv_pos 2))) hsvg
        rw [hDr2]; nlinarith
      refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((15 : ℝ) / 8)).le
      have hR_eq : B_bd * (q₀ : ℝ) ^ ((15 : ℝ) / 8) = 3 * K_abc (1 / 80) ^ 2 * (q₀ : ℝ) ^ 2 := by
        dsimp only [B_bd]; rw [mul_assoc, ← Real.rpow_add hq_pos,
          show (1 : ℝ) / 8 + 15 / 8 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hR_eq]
      calc (D : ℝ) * (q₀ : ℝ) ^ ((15 : ℝ) / 8)
            < (D : ℝ) * (K_abc (1 / 80) ^ 2 * (r : ℝ) ^ 2) :=
              mul_lt_mul_of_pos_left hq158 (by exact_mod_cast hD_pos)
        _ = K_abc (1 / 80) ^ 2 * ((D * r ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ < K_abc (1 / 80) ^ 2 * (3 * (q₀ : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_left (by exact_mod_cast hDr2_lt) (by positivity)
        _ = 3 * K_abc (1 / 80) ^ 2 * (q₀ : ℝ) ^ 2 := by ring
    have hΦ_lt : (((g + 1) ^ 4 + (g + 1) ^ 3 * D + (g + 1) ^ 2 * D ^ 2 +
        (g + 1) * D ^ 3 + D ^ 4 : ℕ) : ℝ) < 5 * B_bd ^ 4 := by
      have hg1_pos : (0 : ℝ) ≤ ((g + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      have hB_pos : 0 < B_bd := by positivity
      have t4 : ((g + 1 : ℕ) : ℝ) ^ 4 < B_bd ^ 4 := pow_lt_pow_left₀ hg1_lt hg1_pos (by decide)
      have t3 : ((g + 1 : ℕ) : ℝ) ^ 3 * (D : ℝ) < B_bd ^ 4 := by
        calc ((g + 1 : ℕ) : ℝ) ^ 3 * (D : ℝ) < B_bd ^ 3 * B_bd :=
              mul_lt_mul' (pow_le_pow_left₀ hg1_pos hg1_lt.le 3) hD_lt hD_nn (by positivity)
          _ = B_bd ^ 4 := by ring
      have t2 : ((g + 1 : ℕ) : ℝ) ^ 2 * (D : ℝ) ^ 2 < B_bd ^ 4 := by
        calc ((g + 1 : ℕ) : ℝ) ^ 2 * (D : ℝ) ^ 2 < B_bd ^ 2 * B_bd ^ 2 :=
              mul_lt_mul' (pow_le_pow_left₀ hg1_pos hg1_lt.le 2) (pow_lt_pow_left₀ hD_lt hD_nn (by decide))
                (by positivity) (by positivity)
          _ = B_bd ^ 4 := by ring
      have t1 : ((g + 1 : ℕ) : ℝ) * (D : ℝ) ^ 3 < B_bd ^ 4 := by
        calc ((g + 1 : ℕ) : ℝ) * (D : ℝ) ^ 3 < B_bd * B_bd ^ 3 :=
              mul_lt_mul' hg1_lt.le (pow_lt_pow_left₀ hD_lt hD_nn (by decide)) (by positivity) hB_pos
          _ = B_bd ^ 4 := by ring
      have t0 : (D : ℝ) ^ 4 < B_bd ^ 4 := pow_lt_pow_left₀ hD_lt hD_nn (by decide)
      push_cast at t4 t3 t2 t1 ⊢; linarith
    have hq_le_Φ : (q₀ : ℝ) ≤ (((g + 1) ^ 4 + (g + 1) ^ 3 * D + (g + 1) ^ 2 * D ^ 2 +
        (g + 1) * D ^ 3 + D ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by positivity) hq₀_dvd_Φ5
    have h5B : 5 * B_bd ^ 4 = (405 * K_abc (1 / 80) ^ 8) * (q₀ : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp only [B_bd]
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 4,
        ← Real.rpow_mul hq_pos.le, show ((1 : ℝ) / 8) * ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]; ring
    refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq_pos ((1 : ℝ) / 2)).le
    have hL : (q₀ : ℝ) ^ ((1 : ℝ) / 2) * (q₀ : ℝ) ^ ((1 : ℝ) / 2) = (q₀ : ℝ) := by
      rw [← Real.rpow_add hq_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    rw [hL, ← h5B]
    exact lt_of_le_of_lt hq_le_Φ hΦ_lt
  refine ⟨hpart1, ?_⟩
  set Q₀ : ℕ := max (Nat.floor ((405 * K_abc (1 / 80) ^ 8) ^ 2)) 1
  set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
  refine ⟨(R ^ R) ^ 2, fun n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2, hrv⟩ ↦ ?_⟩
  have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
  have hbd := hpart1 hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2 hrv
  have hq_lt : (q₀ : ℝ) < (405 * K_abc (1 / 80) ^ 8) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hbd (by positivity) (by decide : 2 ≠ 0)
    rwa [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd
    (le_trans (Nat.le_floor hq_lt.le) (le_max_left _ _)) he1.le

private theorem no_sq_dvd_17351_in_53_131_td : ∀ q ∈ Finset.Icc 53 131, ¬ (q ^ 2 ∣ 17351) := by
  decide

private theorem not_q0_sq_dvd_phi5_31_td {q₀ : ℕ} (hq₀ : q₀.Prime) (hq53 : 53 ≤ q₀) :
    ¬ (q₀ ^ 2 ∣ σ 1 (31 ^ 4)) := by
  intro hd
  have hσ31 : σ 1 (31 ^ 4) = 5 * 11 * 17351 := by
    rw [sigma_one_prime_pow_td (by norm_num : Nat.Prime 31) 4]
    norm_num [Finset.sum_range_succ]
  rw [hσ31] at hd
  have hcop : Nat.Coprime (q₀ ^ 2) (5 * 11) :=
    ((hq₀.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega).mul_right
      (hq₀.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega)).pow_left 2
  have h17351 : q₀ ^ 2 ∣ 17351 := hcop.dvd_of_dvd_mul_left hd
  have hle131 : q₀ ≤ 131 := by
    have hle := Nat.le_of_dvd (by decide) h17351
    nlinarith
  exact no_sq_dvd_17351_in_53_131_td q₀ (Finset.mem_Icc.mpr ⟨hq53, hle131⟩) h17351

private theorem reciprocity_T1_step_td {q₀ r t k d : ℕ}
    (hq₀_pr : q₀.Prime) (hq₀_ge53 : 53 ≤ q₀) (hr_pr : r.Prime) (ht_pr : t.Prime)
    (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4)) (ht_dvd_σr : t ∣ σ 1 (r ^ 4))
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hfac : r ^ k * d = t ^ 2 + t + 1) :
    r ^ k ≤ d ^ 9 := by
  have hd_pos : 0 < d := by rcases Nat.eq_zero_or_pos d with rfl | hp; (rw [mul_zero] at hfac; omega); exact hp
  have : Fact t.Prime := ⟨ht_pr⟩
  have hσ_nat : t ∣ r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
    rw [sigma_one_prime_pow_td hr_pr 4] at ht_dvd_σr
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      show 1 + r + r ^ 2 + r ^ 3 + r ^ 4 = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 by ring] using ht_dvd_σr
  have hr5_z : (r : ZMod t) ^ 5 = 1 := by
    have hσ_z : ((r ^ 4 + r ^ 3 + r ^ 2 + r + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hσ_nat
    push_cast at hσ_z
    exact sub_eq_zero.mp (by linear_combination ((r : ZMod t) - 1) * hσ_z)
  have hrd_z : (r : ZMod t) ^ k * (d : ZMod t) = 1 := by
    have hc : ((r ^ k * d : ℕ) : ZMod t) = ((t ^ 2 + t + 1 : ℕ) : ZMod t) := by rw [hfac]
    push_cast at hc; simpa only [ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0), zero_add] using hc
  have hd5_z : (d : ZMod t) ^ 5 = 1 := by
    calc (d : ZMod t) ^ 5 = ((r : ZMod t) ^ 5) ^ k * (d : ZMod t) ^ 5 := by rw [hr5_z, one_pow, one_mul]
      _ = ((r : ZMod t) ^ k * (d : ZMod t)) ^ 5 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 5 k]
      _ = 1 := by rw [hrd_z, one_pow]
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have hd1 : d = 1 := by omega
    have hrkt_z : (r : ZMod t) ^ k = 1 := by simpa only [hd1, Nat.cast_one, mul_one] using hrd_z
    have hord_dvd5 : orderOf (r : ZMod t) ∣ 5 := orderOf_dvd_of_pow_eq_one hr5_z
    have hord_dvd_k : orderOf (r : ZMod t) ∣ k := orderOf_dvd_of_pow_eq_one hrkt_z
    have hcop_k5 : Nat.Coprime k 5 := by interval_cases k <;> decide
    have hord1 : orderOf (r : ZMod t) = 1 :=
      Nat.eq_one_of_dvd_one (hcop_k5 ▸ Nat.dvd_gcd hord_dvd_k hord_dvd5)
    have hr1_z : (r : ZMod t) = 1 := orderOf_eq_one_iff.mp hord1
    have ht_dvd5 : t ∣ 5 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hσ_z : ((r ^ 4 + r ^ 3 + r ^ 2 + r + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hσ_nat
      push_cast at hσ_z; rw [hr1_z] at hσ_z; norm_num at hσ_z ⊢; exact hσ_z
    have ht5 : t = 5 := (Nat.prime_dvd_prime_iff_eq ht_pr (by norm_num)).mp ht_dvd5
    rw [hd1, mul_one, ht5] at hfac
    have hr_dvd31 : r ∣ 31 := by
      have h31 : r ^ k = 31 := hfac
      exact h31 ▸ dvd_pow_self r (by omega)
    have hr31 : r = 31 := (Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp hr_dvd31
    exact not_q0_sq_dvd_phi5_31_td hq₀_pr hq₀_ge53 (hr31 ▸ hq2_dvd)
  have ht_dvd_d5 : t ∣ d ^ 5 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ d)),
      Nat.cast_pow, Nat.cast_one, hd5_z, sub_self]
  have hd5_gt1 : 1 < d ^ 5 := one_lt_pow₀ (by omega) (by decide)
  have ht_le : t ≤ d ^ 5 - 1 := Nat.le_of_dvd (by omega) ht_dvd_d5
  have hmul_lt : r ^ k * d < d ^ 10 := by
    rw [hfac]
    have h1 : t + 1 ≤ d ^ 5 := by omega
    calc t ^ 2 + t + 1 < (t + 1) ^ 2 := by nlinarith [ht_pr.two_le]
      _ ≤ (d ^ 5) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = d ^ 10 := by rw [← pow_mul]
  exact (Nat.lt_of_mul_lt_mul_right (a := d) (by simpa only [← pow_succ] using hmul_lt)).le

private theorem slice_iii_not3_rpow_close_td {q r K₁ M : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hK₁_nn : 0 ≤ K₁) (hM1 : 1 ≤ M)
    (hr4 : r ^ 4 < q ^ 2 * K₁ ^ 44)
    (hK₁2 : K₁ ^ 2 < 2 * M ^ 2 * q ^ ((1 : ℝ) / 24))
    (hstep1 : q ^ ((241 : ℝ) / 240) < M * r ^ ((41 : ℝ) / 40)) :
    q < 2 ^ 22 * M ^ 48 := by
  have hr4_r : r ^ 4 < 2 ^ 22 * M ^ 44 * q ^ ((35 : ℝ) / 12) := by
    have hK44 := pow_lt_pow_left₀ hK₁2 (pow_nonneg hK₁_nn 2) (by decide : 22 ≠ 0)
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul,
      ← Real.rpow_natCast (q ^ _) 22, ← Real.rpow_mul hq.le,
      show ((1 : ℝ) / 24) * ((22 : ℕ) : ℝ) = 11 / 12 by norm_num] at hK44
    calc r ^ 4 < q ^ 2 * K₁ ^ 44 := hr4
      _ < q ^ 2 * (2 ^ 22 * M ^ 44 * q ^ ((11 : ℝ) / 12)) :=
          mul_lt_mul_of_pos_left hK44 (by positivity)
      _ = 2 ^ 22 * M ^ 44 * q ^ ((35 : ℝ) / 12) := by
          have : q ^ 2 * q ^ ((11 : ℝ) / 12) = q ^ ((35 : ℝ) / 12) := by
            rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq]; congr 1; norm_num
          rw [← this]; ring
  have hq_493 : q ^ ((493 : ℝ) / 480) < 2 ^ ((902 : ℝ) / 40) * M ^ ((1964 : ℝ) / 40) := by
    have hpow4 := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 4 ≠ 0)
    refine lt_of_mul_lt_mul_right ?_ (Real.rpow_pos_of_pos hq ((1435 : ℝ) / 480)).le
    have hL : q ^ ((493 : ℝ) / 480) * q ^ ((1435 : ℝ) / 480) = (q ^ ((241 : ℝ) / 240)) ^ 4 := by
      rw [← Real.rpow_add hq, ← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq.le]; congr 1; norm_num
    have hR : (M * r ^ ((41 : ℝ) / 40)) ^ 4 = M ^ 4 * (r ^ 4) ^ ((41 : ℝ) / 40) := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ _) 4, ← Real.rpow_mul hr.le,
        ← Real.rpow_natCast r 4, ← Real.rpow_mul hr.le]; congr 2; ring
    have hR2 : M ^ 4 * (2 ^ 22 * M ^ 44 * q ^ ((35 : ℝ) / 12)) ^ ((41 : ℝ) / 40) =
        (2 ^ ((902 : ℝ) / 40) * M ^ ((1964 : ℝ) / 40)) * q ^ ((1435 : ℝ) / 480) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) 22, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast M 44, ← Real.rpow_mul (by linarith),
        ← Real.rpow_mul hq.le,
        show ((22 : ℕ) : ℝ) * (41 / 40 : ℝ) = (902 : ℝ) / 40 by norm_num,
        show ((35 : ℝ) / 12) * (41 / 40 : ℝ) = (1435 : ℝ) / 480 by norm_num]
      have hM_comb : M ^ 4 * M ^ (((44 : ℕ) : ℝ) * (41 / 40 : ℝ)) = M ^ ((1964 : ℝ) / 40) := by
        rw [← Real.rpow_natCast M 4, ← Real.rpow_add (by linarith)]; congr 1; norm_num
      calc M ^ 4 * (2 ^ ((902 : ℝ) / 40) * M ^ (((44 : ℕ) : ℝ) * (41 / 40 : ℝ)) * q ^ ((1435 : ℝ) / 480))
            = 2 ^ ((902 : ℝ) / 40) * (M ^ 4 * M ^ (((44 : ℕ) : ℝ) * (41 / 40 : ℝ))) * q ^ ((1435 : ℝ) / 480) := by ring
        _ = _ := by rw [hM_comb]
    rw [hL, ← hR2]
    calc (q ^ ((241 : ℝ) / 240)) ^ 4 < M ^ 4 * (r ^ 4) ^ ((41 : ℝ) / 40) := hR ▸ hpow4
      _ < M ^ 4 * (2 ^ 22 * M ^ 44 * q ^ ((35 : ℝ) / 12)) ^ ((41 : ℝ) / 40) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hr4_r (by norm_num)) (by positivity)
  have hroot := Real.rpow_lt_rpow (by positivity) hq_493 (by norm_num : (0 : ℝ) < 480 / 493)
  rw [← Real.rpow_mul hq.le, show ((493 : ℝ) / 480) * (480 / 493) = 1 by norm_num,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by linarith)] at hroot
  have h2_le : (2 : ℝ) ^ (((902 : ℝ) / 40) * (480 / 493)) ≤ 2 ^ 22 := by
    rw [← Real.rpow_natCast (2 : ℝ) 22]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hM_le : M ^ (((1964 : ℝ) / 40) * (480 / 493)) ≤ M ^ 48 := by
    rw [← Real.rpow_natCast M 48]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  exact lt_of_lt_of_le hroot (mul_le_mul h2_le hM_le (by positivity) (by positivity))

/-- **[Block 2 — Theorem 7 (100% of `3 ∤ n` Slice (iii) Case 1b Is Finite, Zero-`Poly` `EffectiveABC` Alone)]**:
Via the `t ∣ d_t ^ 5 - 1` reciprocity miracle (`d_t = 1 ⇒ r = 31`, `Φ₅(31) = 5 * 11 * 17351`):
1. Unconditionally **`r ^ 4 < q₀ ^ 2 * K₁ ^ 44`**;
2. Under `EffectiveABCConjectureStmt K_abc` alone: **`(q₀ : ℝ) < 2 ^ 22 * (max 1 (K_abc (1 / 240))) ^ 48`**
   (hence `∃ B : ℕ, n ≤ B` for ALL `3 ∤ n` Slice (iii) Case 1b OPNs)! -/
theorem slice_iii_case1b_not_three_dvd_total_finite_zero_poly
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        let K₁ := (P.m / radical P.m) / r
        r ^ 4 < q₀ ^ 2 * K₁ ^ 44 ∧
        (q₀ : ℝ) < 2 ^ 22 * (max 1 (K_abc (1 / 240))) ^ 48) ∧
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, P.m.factorization r = 2 ∧ q₀ ^ 2 ∣ σ 1 (r ^ 4)) → n ≤ B) := by
  have hpart1 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        let K₁ := (P.m / radical P.m) / r
        r ^ 4 < q₀ ^ 2 * K₁ ^ 44 ∧
        (q₀ : ℝ) < 2 ^ 22 * (max 1 (K_abc (1 / 240))) ^ 48 := by
    intro n q₀ r hodd hperf h3 htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd K₁
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨_, _, _, _, _, _, _, _, hq₀_ge53, _, _⟩ :=
      slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
    obtain ⟨_, _, hK₁_ge3, h1b⟩ :=
      slice_iii_case1b_collapse_zero_poly hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    obtain ⟨hbal, _, _, hσM₁₂, hM₂'_le, hσM₂'_lt, _, hsvg_lt, hnot3⟩ :=
      slice_iii_case1b_balance_td hodd hperf htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2_dvd
    obtain ⟨hT₃1, hS₁₁_emp, hK₁_ge5, hσM₁₂_dvd⟩ := hnot3 h3
    set g := eulerGeneratorCofactor P q₀
    set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 2)
    set S₂ := (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s)
    set M₁₂ := ∏ s ∈ S₁₂, s
    set M₂' := ∏ s ∈ S₂.erase r, s ^ P.m.factorization s
    have hM₁₂_pos : 0 < M₁₂ := Finset.prod_pos fun s hs ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
    have hM₂'_pos : 0 < M₂' := Finset.prod_pos fun s hs ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)).pos _
    have hσM₁₂_pos : 0 < σ 1 (M₁₂ ^ 2) := lt_of_lt_of_le (pow_pos hM₁₂_pos 2) (sigma_one_ge_self_td (pow_pos hM₁₂_pos 2))
    have hσM₂'_pos : 0 < σ 1 (M₂' ^ 2) := lt_of_lt_of_le (pow_pos hM₂'_pos 2) (sigma_one_ge_self_td (pow_pos hM₂'_pos 2))
    have hg_pos : 0 < g :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
    have hbal3 : (P.s * P.v ^ 2) * g * σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4) * σ 1 (M₂' ^ 2) =
        q₀ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by
      have hT : (if P.m.factorization 3 = 1 then 3 else 1) = 1 := hT₃1
      have hM11 : ∏ s ∈ (P.m.primeFactors.erase q₀).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 1), s = 1 := by
        rw [hS₁₁_emp, Finset.prod_empty]
      have hσ1 : σ 1 1 = 1 := by rw [sigma_one_apply]; decide
      simpa only [hT, hM11, one_pow, hσ1, mul_one] using hbal
    -- Part A: Unconditional `r ^ 4 < q₀ ^ 2 * K₁ ^ 44`.
    set B_fac : ℕ := (P.s * P.v ^ 2) * g * σ 1 (M₂' ^ 2)
    have hB_pos : 0 < B_fac := mul_pos (mul_pos (mul_pos P.hs_pos (pow_pos P.hv_pos 2)) hg_pos) hσM₂'_pos
    have hB_lt : B_fac < 2 * q₀ ^ 2 * K₁ ^ 4 := by
      calc B_fac = ((P.s * P.v ^ 2) * g) * σ 1 (M₂' ^ 2) := rfl
        _ < q₀ ^ 2 * (2 * K₁ ^ 4) := Nat.mul_lt_mul_of_lt_of_le' hsvg_lt hσM₂'_lt.le hσM₂'_pos
        _ = 2 * q₀ ^ 2 * K₁ ^ 4 := by ring
    set T_r := S₁₂.filter (fun t ↦ r ∣ t ^ 2 + t + 1)
    set T₀ := T_r.filter (fun t ↦ ¬ (t ∣ σ 1 (r ^ 4)))
    set T₁ := T_r.filter (fun t ↦ t ∣ σ 1 (r ^ 4))
    set k : ℕ → ℕ := fun t ↦ (t ^ 2 + t + 1).factorization r
    have ha_le4 : (σ 1 (M₁₂ ^ 2)).factorization r ≤ 4 := by
      have hr_ndvd_M2' : ¬ (r ∣ M₂') := fun hd ↦ by
        obtain ⟨s, hs, hrs⟩ := hr_pr.prime.exists_mem_finset_dvd hd
        have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)
        exact Finset.ne_of_mem_erase hs ((Nat.prime_dvd_prime_iff_eq hr_pr hs_pr).mp (hr_pr.dvd_of_dvd_pow hrs)).symm
      have hcop : Nat.Coprime (r ^ 4) (M₂' ^ 2) := (hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_M2').pow 4 2
      have hle := Nat.factorization_le_iff_dvd hσM₁₂_pos.ne' (mul_ne_zero (pow_ne_zero 4 hr_pr.ne_zero) (pow_ne_zero 2 hM₂'_pos.ne')) |>.mpr hσM₁₂_dvd r
      rw [Nat.factorization_mul (pow_ne_zero 4 hr_pr.ne_zero) (pow_ne_zero 2 hM₂'_pos.ne'), add_apply,
        hr_pr.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hr_ndvd_M2' (hr_pr.dvd_of_dvd_pow hd)), add_zero] at hle
      exact hle
    have ha_sum : (σ 1 (M₁₂ ^ 2)).factorization r = (∑ t ∈ T₀, k t) + (∑ t ∈ T₁, k t) := by
      rw [hσM₁₂, Nat.factorization_prod_apply fun _ _ ↦ by positivity]
      have hTr_eq : ∑ t ∈ S₁₂, k t = ∑ t ∈ T_r, k t := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnot ↦ ?_
        have : ¬ (r ∣ t ^ 2 + t + 1) := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hd⟩)
        exact Nat.factorization_eq_zero_of_not_dvd this
      rw [hTr_eq, ← Finset.sum_filter_add_sum_filter_not T_r (fun t ↦ ¬ (t ∣ σ 1 (r ^ 4)))]
      congr 1; apply Finset.sum_congr _ fun _ _ ↦ rfl
      ext t; simp only [T₁, Finset.mem_filter, not_not]
    set a₀ := ∑ t ∈ T₀, k t
    set a₁ := ∑ t ∈ T₁, k t
    set b := 4 - (a₀ + a₁)
    have hsum4 : b + a₀ + a₁ = 4 := by omega
    have hrb_dvd : r ^ b ∣ B_fac := by
      have hr4_dvd_lhs : r ^ 4 ∣ (B_fac * σ 1 (M₁₂ ^ 2)) * σ 1 (r ^ 4) := by
        have heq : (B_fac * σ 1 (M₁₂ ^ 2)) * σ 1 (r ^ 4) = q₀ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by
          rw [← hbal3]; dsimp only [B_fac]; ring
        rw [heq]; exact ⟨q₀ ^ 2 * M₁₂ ^ 2 * M₂' ^ 2, by ring⟩
      have hcr4 : Nat.Coprime (r ^ 4) (σ 1 (r ^ 4)) := (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
        rw [sigma_one_prime_pow_td hr_pr 4, Finset.sum_range_succ'] at hd; simp only [pow_zero] at hd
        exact hr_pr.not_dvd_one ((Nat.dvd_add_right
          (Finset.dvd_sum fun i _ ↦ dvd_pow_self r (Nat.succ_ne_zero i))).mp hd)).pow_left 4
      have hr4_Bσ : r ^ 4 ∣ B_fac * σ 1 (M₁₂ ^ 2) := hcr4.dvd_of_dvd_mul_right hr4_dvd_lhs
      have hv := (hr_pr.pow_dvd_iff_le_factorization (mul_ne_zero hB_pos.ne' hσM₁₂_pos.ne')).mp hr4_Bσ
      rw [Nat.factorization_mul hB_pos.ne' hσM₁₂_pos.ne', add_apply, ha_sum] at hv
      exact (hr_pr.pow_dvd_iff_le_factorization hB_pos.ne').mpr (by omega)
    have hT₀_dvd : (∏ t ∈ T₀, t ^ 2) ∣ B_fac := by
      refine prod_prime_pow_dvd_of_dvd_td
        (fun t ht ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1)) fun t ht ↦ ?_
      have ht_Tr := (Finset.mem_filter.mp ht).1
      have ht_ndvd_σr := (Finset.mem_filter.mp ht).2
      have ht_S12 := (Finset.mem_filter.mp ht_Tr).1
      have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht_S12).1)
      have ht_mod3 := (Finset.mem_filter.mp ht_S12).2.2
      have ht2_lhs : t ^ 2 ∣ B_fac * (σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4)) := by
        have heq : B_fac * (σ 1 (M₁₂ ^ 2) * σ 1 (r ^ 4)) = q₀ ^ 2 * M₁₂ ^ 2 * r ^ 4 * M₂' ^ 2 := by
          rw [← hbal3]; dsimp only [B_fac]; ring
        rw [heq]
        have ht_M12 : t ∣ M₁₂ := Finset.dvd_prod_of_mem id ht_S12
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht_M12 2) _) _) _
      have hc1 : Nat.Coprime t (σ 1 (M₁₂ ^ 2)) := by
        rw [hσM₁₂]; exact Nat.Coprime.prod_right fun s _ ↦
          ht_pr.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_td ht_pr ht_mod3 s)
      have hc2 : Nat.Coprime t (σ 1 (r ^ 4)) := ht_pr.coprime_iff_not_dvd.mpr ht_ndvd_σr
      exact ((hc1.mul_right hc2).pow_left 2).dvd_of_dvd_mul_right ht2_lhs
    have hrb_T₀_le : r ^ b * (∏ t ∈ T₀, t ^ 2) ≤ B_fac := by
      have hcop : Nat.Coprime (r ^ b) (∏ t ∈ T₀, t ^ 2) :=
        (Nat.Coprime.prod_right fun t ht ↦ by
          have ht_S12 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht_S12).1)
          have hne : r ≠ t := fun h ↦ by
            have := (Finset.mem_filter.mp ht_S12).2.1; subst h; omega
          exact ((Nat.coprime_primes hr_pr ht_pr).mpr hne).pow_right 2).pow_left b
      exact Nat.le_of_dvd hB_pos (hcop.mul_dvd_of_dvd_of_dvd hrb_dvd hT₀_dvd)
    have hrba₀_lt : r ^ (b + a₀) < 32 * q₀ ^ 2 * K₁ ^ 4 := by
      have hra₀_le : r ^ a₀ ≤ 2 ^ T₀.card * ∏ t ∈ T₀, t ^ 2 := by
        dsimp only [a₀]; rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun t ht ↦ ?_
        have ht_S12 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht_S12).1)
        have ht2_le := ht_pr.two_le
        have hord : r ^ k t ≤ t ^ 2 + t + 1 := Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd _ r)
        nlinarith
      have hcard_le4 : T₀.card ≤ 4 := by
        have h1 : T₀.card ≤ a₀ := by
          dsimp only [a₀]
          calc T₀.card = ∑ _t ∈ T₀, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ t ∈ T₀, k t := Finset.sum_le_sum fun t ht ↦
                (hr_pr.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        omega
      calc r ^ (b + a₀) = r ^ b * r ^ a₀ := pow_add r b a₀
        _ ≤ r ^ b * (2 ^ T₀.card * ∏ t ∈ T₀, t ^ 2) := Nat.mul_le_mul_left _ hra₀_le
        _ = 2 ^ T₀.card * (r ^ b * ∏ t ∈ T₀, t ^ 2) := by ring
        _ ≤ 2 ^ T₀.card * B_fac := Nat.mul_le_mul_left _ hrb_T₀_le
        _ < 2 ^ T₀.card * (2 * q₀ ^ 2 * K₁ ^ 4) := Nat.mul_lt_mul_of_pos_left hB_lt (by positivity)
        _ = 2 ^ (T₀.card + 1) * q₀ ^ 2 * K₁ ^ 4 := by rw [pow_succ]; ring
        _ ≤ 32 * q₀ ^ 2 * K₁ ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            ((Nat.pow_le_pow_right (by decide) (by omega : T₀.card + 1 ≤ 5)).trans (by decide : 2 ^ 5 ≤ 32)))
    -- Reciprocity bound on `T₁`: `r ^ a₁ ≤ K₁ ^ 36`.
    set d_fn : ℕ → ℕ := fun t ↦ (t ^ 2 + t + 1) / r ^ k t
    have hprod_d_le : (∏ t ∈ T₁, d_fn t) ≤ K₁ ^ 4 := by
      have hprod_dvd_σ : (∏ t ∈ T₁, (t ^ 2 + t + 1)) ∣ σ 1 (M₁₂ ^ 2) := by
        rw [hσM₁₂]
        exact Finset.prod_dvd_prod_of_subset _ _ _ fun t ht ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      have hprod_d_dvd : (∏ t ∈ T₁, d_fn t) ∣ r ^ 4 * M₂' ^ 2 :=
        dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t _ ↦ Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ r))
          (dvd_trans hprod_dvd_σ hσM₁₂_dvd)
      have hcop_r : Nat.Coprime (∏ t ∈ T₁, d_fn t) (r ^ 4) :=
        (Nat.Coprime.prod_left fun t _ ↦
          (hr_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hr_pr (by positivity))).symm).pow_right 4
      have hdvd_M2' : (∏ t ∈ T₁, d_fn t) ∣ M₂' ^ 2 := hcop_r.dvd_of_dvd_mul_left hprod_d_dvd
      exact le_trans (Nat.le_of_dvd (pow_pos hM₂'_pos 2) hdvd_M2')
        (le_trans (Nat.pow_le_pow_left hM₂'_le 2) (by rw [← pow_mul]))
    have hra₁_le : r ^ a₁ ≤ K₁ ^ 36 := by
      have hstep_t : ∀ t ∈ T₁, r ^ k t ≤ (d_fn t) ^ 9 := fun t ht ↦ by
        have ht_Tr := (Finset.mem_filter.mp ht).1
        have ht_dvd_σr := (Finset.mem_filter.mp ht).2
        have ht_S12 := (Finset.mem_filter.mp ht_Tr).1
        have hr_dvd_t := (Finset.mem_filter.mp ht_Tr).2
        have ht_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ht_S12).1)
        have hkt_ge1 : 1 ≤ k t := (hr_pr.dvd_iff_one_le_factorization (by positivity)).mp hr_dvd_t
        have hkt_le4 : k t ≤ 4 := le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht) (by omega)
        exact reciprocity_T1_step_td hq₀_pr hq₀_ge53 hr_pr ht_pr hq2_dvd ht_dvd_σr hkt_ge1 hkt_le4
          (Nat.mul_div_cancel' (Nat.ordProj_dvd _ r))
      dsimp only [a₁]; rw [← Finset.prod_pow_eq_pow_sum]
      calc ∏ t ∈ T₁, r ^ k t ≤ ∏ t ∈ T₁, (d_fn t) ^ 9 := Finset.prod_le_prod hstep_t
        _ = (∏ t ∈ T₁, d_fn t) ^ 9 := Finset.prod_pow T₁ 9 d_fn
        _ ≤ (K₁ ^ 4) ^ 9 := Nat.pow_le_pow_left hprod_d_le 9
        _ = K₁ ^ 36 := by rw [← pow_mul]
    have hr4_lt : r ^ 4 < q₀ ^ 2 * K₁ ^ 44 := by
      have h32_lt : 32 < K₁ ^ 4 :=
        lt_of_lt_of_le (by decide : 32 < 5 ^ 4) (Nat.pow_le_pow_left hK₁_ge5 4)
      calc r ^ 4 = r ^ (b + a₀) * r ^ a₁ := by rw [← pow_add, hsum4]
        _ < (32 * q₀ ^ 2 * K₁ ^ 4) * K₁ ^ 36 :=
            Nat.mul_lt_mul_of_lt_of_le' hrba₀_lt hra₁_le (pow_pos hr_pr.pos _)
        _ = 32 * (q₀ ^ 2 * K₁ ^ 40) := by ring
        _ < K₁ ^ 4 * (q₀ ^ 2 * K₁ ^ 40) := Nat.mul_lt_mul_of_pos_right h32_lt (by positivity)
        _ = q₀ ^ 2 * K₁ ^ 44 := by ring
    -- Part B: `EffectiveABC` at `ε = 1 / 240` ⇒ `q₀ < 2 ^ 22 * (max 1 (K_abc (1 / 240))) ^ 48`.
    obtain ⟨hstep1, hstep2⟩ := h1b K_abc hABC (1 / 240 : ℝ) (by norm_num)
    set M : ℝ := max 1 (K_abc (1 / 240))
    have hKM : K_abc (1 / 240) ≤ M := le_max_right _ _
    have hK₁2_lt : (K₁ : ℝ) ^ 2 < 2 * M ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 24) := by
      have hle : K₁ ^ 2 ≤ g * K₁ ^ 2 := Nat.le_mul_of_pos_left _ hg_pos
      have h2 : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * K_abc (1 / 240) ^ 2 * (q₀ : ℝ) ^ ((1 : ℝ) / 24) := by
        simpa only [show (10 : ℝ) * (1 / 240 : ℝ) = 1 / 24 by norm_num] using hstep2
      have h3' := lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hABC _ (by norm_num)).1.le hKM 2) (by norm_num))
        (Real.rpow_nonneg (Nat.cast_nonneg q₀) _))
      exact lt_of_le_of_lt (by exact_mod_cast hle) h3'
    have hstep1M : (q₀ : ℝ) ^ ((241 : ℝ) / 240) < M * (r : ℝ) ^ ((41 : ℝ) / 40) := by
      have h1 : (q₀ : ℝ) ^ ((241 : ℝ) / 240) < K_abc (1 / 240) * (r : ℝ) ^ ((41 : ℝ) / 40) := by
        simpa only [show (1 : ℝ) + 1 / 240 = 241 / 240 by norm_num,
          show (1 : ℝ) + 6 * (1 / 240 : ℝ) = 41 / 40 by norm_num] using hstep1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg (Nat.cast_nonneg r) _))
    exact ⟨hr4_lt, slice_iii_not3_rpow_close_td (Nat.cast_pos.mpr hq₀_pr.pos) (Nat.cast_pos.mpr hr_pr.pos)
      (Nat.cast_nonneg K₁) (le_max_left _ _) (by exact_mod_cast hr4_lt) hK₁2_lt hstep1M⟩
  refine ⟨hpart1, ?_⟩
  set Q₀ : ℕ := max (Nat.floor (2 ^ 22 * (max 1 (K_abc (1 / 240))) ^ 48)) 1
  set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
  refine ⟨(R ^ R) ^ 2, fun n hodd hperf h3 htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2⟩ ↦ ?_⟩
  have he1 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
  have hbd := (hpart1 hodd hperf h3 htierC P hα1 hq₀ hp_dvd hq₀_mod3 hr hr2 hq2).2
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd
    (le_trans (Nat.le_floor hbd.le) (le_max_left _ _)) he1.le

/-- **[Block 2 — Theorem 8 (Unified Surviving Pocket of Slice (iii) Case 1b, Zero-`Poly` `EffectiveABC` Alone)]**:
Under `EffectiveABCConjectureStmt K_abc` alone, `∃ B : ℕ` such that every Slice (iii) Case 1b OPN
with `B < n` satisfies `3 ∣ n ∧ r % 3 = 1 ∧ ¬ (r ∣ P.v) ∧ ¬ (q₀ ^ 3 ∣ σ 1 (r ^ 4))`! -/
theorem slice_iii_case1b_surviving_pocket_zero_poly
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 → B < n →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        ∀ r ∈ P.m.primeFactors, P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
        3 ∣ n ∧ r % 3 = 1 ∧ ¬ (r ∣ P.v) ∧ ¬ (q₀ ^ 3 ∣ σ 1 (r ^ 4)) := by
  obtain ⟨_, ⟨B₁, hB₁⟩, _, ⟨B₂, hB₂⟩⟩ := slice_iii_case1b_q0_cube_and_r_mod3_eq2_finite_zero_poly K_abc hABC
  obtain ⟨_, ⟨B₃, hB₃⟩⟩ := slice_iii_case1b_r_dvd_v_finite_zero_poly K_abc hABC
  obtain ⟨_, ⟨B₄, hB₄⟩⟩ := slice_iii_case1b_not_three_dvd_total_finite_zero_poly K_abc hABC
  refine ⟨max (max B₁ B₂) (max B₃ B₄), fun n hodd hperf htierC hBn P hα1 q₀ hq₀ hp_dvd hq₀_mod3 r hr hr2 hq2 ↦ ?_⟩
  have hB1_lt : B₁ < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hBn
  have hB2_lt : B₂ < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hBn
  have hB3_lt : B₃ < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hBn
  have hB4_lt : B₄ < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hBn
  have h3 : 3 ∣ n := by
    by_contra hnot3
    exact not_le_of_gt hB4_lt (hB₄ n hodd hperf hnot3 htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2⟩)
  have hrmod1 : r % 3 = 1 := by
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq53 := (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).2.2.2.2.2.2.2.2.1
    have hne0 : r % 3 ≠ 0 := fun h0 ↦ by
      have hr3 : r = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rw [hr3, sigma_one_prime_pow_td Nat.prime_three 4] at hq2
      have hσ34 : ∑ i ∈ Finset.range (4 + 1), 3 ^ i = 11 ^ 2 := by decide
      rw [hσ34] at hq2
      have hq11 := (Nat.prime_dvd_prime_iff_eq hq₀_pr (by norm_num)).mp
        (hq₀_pr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q₀ (by decide)) hq2))
      omega
    have hne2 : r % 3 ≠ 2 := fun h2 ↦
      not_le_of_gt hB2_lt (hB₂ n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2, h2⟩)
    omega
  have hrv : ¬ (r ∣ P.v) := fun h ↦
    not_le_of_gt hB3_lt (hB₃ n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, hq2, h⟩)
  have hq3 : ¬ (q₀ ^ 3 ∣ σ 1 (r ^ 4)) := fun h ↦
    not_le_of_gt hB1_lt (hB₁ n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, hr2, h⟩)
  exact ⟨h3, hrmod1, hrv, hq3⟩

/-! ### Block 3 — Slice (i) `r₀ ≠ 71, 103`, `max(S₁₁)` Dichotomy, `P.v = 1` Anatomy, & Anti-Spoof -/

private def powModTD (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | f + 1 => if e == 0 then 1 % m else
      let h := powModTD ((b * b) % m) (e / 2) m f
      if e % 2 == 1 then (b * h) % m else h

private theorem powModTD_eq : ∀ (f b e m : ℕ), e < 2 ^ f → powModTD b e m f = b ^ e % m
  | 0, _, e, _, hlt => by rw [show e = 0 by omega, pow_zero]; rfl
  | f + 1, b, e, m, hlt => by
    unfold powModTD; split_ifs with h0 h1
    · rw [beq_iff_eq.mp h0, pow_zero]
    · have he1 : e % 2 = 1 := beq_iff_eq.mp h1
      rw [powModTD_eq f ((b * b) % m) (e / 2) m (by rw [pow_succ'] at hlt; omega),
        Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul, ← Nat.mul_mod, ← pow_succ',
        show 2 * (e / 2) + 1 = e by omega]
    · have he0 : e % 2 = 0 := by have := beq_iff_eq.not.mp h1; omega
      rw [powModTD_eq f ((b * b) % m) (e / 2) m (by rw [pow_succ'] at hlt; omega),
        ← Nat.pow_mod, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]

private theorem zmod_pow_eq_one_iff_powMod_td {p a e fuel : ℕ} (hp1 : 1 < p) (hf : e < 2 ^ fuel) :
    ((a : ZMod p) ^ e = 1) ↔ powModTD a e p fuel = 1 := by
  rw [powModTD_eq fuel a e p hf, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]

private theorem prime_dvd_list_prod_td {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ y ∈ L, q ∣ y
  | [], h => absurd h hq.not_dvd_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨y, hy, hqy⟩ := prime_dvd_list_prod_td hq t ht
      exact ⟨y, List.mem_cons_of_mem a hy, hqy⟩

private theorem prime_of_pratt_td (p a fuel : ℕ) (L : List (ℕ × ℕ))
    (hp1 : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (hfac : (L.map fun x ↦ x.1 ^ x.2).prod = p - 1)
    (hpr : ∀ x ∈ L, x.1.Prime)
    (hfull : powModTD a (p - 1) p fuel = 1)
    (hchk : L.all (fun x ↦ powModTD a ((p - 1) / x.1) p fuel != 1) = true) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ((zmod_pow_eq_one_iff_powMod_td hp1 hfuel).mpr hfull)
    fun q hq hq_dvd ↦ ?_
  rw [← hfac] at hq_dvd
  obtain ⟨y, hy_mem, hq_dvd_y⟩ := prime_dvd_list_prod_td hq _ hq_dvd
  obtain ⟨x, hx_mem, rfl⟩ := List.mem_map.mp hy_mem
  have hq_eq : x.1 = q := ((Nat.prime_dvd_prime_iff_eq hq (hpr x hx_mem)).mp (hq.dvd_of_dvd_pow hq_dvd_y)).symm
  have hne : powModTD a ((p - 1) / q) p fuel ≠ 1 :=
    hq_eq ▸ bne_iff_ne.mp (List.all_eq_true.mp hchk x hx_mem)
  exact fun h1 ↦ hne ((zmod_pow_eq_one_iff_powMod_td hp1 (lt_of_le_of_lt (Nat.div_le_self _ _) hfuel)).mp h1)

private theorem dvd_three_pow_add_one_of_powMod_td {r₀ q fuel : ℕ} (hq1 : 1 < q)
    (hf : r₀ < 2 ^ fuel) (h : powModTD 3 r₀ q fuel = q - 1) : q ∣ 3 ^ r₀ + 1 := by
  have hmod : 3 ^ r₀ % q = q - 1 := by rwa [← powModTD_eq fuel 3 r₀ q hf]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod, Nat.mod_eq_of_lt hq1,
    Nat.sub_add_cancel (by omega), Nat.mod_self]

private theorem prime_82219_td : Nat.Prime 82219 :=
  prime_of_pratt_td 82219 2 18 [(2, 1), (3, 1), (71, 1), (193, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · norm_num
        rcases List.mem_cons.mp h3 with rfl | h4; · norm_num
        exact absurd h4 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_3099719989_td : Nat.Prime 3099719989 :=
  prime_of_pratt_td 3099719989 2 32 [(2, 2), (3, 4), (71, 1), (127, 1), (1061, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · norm_num
        rcases List.mem_cons.mp h3 with rfl | h4; · norm_num
        rcases List.mem_cons.mp h4 with rfl | h5; · norm_num
        exact absurd h5 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_18061_td : Nat.Prime 18061 :=
  prime_of_pratt_td 18061 6 16 [(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · norm_num
        rcases List.mem_cons.mp h3 with rfl | h4; · norm_num
        rcases List.mem_cons.mp h4 with rfl | h5; · norm_num
        exact absurd h5 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_1481003_td : Nat.Prime 1481003 :=
  prime_of_pratt_td 1481003 2 22 [(2, 1), (41, 1), (18061, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · exact prime_18061_td
        exact absurd h3 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_2962007_td : Nat.Prime 2962007 :=
  prime_of_pratt_td 2962007 5 23 [(2, 1), (1481003, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · exact prime_1481003_td
        exact absurd h2 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_3661040653_td : Nat.Prime 3661040653 :=
  prime_of_pratt_td 3661040653 2 32 [(2, 2), (3, 1), (103, 1), (2962007, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · norm_num
        rcases List.mem_cons.mp h3 with rfl | h4; · exact prime_2962007_td
        exact absurd h4 List.not_mem_nil)
    (by decide) (by decide)

private theorem prime_398581_td : Nat.Prime 398581 :=
  prime_of_pratt_td 398581 2 20 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (73, 1)]
    (by decide) (by decide) (by decide)
    (by intro x hx; rcases List.mem_cons.mp hx with rfl | h1; · norm_num
        rcases List.mem_cons.mp h1 with rfl | h2; · norm_num
        rcases List.mem_cons.mp h2 with rfl | h3; · norm_num
        rcases List.mem_cons.mp h3 with rfl | h4; · norm_num
        rcases List.mem_cons.mp h4 with rfl | h5; · norm_num
        rcases List.mem_cons.mp h5 with rfl | h6; · norm_num
        exact absurd h6 List.not_mem_nil)
    (by decide) (by decide)

private theorem slice_i_all_other_exp_one_td {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h3m : 3 ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    ∀ q ∈ P.m.primeFactors, q ≠ 3 → P.m.factorization q = 1 := by
  have hm_pos := m_pos_td P
  have hK'1 : nonGeneratorExcess P 3 = 1 :=
    (tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd).2.1
  intro q hq hq3
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  have hge1 : 1 ≤ P.m.factorization q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
  by_contra hne1
  have hq_S2 : q ∈ (P.m.primeFactors.erase 3).filter (fun r ↦ 2 ≤ P.m.factorization r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq3, hq⟩, by omega⟩
  have hprod := nonGeneratorExcess_eq_prod_S2_td P h3m
  rw [hK'1] at hprod
  have hdvd : q ^ (P.m.factorization q - 1) ∣ 1 := by
    have h := Finset.dvd_prod_of_mem (fun x ↦ x ^ (P.m.factorization x - 1)) hq_S2
    rwa [← hprod] at h
  have hge2 : 2 ≤ q ^ (P.m.factorization q - 1) := le_trans hq_pr.two_le (Nat.le_self_pow (by omega) q)
  have hle1 := Nat.le_of_dvd one_pos hdvd
  omega

private theorem slice_i_two_prime_seven_cube_contra_td {n q₁ q₂ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h3m : 3 ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq₁3 : q₁ ≠ 3) (hq₂3 : q₂ ≠ 3) (hne : q₁ ≠ q₂)
    (hq₁_m : q₁ ∣ P.m) (hq₂_m : q₂ ∣ P.m)
    (h73 : 7 ^ 3 ∣ (q₁ ^ 2 + q₁ + 1) * (q₂ ^ 2 + q₂ + 1)) : False := by
  have hm_pos := m_pos_td P
  have hall := slice_i_all_other_exp_one_td hodd hperf htierC P hα1 h3m hp_dvd
  have heq₁ : P.m.factorization q₁ = 1 :=
    hall q₁ ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq₁, hq₁_m⟩) hq₁3
  have heq₂ : P.m.factorization q₂ = 1 :=
    hall q₂ ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq₂, hq₂_m⟩) hq₂3
  have hcop12 : Nat.Coprime (q₁ ^ 2) (q₂ ^ 2) := ((Nat.coprime_primes hq₁ hq₂).mpr hne).pow 2 2
  have h12_dvd : q₁ ^ 2 * q₂ ^ 2 ∣ P.m ^ 2 :=
    hcop12.mul_dvd_of_dvd_of_dvd (pow_dvd_pow_of_dvd hq₁_m 2) (pow_dvd_pow_of_dvd hq₂_m 2)
  have hcop_rest : Nat.Coprime (q₁ ^ 2 * q₂ ^ 2) (P.m ^ 2 / (q₁ ^ 2 * q₂ ^ 2)) := by
    have hq_ndvd : ∀ q, q.Prime → P.m.factorization q = 1 → q ^ 2 ∣ q₁ ^ 2 * q₂ ^ 2 →
        ¬ (q ∣ P.m ^ 2 / (q₁ ^ 2 * q₂ ^ 2)) := fun q hq he1 hqd hd ↦ by
      have hq3 : q ^ 3 ∣ P.m ^ 2 := by
        rw [← Nat.mul_div_cancel' h12_dvd, show q ^ 3 = q ^ 2 * q by ring]
        exact mul_dvd_mul hqd hd
      have hv := (hq.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hq3
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv; omega
    exact ((hq₁.coprime_iff_not_dvd.mpr (hq_ndvd q₁ hq₁ heq₁ (dvd_mul_right _ _))).pow_left 2).mul_left
      ((hq₂.coprime_iff_not_dvd.mpr (hq_ndvd q₂ hq₂ heq₂ (dvd_mul_left _ _))).pow_left 2)
  have hσ_dvd_2n : (q₁ ^ 2 + q₁ + 1) * (q₂ ^ 2 + q₂ + 1) ∣ 2 * P.p * P.m ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have h2n : 2 * n = 2 * P.p * P.m ^ 2 := by
      conv_lhs => rw [n_eq_alpha_one_td P hα1]
      ring
    rw [← h2n, ← hσn]; conv_rhs => rw [n_eq_alpha_one_td P hα1]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
    refine dvd_mul_of_dvd_right ?_ _
    rw [← Nat.mul_div_cancel' h12_dvd, isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      isMultiplicative_sigma.map_mul_of_coprime hcop12, sigma_one_prime_sq_td hq₁, sigma_one_prime_sq_td hq₂]
    exact dvd_mul_right _ _
  have h7_ne_p : 7 ≠ P.p := by have := P.hp4; omega
  have hcop7 : Nat.Coprime (7 ^ 3) (2 * P.p) :=
    ((by decide : Nat.Coprime 7 2).mul_right ((Nat.coprime_primes (by norm_num) P.hp_prime).mpr h7_ne_p)).pow_left 3
  have h73_m2 : 7 ^ 3 ∣ P.m ^ 2 := hcop7.dvd_of_dvd_mul_left (dvd_trans h73 hσ_dvd_2n)
  have hv7 := ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp h73_m2
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv7
  have h7m : 7 ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
    ⟨by norm_num, ((by norm_num : Nat.Prime 7).dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
  have h71 := hall 7 h7m (by decide)
  omega

/-- **[Block 3 — Theorem 9 (100% Unconditional Slice (i) `r₀ ≠ 71 ∧ r₀ ≠ 103` Elimination)]**:
On Exact Tier C Slice (i) (`P.α = 1`, `q₀ = 3`, `P.p ∣ σ 1 (3 ^ (2 * e₃))`), letting
`r₀ := 2 * P.m.factorization 3 + 1`, BOTH `r₀ = 71` and `r₀ = 103` are 100% unconditionally
impossible via Pratt-certified prime factors of `(3 ^ r₀ + 1) / 4` forcing `7 ^ 3 ∣ P.m ^ 2`
against `K' = 1` (`e₇ ≤ 1`). -/
theorem slice_i_r0_ne_71_and_103_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (htierC : n ≤ (radical n) ^ 2)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h3m : 3 ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    2 * P.m.factorization 3 + 1 ≠ 71 ∧ 2 * P.m.factorization 3 + 1 ≠ 103 := by
  have hm_pos := m_pos_td P
  obtain ⟨_, _, _, _, _, _, h2p, h4h, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  have hprime_dvd_m : ∀ q : ℕ, q.Prime → Odd q → q ∣ 3 ^ (2 * P.m.factorization 3 + 1) + 1 → q ∣ P.m := by
    intro q hq hq_odd hqd
    rw [← h4h] at hqd
    have hcop4 : Nat.Coprime q 4 := (hq.coprime_iff_not_dvd.mpr fun h2 ↦ by
      have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2; rcases hq_odd with ⟨t, ht⟩; omega).pow_right 2
    have hq_sv2 : q ∣ P.s * P.v ^ 2 := hcop4.dvd_of_dvd_mul_left hqd
    rcases hq.dvd_mul.mp hq_sv2 with hs | hv2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs P.u) P.v
    · exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hv2) (P.s * P.u)
  constructor
  · intro hr71
    have h1_dvd : 82219 ∣ 3 ^ 71 + 1 :=
      dvd_three_pow_add_one_of_powMod_td (by decide) (by decide : 71 < 2 ^ 8) (by decide)
    have h2_dvd : 3099719989 ∣ 3 ^ 71 + 1 :=
      dvd_three_pow_add_one_of_powMod_td (by decide) (by decide : 71 < 2 ^ 8) (by decide)
    have h1_m : 82219 ∣ P.m := hprime_dvd_m 82219 prime_82219_td ⟨41109, by decide⟩ (hr71 ▸ h1_dvd)
    have h2_m : 3099719989 ∣ P.m := hprime_dvd_m 3099719989 prime_3099719989_td ⟨1549859994, by decide⟩ (hr71 ▸ h2_dvd)
    have h73 : 7 ^ 3 ∣ (82219 ^ 2 + 82219 + 1) * (3099719989 ^ 2 + 3099719989 + 1) := by
      rw [show (7 : ℕ) ^ 3 = 7 * 7 ^ 2 by decide]
      exact mul_dvd_mul (by decide : 7 ∣ 82219 ^ 2 + 82219 + 1) (by decide : 7 ^ 2 ∣ 3099719989 ^ 2 + 3099719989 + 1)
    exact slice_i_two_prime_seven_cube_contra_td hodd hperf htierC P hα1 h3m hp_dvd
      prime_82219_td prime_3099719989_td (by decide) (by decide) (by decide) h1_m h2_m h73
  · intro hr103
    have h1_dvd : 3661040653 ∣ 3 ^ 103 + 1 :=
      dvd_three_pow_add_one_of_powMod_td (by decide) (by decide : 103 < 2 ^ 8) (by decide)
    have h1_m : 3661040653 ∣ P.m :=
      hprime_dvd_m 3661040653 prime_3661040653_td ⟨1830520326, by decide⟩ (hr103 ▸ h1_dvd)
    have hall := slice_i_all_other_exp_one_td hodd hperf htierC P hα1 h3m hp_dvd
    have he1 : P.m.factorization 3661040653 = 1 :=
      hall 3661040653 ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨prime_3661040653_td, h1_m⟩) (by decide)
    have hσ1_dvd : 3661040653 ^ 2 + 3661040653 + 1 ∣ 2 * P.p * P.m ^ 2 := by
      have hq2_dvd : 3661040653 ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1_m 2
      have hcop : Nat.Coprime (3661040653 ^ 2) (P.m ^ 2 / 3661040653 ^ 2) :=
        (prime_3661040653_td.coprime_iff_not_dvd.mpr fun hd ↦ by
          have hq3 : 3661040653 ^ 3 ∣ P.m ^ 2 := by
            rw [← Nat.mul_div_cancel' hq2_dvd, show 3661040653 ^ 3 = 3661040653 ^ 2 * 3661040653 by ring]
            exact mul_dvd_mul_left _ hd
          have hv := (prime_3661040653_td.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hq3
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv; omega).pow_left 2
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      have h2n : 2 * n = 2 * P.p * P.m ^ 2 := by
        conv_lhs => rw [n_eq_alpha_one_td P hα1]
        ring
      rw [← h2n, ← hσn]; conv_rhs => rw [n_eq_alpha_one_td P hα1]
      rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← Nat.mul_div_cancel' hq2_dvd, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime_sq_td prime_3661040653_td]
      exact dvd_mul_right _ _
    have h1129_dvd_σ : 1129 ∣ 3661040653 ^ 2 + 3661040653 + 1 := by decide
    have h1129_pr : Nat.Prime 1129 := by norm_num
    have h1129_ne_p : 1129 ≠ P.p := by
      have h310 : 3 ^ 10 ≤ 3 ^ (2 * P.m.factorization 3 + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have : 59049 ≤ 3 ^ 10 := by decide
      omega
    have h1129_m : 1129 ∣ P.m := by
      have hcop : Nat.Coprime 1129 (2 * P.p) :=
        (by decide : Nat.Coprime 1129 2).mul_right ((Nat.coprime_primes h1129_pr P.hp_prime).mpr h1129_ne_p)
      exact h1129_pr.dvd_of_dvd_pow (hcop.dvd_of_dvd_mul_left (dvd_trans h1129_dvd_σ hσ1_dvd))
    have h73 : 7 ^ 3 ∣ (3661040653 ^ 2 + 3661040653 + 1) * (1129 ^ 2 + 1129 + 1) :=
      mul_dvd_mul (by decide : 7 ^ 2 ∣ 3661040653 ^ 2 + 3661040653 + 1) (by decide : 7 ∣ 1129 ^ 2 + 1129 + 1)
    exact slice_i_two_prime_seven_cube_contra_td hodd hperf htierC P hα1 h3m hp_dvd
      prime_3661040653_td h1129_pr (by decide) (by decide) (by decide) h1_m h1129_m h73

private theorem slice_i_balance_td {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (htierC : n ≤ (radical n) ^ 2) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (h3m : 3 ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    let e₃ := P.m.factorization 3
    let S₁₁ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
    let S₁₂ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
    let M₁₁ := ∏ r ∈ S₁₁, r
    let M₁₂ := ∏ s ∈ S₁₂, s
    (P.s * P.v ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) = 3 ^ (2 * e₃) * M₁₁ ^ 2 * M₁₂ ^ 2 ∧
    σ 1 (M₁₁ ^ 2) = ∏ r ∈ S₁₁, (r ^ 2 + r + 1) ∧
    σ 1 (M₁₂ ^ 2) = ∏ s ∈ S₁₂, (s ^ 2 + s + 1) := by
  intro e₃ S₁₁ S₁₂ M₁₁ M₁₂
  have hm_pos := m_pos_td P
  have hall := slice_i_all_other_exp_one_td hodd hperf htierC P hα1 h3m hp_dvd
  have hg1 : eulerGeneratorCofactor P 3 = 1 :=
    (tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd).2.2.2.2.2.1
  have hp_eq : P.p = σ 1 (3 ^ (2 * e₃)) := by
    have h := (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 3 h3m hp_dvd).2.1
    rw [hg1, mul_one] at h; exact h
  have hdisj : Disjoint S₁₁ S₁₂ := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have herase : P.m.primeFactors.erase 3 = S₁₁ ∪ S₁₂ := by
    ext r; simp only [Finset.mem_union, S₁₁, S₁₂, Finset.mem_filter]
    refine ⟨fun hr ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hr_m := Finset.mem_of_mem_erase hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have he1 := hall r hr_m (Finset.ne_of_mem_erase hr)
    have hne0 : r % 3 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hr)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases h1 : r % 3 = 1
    · exact Or.inl ⟨hr, he1, h1⟩
    · exact Or.inr ⟨hr, he1, by omega⟩
  have hm_eq : P.m = 3 ^ e₃ * M₁₁ * M₁₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase P.m.primeFactors _ h3m,
      herase, Finset.prod_union hdisj] at hfac
    have h1 : ∏ r ∈ S₁₁, r ^ P.m.factorization r = M₁₁ :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
    have h2 : ∏ s ∈ S₁₂, s ^ P.m.factorization s = M₁₂ :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
    rw [h1, h2, ← mul_assoc] at hfac; exact hfac
  have hσM₁₁ : σ 1 (M₁₁ ^ 2) = ∏ r ∈ S₁₁, (r ^ 2 + r + 1) := by
    rw [show M₁₁ ^ 2 = ∏ r ∈ S₁₁, r ^ 2 from (Finset.prod_pow S₁₁ 2 id).symm,
      sigma_one_prod_prime_pow_td S₁₁ (fun _ ↦ 2)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
    exact Finset.prod_congr rfl fun r hr ↦
      sigma_one_prime_sq_td (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
  have hσM₁₂ : σ 1 (M₁₂ ^ 2) = ∏ s ∈ S₁₂, (s ^ 2 + s + 1) := by
    rw [show M₁₂ ^ 2 = ∏ s ∈ S₁₂, s ^ 2 from (Finset.prod_pow S₁₂ 2 id).symm,
      sigma_one_prod_prime_pow_td S₁₂ (fun _ ↦ 2)
        (fun s hs ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))]
    exact Finset.prod_congr rfl fun s hs ↦
      sigma_one_prime_sq_td (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))
  have hcop_3_11 : Nat.Coprime (3 ^ e₃) M₁₁ :=
    (Nat.Coprime.prod_right fun r hr ↦ (Nat.coprime_primes Nat.prime_three
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hr).1).symm).pow_left e₃
  have hcop_3_12 : Nat.Coprime (3 ^ e₃) M₁₂ :=
    (Nat.Coprime.prod_right fun s hs ↦ (Nat.coprime_primes Nat.prime_three
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))).mpr
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hs).1).symm).pow_left e₃
  have hcop_11_12 : Nat.Coprime M₁₁ M₁₂ :=
    Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun s hs ↦
      (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))).mpr
        (fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ hs))
  have hσm2 : σ 1 (P.m ^ 2) = σ 1 (3 ^ (2 * e₃)) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by
    rw [hm_eq, mul_pow,
      isMultiplicative_sigma.map_mul_of_coprime ((hcop_3_12.mul_left hcop_11_12).pow 2 2),
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_3_11.pow 2 2), ← pow_mul, mul_comm e₃ 2]
  have hbal : (P.s * P.v ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) = 3 ^ (2 * e₃) * M₁₁ ^ 2 * M₁₂ ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    refine Nat.eq_of_mul_eq_mul_left (mul_pos (by decide : 0 < 2) P.hp_prime.pos) ?_
    have hL : 2 * P.p * ((P.s * P.v ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) = σ 1 n := by
      conv_rhs =>
        rw [n_eq_alpha_one_td P hα1, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm,
          p_add_one_eq_td P hα1, hσm2, ← hp_eq]
      ring
    have hR : 2 * P.p * (3 ^ (2 * e₃) * M₁₁ ^ 2 * M₁₂ ^ 2) = 2 * n := by
      conv_rhs => rw [n_eq_alpha_one_td P hα1]
      rw [hm_eq]; ring
    rw [hL, hR, hσn]
  exact ⟨hbal, hσM₁₁, hσM₁₂⟩

private theorem two_roots_sum_eq_prime_td {R x y : ℕ} (hR : R.Prime)
    (hx : x < R) (hy : y < R) (hxy : x ≠ y)
    (hdx : R ∣ x ^ 2 + x + 1) (hdy : R ∣ y ^ 2 + y + 1) : x + y + 1 = R := by
  have hdiff_z : (R : ℤ) ∣ ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by
    have h1 : (R : ℤ) ∣ (x : ℤ) ^ 2 + (x : ℤ) + 1 := by exact_mod_cast hdx
    have h2 : (R : ℤ) ∣ (y : ℤ) ^ 2 + (y : ℤ) + 1 := by exact_mod_cast hdy
    have hsub := dvd_sub h1 h2
    have hfac : ((x : ℤ) ^ 2 + (x : ℤ) + 1) - ((y : ℤ) ^ 2 + (y : ℤ) + 1) =
        ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by ring
    rwa [hfac] at hsub
  rcases (Nat.prime_iff_prime_int.mp hR).dvd_or_dvd hdiff_z with hsub_dvd | hsum_dvd
  · exfalso
    have habs : R ∣ ((x : ℤ) - (y : ℤ)).natAbs := Int.natCast_dvd.mp hsub_dvd
    have hpos : 0 < ((x : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by omega))
    have hle := Nat.le_of_dvd hpos habs; omega
  · have hsum_nat : R ∣ x + y + 1 := by exact_mod_cast hsum_dvd
    rcases hsum_nat with ⟨k, hk⟩
    have hk_pos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hp; omega; exact hp
    have hk_le1 : k ≤ 1 := by
      by_contra h2
      have hk2 : 2 ≤ k := by omega
      have h2R : 2 * R ≤ R * k := by nlinarith
      omega
    have hk1 : k = 1 := by omega
    rwa [hk1, mul_one] at hk

private theorem no_other_prime_root_of_geom_eq_td {R s t : ℕ}
    (hR : R.Prime) (hs : s.Prime) (ht : t.Prime)
    (hR_eq : R = s ^ 2 + s + 1) (ht_lt : t < R) (ht_ne : t ≠ s) :
    ¬ (R ∣ t ^ 2 + t + 1) := fun hd_t ↦ by
  have hs_lt : s < R := by rw [hR_eq]; nlinarith [hs.two_le]
  have hsum := two_roots_sum_eq_prime_td hR ht_lt hs_lt ht_ne hd_t (hR_eq ▸ dvd_rfl)
  have ht_eq : t = s ^ 2 := by omega
  have heq := (Nat.prime_dvd_prime_iff_eq hs (ht_eq ▸ ht)).mp (dvd_pow_self s (by decide))
  have hs2 := hs.two_le; nlinarith

/-- **[Block 3 — Theorem 10 (Slice (i) `max(S₁₁)` Dichotomy & `P.v = 1, P.s.Prime` Anatomy)]**:
On Exact Tier C Slice (i) (`P.α = 1`, `q₀ = 3`, `P.p ∣ σ 1 (3 ^ (2 * e₃))`):
1. **(100% Unconditional)**: for `R := S₁₁.max' hne`,
   `R ∣ P.s * P.v ^ 2 ∨ 7 * R < 3 ^ (2 * e₃) + 3 ^ e₃ + 1`;
2. **(`P.v = 1 ∧ P.s.Prime`)**: unconditionally `P.s = S₁₁.max' hne`, and under
   `EffectiveABCConjectureStmt K` whenever `46656 * K (1 / 2) ^ 4 ≤ (3 : ℝ) ^ (2 * e₃ + 1)`:
   `¬ (P.s ∣ σ 1 (M₁₂ ^ 2))` AND `∃! r, r ∈ S₁₁.erase P.s ∧ P.s ∣ r ^ 2 + r + 1`! -/
theorem slice_i_max_S11_dichotomy_and_prime_s_anatomy :
    (∀ {n : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → 3 ∈ P.m.primeFactors →
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        let e₃ := P.m.factorization 3
        let S₁₁ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
        ∀ hne : S₁₁.Nonempty,
          let R := S₁₁.max' hne
          R ∣ P.s * P.v ^ 2 ∨ 7 * R < 3 ^ (2 * e₃) + 3 ^ e₃ + 1) ∧
    (∀ {n : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → 3 ∈ P.m.primeFactors →
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        P.v = 1 → P.s.Prime →
        let e₃ := P.m.factorization 3
        let S₁₁ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
        let S₁₂ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
        let M₁₂ := ∏ s ∈ S₁₂, s
        (∃ hne : S₁₁.Nonempty, P.s = S₁₁.max' hne) ∧
        (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
          46656 * K (1 / 2) ^ 4 ≤ (3 : ℝ) ^ (2 * e₃ + 1) →
          ¬ (P.s ∣ σ 1 (M₁₂ ^ 2)) ∧
          ∃! r, r ∈ S₁₁.erase P.s ∧ P.s ∣ r ^ 2 + r + 1)) := by
  have hpart1 : ∀ {n : ℕ}, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → 3 ∈ P.m.primeFactors →
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        let e₃ := P.m.factorization 3
        let S₁₁ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
        ∀ hne : S₁₁.Nonempty,
          let R := S₁₁.max' hne
          R ∣ P.s * P.v ^ 2 ∨ 7 * R < 3 ^ (2 * e₃) + 3 ^ e₃ + 1 := by
    intro n hodd hperf htierC P hα1 h3m hp_dvd e₃ S₁₁ hne R
    by_cases hRh : R ∣ P.s * P.v ^ 2
    · exact Or.inl hRh
    · right
      have hm_odd := m_odd_td hodd P
      have hR_mem : R ∈ S₁₁ := Finset.max'_mem S₁₁ hne
      have hR_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hR_mem).1)
      have hR_mod3 : R % 3 = 1 := (Finset.mem_filter.mp hR_mem).2.2
      obtain ⟨_, _, _, he₃_ge6, _, _, _, _, _, _, _⟩ :=
        tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
      obtain ⟨_, hM₁₂_le, _, _, _⟩ :=
        slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional hodd hperf P hα1 htierC h3m hp_dvd
      obtain ⟨hbal, hσM₁₁, hσM₁₂⟩ := slice_i_balance_td hodd hperf htierC P hα1 h3m hp_dvd
      set S₁₂ := (P.m.primeFactors.erase 3).filter (fun s ↦ P.m.factorization s = 1 ∧ s % 3 = 2)
      set M₁₁ := ∏ r ∈ S₁₁, r
      set M₁₂ := ∏ s ∈ S₁₂, s
      have hM₁₂_pos : 0 < M₁₂ := Finset.prod_pos fun s hs ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
      have hσ11_pos : 0 < σ 1 (M₁₁ ^ 2) := by rw [hσM₁₁]; exact Finset.prod_pos fun _ _ ↦ by positivity
      have hσ12_pos : 0 < σ 1 (M₁₂ ^ 2) := by rw [hσM₁₂]; exact Finset.prod_pos fun _ _ ↦ by positivity
      have hsv2_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
      -- `v_R(σ(M₁₁^2)) ≤ 1`.
      have hv11_le1 : (σ 1 (M₁₁ ^ 2)).factorization R ≤ 1 := by
        rw [hσM₁₁, Nat.factorization_prod_apply fun _ _ ↦ by positivity]
        have hterm : ∀ r ∈ S₁₁, (r ^ 2 + r + 1).factorization R ≤ 1 := fun r hr ↦ by
          by_contra hgt
          have hR2 : R ^ 2 ∣ r ^ 2 + r + 1 := (hR_pr.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
          have hr_le : r ≤ R := Finset.le_max' S₁₁ r hr
          by_cases heq : r = R
          · subst heq
            exact hR_pr.not_dvd_one ((Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp
              (dvd_trans (dvd_pow_self R (by decide)) hR2))
          · have hr_lt : r + 1 ≤ R := lt_of_le_of_ne hr_le heq
            have hle := Nat.le_of_dvd (by positivity) hR2
            have hr_sq : r ^ 2 + r + 1 < (r + 1) ^ 2 := by
              have : 1 ≤ r := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).one_le
              nlinarith
            have hR_ge : (r + 1) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hr_lt 2
            omega
        have huniq : ∀ r₁ ∈ S₁₁, ∀ r₂ ∈ S₁₁, R ∣ r₁ ^ 2 + r₁ + 1 → R ∣ r₂ ^ 2 + r₂ + 1 → r₁ = r₂ := by
          intro r₁ hr₁ r₂ hr₂ hd1 hd2; by_contra hne12
          have hlt : ∀ r ∈ S₁₁, R ∣ r ^ 2 + r + 1 → r < R := fun r hr hd ↦ lt_of_le_of_ne (Finset.le_max' S₁₁ r hr)
            fun heq ↦ hR_pr.not_dvd_one ((Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp (heq ▸ hd))
          have hsum := two_roots_sum_eq_prime_td hR_pr (hlt r₁ hr₁ hd1) (hlt r₂ hr₂ hd2) hne12 hd1 hd2
          have := (Finset.mem_filter.mp hr₁).2.2; have := (Finset.mem_filter.mp hr₂).2.2; omega
        by_cases hex : ∃ r₁ ∈ S₁₁, R ∣ r₁ ^ 2 + r₁ + 1
        · rcases hex with ⟨r₁, hr₁, hd1⟩
          rw [Finset.sum_eq_single r₁ (fun r hr hne_r ↦ Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hne_r (huniq r hr r₁ hr₁ hd hd1))
            (fun h ↦ absurd hr₁ h)]
          exact hterm r₁ hr₁
        · push Not at hex
          rw [Finset.sum_eq_zero fun r hr ↦ Nat.factorization_eq_zero_of_not_dvd (hex r hr)]; omega
      -- Total valuation `v_R((P.s*P.v^2) * σ(M₁₁^2) * σ(M₁₂^2)) ≥ 2`, so `∃ s ∈ S₁₂, R ∣ s^2 + s + 1`.
      have hv_tot : 2 ≤ (P.s * P.v ^ 2).factorization R + (σ 1 (M₁₁ ^ 2)).factorization R +
          (σ 1 (M₁₂ ^ 2)).factorization R := by
        have hR2_dvd : R ^ 2 ∣ (P.s * P.v ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by
          rw [hbal]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id hR_mem) 2) _) _
        have hv := (hR_pr.pow_dvd_iff_le_factorization
          (mul_ne_zero (mul_ne_zero hsv2_pos.ne' hσ11_pos.ne') hσ12_pos.ne')).mp hR2_dvd
        rw [Nat.factorization_mul (mul_ne_zero hsv2_pos.ne' hσ11_pos.ne') hσ12_pos.ne', add_apply,
          Nat.factorization_mul hsv2_pos.ne' hσ11_pos.ne', add_apply] at hv
        exact hv
      have hv_h0 : (P.s * P.v ^ 2).factorization R = 0 := Nat.factorization_eq_zero_of_not_dvd hRh
      have hR_dvd_σ12 : R ∣ σ 1 (M₁₂ ^ 2) := (hR_pr.dvd_iff_one_le_factorization hσ12_pos.ne').mpr (by omega)
      rw [hσM₁₂] at hR_dvd_σ12
      obtain ⟨s, hs, hR_dvd_s⟩ := hR_pr.prime.exists_mem_finset_dvd hR_dvd_σ12
      have hs_m := Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1
      have hs_pr := Nat.prime_of_mem_primeFactors hs_m
      have hs_mod3 : s % 3 = 2 := (Finset.mem_filter.mp hs).2.2
      have hs_odd := odd_of_dvd_odd_td hm_odd (Nat.dvd_of_mem_primeFactors hs_m)
      rcases hR_dvd_s with ⟨k, hk⟩
      have hk_odd : Odd k := by
        have hgeom_odd : Odd (s ^ 2 + s + 1) := by rcases hs_odd with ⟨t, ht⟩; exact ⟨2 * t ^ 2 + 3 * t + 1, by rw [ht]; ring⟩
        exact odd_of_dvd_odd_td hgeom_odd ⟨R, by rw [hk, mul_comm]⟩
      have hk_mod3 : k % 3 = 1 := by
        have h1 : (s ^ 2 + s + 1) % 3 = 1 := by
          have : s = 3 * (s / 3) + 2 := by omega
          rw [this]; have : (3 * (s / 3) + 2) ^ 2 + (3 * (s / 3) + 2) + 1 =
            3 * (3 * (s / 3) ^ 2 + 5 * (s / 3) + 2) + 1 := by ring
          rw [this, Nat.mul_add_mod]
        have h2 : (R * k) % 3 = k % 3 := by rw [Nat.mul_mod, hR_mod3, one_mul, Nat.mod_mod]
        omega
      by_cases hk1 : k = 1
      · -- `R = s ^ 2 + s + 1`: forces a second `s₂ ∈ S₁₂.erase s` with `R < s₂`, so `5 * R < s * s₂ ≤ M₁₂ ≤ 3^e₃`!
        have hR_eq : R = s ^ 2 + s + 1 := by rw [hk1, mul_one] at hk; exact hk.symm
        have hno_lt : ∀ t : ℕ, t.Prime → t < R → t ≠ s → ¬ (R ∣ t ^ 2 + t + 1) :=
          fun t ht_pr ht_lt ht_ne ↦ no_other_prime_root_of_geom_eq_td hR_pr hs_pr ht_pr hR_eq ht_lt ht_ne
        have hv11_zero : (σ 1 (M₁₁ ^ 2)).factorization R = 0 := by
          rw [hσM₁₁, Nat.factorization_prod_apply fun _ _ ↦ by positivity]
          refine Finset.sum_eq_zero fun r hr ↦ Nat.factorization_eq_zero_of_not_dvd fun hd ↦ ?_
          have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
          have hr_mod3 := (Finset.mem_filter.mp hr).2.2
          have hr_lt : r < R := lt_of_le_of_ne (Finset.le_max' S₁₁ r hr) fun heq ↦
            hR_pr.not_dvd_one ((Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp (heq ▸ hd))
          exact hno_lt r hr_pr hr_lt (by omega) hd
        have hv12_ge2 : 2 ≤ (σ 1 (M₁₂ ^ 2)).factorization R := by omega
        rw [hσM₁₂, Nat.factorization_prod_apply fun _ _ ↦ by positivity,
          ← Finset.add_sum_erase S₁₂ _ hs, ← hR_eq, hR_pr.factorization_self] at hv12_ge2
        have hex2 : ∃ s₂ ∈ S₁₂.erase s, 0 < (s₂ ^ 2 + s₂ + 1).factorization R := by
          by_contra hnone; push Not at hnone
          have : ∑ x ∈ S₁₂.erase s, (x ^ 2 + x + 1).factorization R = 0 :=
            Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx)
          omega
        rcases hex2 with ⟨s₂, hs₂_er, hv2_pos⟩
        have hs₂ := Finset.mem_of_mem_erase hs₂_er
        have hs₂_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs₂).1)
        have hs₂_mod3 := (Finset.mem_filter.mp hs₂).2.2
        have hR_dvd_s₂ : R ∣ s₂ ^ 2 + s₂ + 1 := (hR_pr.dvd_iff_one_le_factorization (by positivity)).mpr hv2_pos
        have hs₂_gt_R : R < s₂ := by
          by_contra hle
          exact hno_lt s₂ hs₂_pr (lt_of_le_of_ne (by omega) (by omega)) (Finset.ne_of_mem_erase hs₂_er) hR_dvd_s₂
        have hs_s₂_dvd : s * s₂ ∣ M₁₂ := by
          dsimp only [M₁₂]; rw [← Finset.mul_prod_erase S₁₂ (fun x ↦ x) hs]
          exact mul_dvd_mul_left s (Finset.dvd_prod_of_mem (fun x ↦ x) hs₂_er)
        have hs_ge5 : 5 ≤ s := by rcases hs_odd with ⟨t, ht⟩; have := hs_pr.two_le; omega
        have h5R_lt : 5 * R < 3 ^ e₃ :=
          calc 5 * R < s * s₂ := Nat.mul_lt_mul_of_le_of_lt hs_ge5 hs₂_gt_R (by omega)
            _ ≤ M₁₂ := Nat.le_of_dvd hM₁₂_pos hs_s₂_dvd
            _ ≤ 3 ^ e₃ := hM₁₂_le
        have h3e_le : 3 ^ e₃ ≤ 3 ^ (2 * e₃) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hk_ge7 : 7 ≤ k := by rcases hk_odd with ⟨t, ht⟩; omega
        have hs_lt : s < 3 ^ e₃ := lt_of_le_of_ne (le_trans (Nat.le_of_dvd hM₁₂_pos (Finset.dvd_prod_of_mem id hs)) hM₁₂_le)
          fun heq ↦ by
            have h3_dvd_s : 3 ∣ s := heq ▸ dvd_pow_self 3 (by omega)
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs_pr).mp h3_dvd_s; omega
        calc 7 * R ≤ k * R := Nat.mul_le_mul_right R hk_ge7
          _ = s ^ 2 + s + 1 := by rw [mul_comm, ← hk]
          _ < (3 ^ e₃) ^ 2 + 3 ^ e₃ + 1 := by
              have hsq : s ^ 2 < (3 ^ e₃) ^ 2 := Nat.pow_lt_pow_left hs_lt (by decide)
              omega
          _ = 3 ^ (2 * e₃) + 3 ^ e₃ + 1 := by rw [← pow_mul, mul_comm e₃ 2]
  refine ⟨hpart1, fun {n} hodd hperf htierC P hα1 h3m hp_dvd hv1 hs_pr ↦ ?_⟩
  intro e₃ S₁₁ S₁₂ M₁₂
  have hm_pos := m_pos_td P
  obtain ⟨_, _, h3nh, he₃_ge6, _, _, _, h4h, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  obtain ⟨_, hM₁₂_le, _, _, _⟩ :=
    slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  have hall := slice_i_all_other_exp_one_td hodd hperf htierC P hα1 h3m hp_dvd
  rw [hv1, one_pow, mul_one] at h4h h3nh
  have h4s_eq : 4 * P.s = 3 ^ (2 * e₃ + 1) + 1 := h4h
  have hs_ne3 : P.s ≠ 3 := fun h ↦ h3nh (h ▸ dvd_rfl)
  have hs_dvd_m : P.s ∣ P.m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl P.u) P.v
  have hs_m : P.s ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hs_pr, hs_dvd_m⟩
  have hs_mod3 : P.s % 3 = 1 := by
    have hpow : 3 ^ (2 * e₃ + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have h4s : (4 * P.s) % 3 = 1 := by rw [h4s_eq, Nat.add_mod, hpow]
    omega
  have hs_in_S11 : P.s ∈ S₁₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs_ne3, hs_m⟩, hall P.s hs_m hs_ne3, hs_mod3⟩
  have hne : S₁₁.Nonempty := ⟨P.s, hs_in_S11⟩
  have hs_eq_max : P.s = S₁₁.max' hne := by
    set R := S₁₁.max' hne
    have hs_le_R : P.s ≤ R := Finset.le_max' S₁₁ P.s hs_in_S11
    have hR_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.max'_mem S₁₁ hne)).1)
    rcases hpart1 hodd hperf htierC P hα1 h3m hp_dvd hne with hRd | hlt
    · rw [hv1, one_pow, mul_one] at hRd
      exact ((Nat.prime_dvd_prime_iff_eq hR_pr hs_pr).mp hRd).symm
    · exfalso
      have hlt' : 7 * R < 3 ^ (2 * e₃) + 3 ^ e₃ + 1 := hlt
      have hpow : 3 ^ (2 * e₃ + 1) = 3 * 3 ^ (2 * e₃) := by rw [pow_succ, mul_comm]
      have h4s_le : 4 * P.s ≤ 4 * R := Nat.mul_le_mul_left 4 hs_le_R
      have h3e_lt : 3 ^ e₃ < 3 ^ (2 * e₃) := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
      omega
  refine ⟨⟨hne, hs_eq_max⟩, fun K hABC hthresh ↦ ?_⟩
  obtain ⟨hbal, hσM₁₁, hσM₁₂⟩ := slice_i_balance_td hodd hperf htierC P hα1 h3m hp_dvd
  have hM₁₂_pos : 0 < M₁₂ := Finset.prod_pos fun s hs ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
  have hnot_dvd_12 : ¬ (P.s ∣ σ 1 (M₁₂ ^ 2)) := by
    intro hd
    rw [hσM₁₂] at hd
    obtain ⟨s, hs, hPs_dvd⟩ := hs_pr.prime.exists_mem_finset_dvd hd
    have hs_pr' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
    have hs_lt : s < 3 ^ e₃ := lt_of_le_of_ne (le_trans (Nat.le_of_dvd hM₁₂_pos (Finset.dvd_prod_of_mem id hs)) hM₁₂_le)
      fun heq ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs_pr').mp (heq ▸ dvd_pow_self 3 (by omega))
        have := (Finset.mem_filter.mp hs).2.2; omega
    have hPs_eq : P.s = s ^ 2 + s + 1 := by
      rcases hPs_dvd with ⟨k, hk⟩
      have hk_pos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hp; omega; exact hp
      have hk_le1 : k ≤ 1 := by
        by_contra h2
        have h2s : 2 * P.s ≤ s ^ 2 + s + 1 := by
          have hk2 : 2 ≤ k := by omega
          calc 2 * P.s = P.s * 2 := by ring
            _ ≤ P.s * k := Nat.mul_le_mul_left P.s hk2
            _ = s ^ 2 + s + 1 := hk.symm
        have hpow : 3 ^ (2 * e₃ + 1) = 3 * 3 ^ (2 * e₃) := by rw [pow_succ, mul_comm]
        have hsq : s ^ 2 < 3 ^ (2 * e₃) := by
          rw [show 3 ^ (2 * e₃) = (3 ^ e₃) ^ 2 by rw [← pow_mul, mul_comm]]
          exact Nat.pow_lt_pow_left hs_lt (by decide)
        have h3e6 : 4 * (3 ^ e₃ + 1) < 3 ^ (2 * e₃) := by
          have h5 : 5 ≤ 3 ^ e₃ := le_trans (by decide : 5 ≤ 3 ^ 6) (Nat.pow_le_pow_right (by decide) he₃_ge6)
          have hsq3 : 3 ^ (2 * e₃) = 3 ^ e₃ * 3 ^ e₃ := by rw [← pow_add, two_mul]
          calc 4 * (3 ^ e₃ + 1) < 5 * 3 ^ e₃ := by omega
            _ ≤ 3 ^ e₃ * 3 ^ e₃ := Nat.mul_le_mul_right _ h5
            _ = 3 ^ (2 * e₃) := hsq3.symm
        have h8s : 8 * P.s ≤ 4 * (s ^ 2 + s + 1) := by omega
        have h8s_eq : 8 * P.s = 6 * 3 ^ (2 * e₃) + 2 := by
          calc 8 * P.s = 2 * (4 * P.s) := by ring
            _ = 2 * (3 * 3 ^ (2 * e₃) + 1) := by rw [h4s_eq, hpow]
            _ = 6 * 3 ^ (2 * e₃) + 2 := by ring
        omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk; exact hk.symm
    -- `2 + (2 * s + 1) ^ 2 = 3 ^ (2 * e₃ + 1)`: apply `EffectiveABC` at `ε = 1 / 2`!
    have habc_eq : 2 + (2 * s + 1) ^ 2 = 3 ^ (2 * e₃ + 1) := by
      have h4eq : 4 * (s ^ 2 + s + 1) = 3 ^ (2 * e₃ + 1) + 1 := hPs_eq ▸ h4s_eq
      have halg : 2 + (2 * s + 1) ^ 2 + 1 = 4 * (s ^ 2 + s + 1) := by ring
      omega
    have hcop_2 : Nat.Coprime 2 ((2 * s + 1) ^ 2) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ by omega).pow_right 2
    have hrad_le : radical (2 * (2 * s + 1) ^ 2 * 3 ^ (2 * e₃ + 1)) ≤ 6 * (2 * s + 1) := by
      refine radical_le_of_prime_dvd_td (by positivity) fun r hr hd ↦ ?_
      rcases hr.dvd_mul.mp hd with h1 | h3p
      · rcases hr.dvd_mul.mp h1 with h2 | hs2
        · exact dvd_mul_of_dvd_left (dvd_trans h2 (by decide : 2 ∣ 6)) _
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hs2) 6
      · exact dvd_mul_of_dvd_left (dvd_trans (hr.dvd_of_dvd_pow h3p) (by decide : 3 ∣ 6)) _
    obtain ⟨hK_pos, hK⟩ := hABC (1 / 2 : ℝ) (by norm_num)
    have hstep := hK 2 ((2 * s + 1) ^ 2) (3 ^ (2 * e₃ + 1)) (by decide) (by positivity) habc_eq hcop_2
    have hstep2 : (3 : ℝ) ^ (2 * e₃ + 1) < K (1 / 2) * (6 * ((2 * s + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hcast : ((3 ^ (2 * e₃ + 1) : ℕ) : ℝ) = (3 : ℝ) ^ (2 * e₃ + 1) := by push_cast; rfl
      rw [hcast, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hstep
      have hr : (radical (2 * (2 * s + 1) ^ 2 * 3 ^ (2 * e₃ + 1)) : ℝ) ≤ 6 * ((2 * s + 1 : ℕ) : ℝ) := by
        exact_mod_cast hrad_le
      exact lt_of_lt_of_le hstep (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by norm_num)) hK_pos.le)
    have h4 := pow_lt_pow_left₀ hstep2 (by positivity) (by decide : 4 ≠ 0)
    have h3r_lt : (3 : ℝ) ^ (2 * e₃ + 1) < 46656 * K (1 / 2) ^ 4 := by
      refine lt_of_mul_lt_mul_right (a := (3 : ℝ) ^ (3 * (2 * e₃ + 1))) ?_ (by positivity)
      have hR1 : ((6 * ((2 * s + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) =
          46656 * (((2 * s + 1 : ℕ) : ℝ) ^ 2) ^ 3 := by
        rw [← Real.rpow_natCast (_ ^ _) 4, ← Real.rpow_mul (by positivity),
          show ((3 : ℝ) / 2) * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
        norm_num; ring
      have hsq_lt : ((2 * s + 1 : ℕ) : ℝ) ^ 2 < (3 : ℝ) ^ (2 * e₃ + 1) := by
        have : (2 * s + 1) ^ 2 < 3 ^ (2 * e₃ + 1) := by omega
        exact_mod_cast this
      calc (3 : ℝ) ^ (2 * e₃ + 1) * (3 : ℝ) ^ (3 * (2 * e₃ + 1))
            = ((3 : ℝ) ^ (2 * e₃ + 1)) ^ 4 := by rw [← pow_add, ← pow_mul]; congr 1; ring
        _ < (K (1 / 2) * (6 * ((2 * s + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2)) ^ 4 := h4
        _ = 46656 * K (1 / 2) ^ 4 * (((2 * s + 1 : ℕ) : ℝ) ^ 2) ^ 3 := by rw [mul_pow, hR1]; ring
        _ < 46656 * K (1 / 2) ^ 4 * ((3 : ℝ) ^ (2 * e₃ + 1)) ^ 3 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsq_lt (by positivity) (by decide)) (by positivity)
        _ = 46656 * K (1 / 2) ^ 4 * (3 : ℝ) ^ (3 * (2 * e₃ + 1)) := by rw [← pow_mul, mul_comm 3]
    linarith
  -- Now deduce `∃! r, r ∈ S₁₁.erase P.s ∧ P.s ∣ r ^ 2 + r + 1`.
  refine ⟨hnot_dvd_12, ?_⟩
  set M₁₁ := ∏ r ∈ S₁₁, r
  have hσ11_pos : 0 < σ 1 (M₁₁ ^ 2) := by rw [hσM₁₁]; exact Finset.prod_pos fun _ _ ↦ by positivity
  have hσ12_pos : 0 < σ 1 (M₁₂ ^ 2) := by rw [hσM₁₂]; exact Finset.prod_pos fun _ _ ↦ by positivity
  have hv_tot : (P.s * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)).factorization P.s = 2 := by
    have hbal1 : P.s * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) = 3 ^ (2 * e₃) * M₁₁ ^ 2 * M₁₂ ^ 2 := by
      simpa only [hv1, one_pow, mul_one] using hbal
    rw [hbal1, Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero 2 (Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos).ne')) (pow_ne_zero 2 hM₁₂_pos.ne'),
      add_apply, Nat.factorization_mul (by positivity) (pow_ne_zero 2 (Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos).ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_pow, smul_apply, smul_eq_mul, Nat.prime_three.factorization, Finsupp.single_eq_of_ne hs_ne3,
      mul_zero, zero_add]
    have hv_M12 : M₁₂.factorization P.s = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
      obtain ⟨s, hs, hds⟩ := hs_pr.prime.exists_mem_finset_dvd hd
      have hs_pr' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
      have heq := (Nat.prime_dvd_prime_iff_eq hs_pr hs_pr').mp hds
      have := (Finset.mem_filter.mp hs).2.2; omega
    have hv_M11 : M₁₁.factorization P.s = 1 := by
      dsimp only [M₁₁]
      rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).ne_zero,
        Finset.sum_eq_single P.s (fun r hr hne_r ↦ by
          rw [(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).factorization,
            Finsupp.single_eq_of_ne (Ne.symm hne_r)]) (fun h ↦ absurd hs_in_S11 h),
        hs_pr.factorization_self]
    rw [hv_M11, hv_M12]
  rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' hσ11_pos.ne') hσ12_pos.ne', add_apply,
    Nat.factorization_mul P.hs_pos.ne' hσ11_pos.ne', add_apply,
    hs_pr.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_dvd_12, add_zero] at hv_tot
  have hv_sum1 : ∑ r ∈ S₁₁.erase P.s, (r ^ 2 + r + 1).factorization P.s = 1 := by
    have hv1 : (σ 1 (M₁₁ ^ 2)).factorization P.s = 1 := by omega
    rw [hσM₁₁, Nat.factorization_prod_apply fun _ _ ↦ by positivity,
      ← Finset.add_sum_erase S₁₁ _ hs_in_S11] at hv1
    have h0 : (P.s ^ 2 + P.s + 1).factorization P.s = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hs_pr.not_dvd_one ((Nat.dvd_add_right (dvd_add (dvd_pow_self P.s (by decide)) (dvd_refl P.s))).mp hd)
    omega
  have hex : ∃ r ∈ S₁₁.erase P.s, 0 < (r ^ 2 + r + 1).factorization P.s := by
    by_contra hnone; push Not at hnone
    have : ∑ r ∈ S₁₁.erase P.s, (r ^ 2 + r + 1).factorization P.s = 0 :=
      Finset.sum_eq_zero fun r hr ↦ Nat.eq_zero_of_le_zero (hnone r hr)
    omega
  rcases hex with ⟨r₀, hr₀_er, hv0_pos⟩
  refine ⟨r₀, ⟨hr₀_er, (hs_pr.dvd_iff_one_le_factorization (by positivity)).mpr hv0_pos⟩,
    fun r ⟨hr_er, hr_dvd⟩ ↦ ?_⟩
  by_contra hne_r
  have h1 : 1 ≤ (r ^ 2 + r + 1).factorization P.s := (hs_pr.dvd_iff_one_le_factorization (by positivity)).mp hr_dvd
  have h2 : (r₀ ^ 2 + r₀ + 1).factorization P.s + (r ^ 2 + r + 1).factorization P.s ≤
      ∑ x ∈ S₁₁.erase P.s, (x ^ 2 + x + 1).factorization P.s := by
    have hsub : ({r₀, r} : Finset ℕ) ⊆ S₁₁.erase P.s := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hr₀_er; exact hr_er
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ (x ^ 2 + x + 1).factorization P.s) hsub
    rwa [Finset.sum_pair (Ne.symm hne_r)] at hle
  omega

/-- **[Block 3 — Theorem 11 (Anti-Spoof Filter & Concrete Local Witnesses)]**:
Certifies Descartes' spoof (`descartesSpoof`), Voight's negative spoof (`voightSpoof`, `-127 + 1 < 0`),
the Slice (i) `r₀ = 13` local witness (`4 * 398581 = 3 ^ 13 + 1`, `1093 ^ 2 + 1093 + 1 = 3 * 398581`),
and the Slice (iii) Case 1b `Φ₅(31) = 5 * 11 * 17351` witness (`∀ q ∈ [53, 131], ¬ q ^ 2 ∣ 17351`). -/
theorem descartes_and_voight_slice_closure_filter :
    let N : ℕ := 198585576189
    IsSpoofPerfect descartesSpoof ∧
    ¬ Nat.Perfect N ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
    IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
    (4 * 398581 = 3 ^ 13 + 1 ∧ Nat.Prime 398581 ∧ Nat.Prime 1093 ∧
      1093 ^ 2 + 1093 + 1 = 3 * 398581) ∧
    (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1 = 954305 ∧ 954305 = 5 * 11 * 17351 ∧
      ∀ q ∈ Finset.Icc 53 131, ¬ (q ^ 2 ∣ 17351)) := by
  have hD := descartes_and_voight_radical_wall_half_filter
  refine ⟨hD.1, hD.2.1, hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.1,
    by unfold IsSpoofPerfect voightSpoof; decide, by decide,
    ⟨by decide, prime_398581_td, by norm_num, by decide⟩,
    ⟨by decide, by decide, no_sq_dvd_17351_in_53_131_td⟩⟩

end Strategy.Proofs
