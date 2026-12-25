module

public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Assumptions.Proofs.Nielsen
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.OneRestrainedAndTopPrimeCoupling
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.Voie5BakerSharpBridge
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.RadicalTierCConditionalCorridor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# `1`-Restrained Total Attack: Unconditional Dris Kill, `g = 13` 9-Prime Chain, Repunit Tier C,
# `3 ∉ S_p` Kill (`5 ≤ α ≤ 21`), `JRB` Lock B Finiteness, & Ochem–Zelinsky `10^(503·10^9)` Impossibilities

Self-contained Lean 4 (`v4.37.0`) formalization (pure Mathlib, ZERO TauCeti dependency,
ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `unsafe`, ZERO `native_decide`,
ZERO new global typeclass instances [`IMP-06`], strictly anti-`IMP-12`):

- **Block 1 (`L4`)**: 100% unconditional kill of `1`-restrained OPNs in the Dris narrow band
  (`α = 1, m < p`), yielding `P.p < P.m` for every `1`-restrained `α = 1` OPN.
- **Block 2 (`L5`)**: 100% unconditional `g = 13` (`v₃ = 8, p = 757`) kill via the 9-prime
  `M₁⁽¹⁾` chain `{7, 13, 37, 61, 67, 97, 151, 379, 787}`, `¬ (5 ∣ σ 1 (3 ^ (2 * e)))`,
  unconditional Exact Tier C (`(radical n)^2 < n`) whenever `σ 1 (3 ^ n.factorization 3)` is
  composite, and complete `g = 1` base-3 repunit anatomy.
- **Block 3 (`L6` & `V5S-1A`)**: unconditional `e₃ < 3 ^ (3 * P.α + 2)` and `e₃ ≤ 35` at `α = 5`
  for `3 ∈ S_p` in Lock B, plus zero-`abc` Ochem–Zelinsky kill of `3 ∈ S_p` for ALL `P.α ≤ 21`.
- **Block 4 (`L7`, `L10`, `p1_prober 1F`, & `JRB` Lock B Finiteness)**: `α = 5` pairwise-coprime
  splitting, universal Lock B `3^(e₃ - v₃(α + 1)) < 2 * (P.v / 3^(v₃(P.v)))`, explicit `(v₃, α)`
  Nielsen bound & OZ `21 ≤ omega n`, unconditional `3 ∈ S_p` Lock B finiteness, and `JRB`-only
  fixed-`α` Lock B finiteness (off fixed nonzero `Poly r = 0` hypersurfaces).
- **Block 5 (`L8` & Repaired `V5S-1B`)**: Ochem–Zelinsky (`n > 10^(503·10^9)`) + `EffectiveABC`
  10-billion-digit impossibilities on `ResLockBAlpha5`.
- **Block 6 (`p1_prober Sec 2.2B` Closed-Form Baker `α = 5`, `L9(1)` `α = 9..41`, & Cleaned
  `L9(2)`/`V5S-1D` Repunit Tier C)**: zero-table closed-form `BakerExplicitABC` impossibilities
  under Ochem–Zelinsky.
- **Block 7**: Pure-`ℕ` anti-spoof filter on `descartesSpoof = 198585576189` and local `p = 73,
  α = 17` witness.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Private Structural & Arithmetic Helpers (`_ork`) -/

private lemma m_pos_ork {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma odd_of_dvd_odd_ork {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private lemma params_fac_n_eq_two_m_ork {n q : ℕ} (P : OddPerfectParams n) (hqp : q ≠ P.p) :
    n.factorization q = 2 * P.m.factorization q := by
  have hm0 : P.m ≠ 0 := (m_pos_ork P).ne'
  have hp0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hfn : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
    congrArg Nat.factorization P.hn_eq
  rw [hfn, Nat.factorization_mul hp0 (pow_ne_zero 2 hm0), add_apply,
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, P.hp_prime.factorization,
    Finsupp.single_eq_of_ne hqp, mul_zero, zero_add]

private lemma params_fac_p_ork {n : ℕ} (P : OddPerfectParams n) :
    n.factorization P.p = P.α := by
  have hm0 : P.m ≠ 0 := (m_pos_ork P).ne'
  have hp0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hp_not_m : P.p ∉ P.m.primeFactors := (omega_and_radical_eq_of_params n P).2.1
  have hp_fm : P.m.factorization P.p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd ↦
      hp_not_m ((Nat.mem_primeFactors_of_ne_zero hm0).mpr ⟨P.hp_prime, hd⟩)
  have hfn : n.factorization = (P.p ^ P.α * P.m ^ 2).factorization :=
    congrArg Nat.factorization P.hn_eq
  rw [hfn, Nat.factorization_mul hp0 (pow_ne_zero 2 hm0), add_apply,
    Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, P.hp_prime.factorization_self, hp_fm, mul_one, mul_zero, add_zero]

private lemma sigma_prime_pow_pos_ork {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma sigma_prime_sq_eq_ork {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one]
  ring

private lemma odd_prime_dvd_sigma_mem_n_ork {n q r : ℕ} (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr_odd : Odd r)
    (hdvd : r ∣ σ 1 (q ^ n.factorization q)) : r ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hr_2n : r ∣ 2 * n := by
    rw [← hσ, sigma_one_eq_prod_primeFactors hn0]
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hr_n : r ∣ n :=
    (Nat.Coprime.symm (Nat.coprime_two_left.mpr hr_odd)).dvd_of_dvd_mul_left hr_2n
  exact (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hr, hr_n⟩

private lemma prod_fin_succ_eq_factorial_ork (M : ℕ) :
    (∏ j : Fin M, (j.1 + 1)) = Nat.factorial M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.prod_univ_castSucc, Nat.factorial_succ, mul_comm, ← ih]
    simp

private lemma factorial_lower_elem_ork (M : ℕ) :
    (M : ℝ) ^ M ≤ Real.exp (M : ℝ) * (Nat.factorial M : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1)
  have hterm : (M : ℝ) ^ M / (Nat.factorial M : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1), (M : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ (M : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
  have hle : (M : ℝ) ^ M / (Nat.factorial M : ℝ) ≤ Real.exp (M : ℝ) := le_trans hterm hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial M : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  exact (div_le_iff₀ hfac_pos).mp hle

private lemma two_mul_pow_le_six_pow_factorial_ork (M : ℕ) :
    (2 * M) ^ M ≤ 6 ^ M * Nat.factorial M := by
  have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hreal : ((2 * M : ℕ) : ℝ) ^ M ≤ ((6 ^ M * Nat.factorial M : ℕ) : ℝ) := by
    have hfl := factorial_lower_elem_ork M
    have hexp_le : Real.exp (M : ℝ) ≤ (3 : ℝ) ^ M := by
      rw [← mul_one (M : ℝ), Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp3.le M
    have h1 : (M : ℝ) ^ M ≤ (3 : ℝ) ^ M * (Nat.factorial M : ℝ) :=
      le_trans hfl (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)
    have hl : (2 : ℝ) ^ M * (M : ℝ) ^ M = ((2 * M : ℕ) : ℝ) ^ M := by
      rw [← mul_pow]; push_cast; ring
    have hr : (2 : ℝ) ^ M * ((3 : ℝ) ^ M * (Nat.factorial M : ℝ)) =
        ((6 ^ M * Nat.factorial M : ℕ) : ℝ) := by
      push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
    rwa [hl, hr] at h2
  exact_mod_cast hreal

/-- Direct `P.m` factorial lower bound for EVERY `1`-restrained OPN:
`3 ^ e₃ * (6 ^ M * M!) ≤ P.m`, where `e₃ = P.m.factorization 3` and
`M = 2 * e₃ - (P.α + 1).factorization 3`. -/
private lemma one_restrained_m_factorial_lower_ork
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) :
    let e₃ := P.m.factorization 3
    let M := 2 * e₃ - (P.α + 1).factorization 3
    3 ^ e₃ * (6 ^ M * Nat.factorial M) ≤ P.m := by
  intro e₃ M
  have hm_pos := m_pos_ork P
  obtain ⟨_, _, _, _, _, _, hM11_eq, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1r
  set M11 := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  set emb := M11.orderEmbOfFin hM11_eq
  have hemb_mem : ∀ j : Fin M, emb j ∈ M11 := fun j ↦ M11.orderEmbOfFin_mem hM11_eq j
  have hemb_props : ∀ j : Fin M, 7 ≤ emb j ∧ emb j % 6 = 1 := by
    intro j
    rcases Finset.mem_filter.mp (hemb_mem j) with ⟨hrm, _, hr1⟩
    have hr_pr := Nat.prime_of_mem_primeFactors hrm
    have hr_odd := odd_of_dvd_odd_ork hodd (Nat.dvd_of_mem_primeFactors hrm)
    have h2 := hr_pr.two_le
    have hmod2 := Nat.odd_iff.mp hr_odd
    exact ⟨by omega, by omega⟩
  have hemb_lb : ∀ k : ℕ, ∀ hk : k < M, 6 * (k + 1) + 1 ≤ emb ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact (hemb_props ⟨0, hk⟩).1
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
        prod_fin_succ_eq_factorial_ork]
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
        have hrange : Set.range emb = (M11 : Set ℕ) := M11.range_orderEmbOfFin hM11_eq
        have : x ∈ Set.range emb := hrange.symm ▸ hx
        exact this
    rw [← h1', ← h2']
    exact Finset.prod_le_prod fun j _ ↦ by
      have hlb := hemb_lb j.1 j.2
      rw [Fin.eta] at hlb
      omega
  have hM11_sub_m : M11 ⊆ P.m.primeFactors := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrm, hrp, _⟩
    rw [(omega_and_radical_eq_of_params n P).1] at hrm
    exact (Finset.mem_insert.mp hrm).resolve_left hrp
  have hprod_dvd_m : (∏ r ∈ M11, r) ∣ P.m :=
    dvd_trans (Finset.prod_dvd_prod_of_subset M11 P.m.primeFactors (fun r ↦ r) hM11_sub_m)
      (radical_dvd_self hm_pos.ne').1
  have h3pow_dvd_m : 3 ^ e₃ ∣ P.m :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hm_pos.ne').mpr le_rfl
  have hcop_3_prod : Nat.Coprime (3 ^ e₃) (∏ r ∈ M11, r) := by
    refine Nat.Coprime.pow_left e₃ (Nat.Coprime.prod_right fun r hr ↦ ?_)
    have hr1 := (Finset.mem_filter.mp hr).2.2
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hmul_dvd : 3 ^ e₃ * (∏ r ∈ M11, r) ∣ P.m :=
    hcop_3_prod.mul_dvd_of_dvd_of_dvd h3pow_dvd_m hprod_dvd_m
  exact le_trans (Nat.mul_le_mul_left _ hprod_ge) (Nat.le_of_dvd hm_pos hmul_dvd)

/-! ### Block 1 (`L4`) — 100% Unconditional Kill of `1`-Restrained Dris Narrow Band -/

/-- **Block 1 (`L4` — Anti-`IMP-12` 100% Unconditional Kill)**:
No `1`-restrained odd perfect number lies in the Dris narrow band (`α = 1, m < p`). -/
theorem one_restrained_dris_narrow_band_impossible_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) : False := by
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
  have h3_dvd_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3 ^ 4) h34
  have hp12 : P.p % 12 = 1 :=
    (one_restrained_three_structure_all_alpha n P hodd hperf h1r).2.1
  obtain ⟨_, _, _, _, _, _, _, _, q, hq_mem, hq7, he2, _, hu_eq, _, hp_eq, h2v2, _, _, hcomp⟩ :=
    dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hobs :=
    (dris_narrow_band_mod_four_three_and_three_dvd_obstruction n hodd hperf P hα1 hm_lt q
      hq_mem hu_eq hp_eq h2v2 hq7 he2 hcomp).2.2 h3_dvd_n
  have hp144 : P.p % 144 = 17 := hobs.2.2.2.2.2
  omega

/-- Immediate unconditional corollary of `L4`: EVERY `1`-restrained `α = 1` OPN satisfies `P.p < P.m`. -/
theorem one_restrained_alpha_one_euler_prime_lt_m
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) : P.p < P.m := by
  have hne : P.m ≠ P.p := by
    intro heq
    have hcop : Nat.Coprime P.p P.m := P.hcop
    rw [heq, Nat.coprime_self] at hcop
    exact P.hp_prime.ne_one hcop
  have hnot_lt : ¬ (P.m < P.p) := fun hlt ↦
    one_restrained_dris_narrow_band_impossible_unconditional hodd hperf h1r P hα1 hlt
  omega

/-! ### Block 2 (`L5`) — Unconditional `g = 13` 9-Prime Chain, Composite `σ(3^{v₃})` Tier C,
### & Complete `g = 1` Base-3 Repunit Anatomy -/

/-- Auxiliary pure-`ℕ` congruence: `5` NEVER divides `σ 1 (3 ^ (2 * e))` for any `e : ℕ`. -/
theorem not_five_dvd_sigma_three_pow_even (e : ℕ) : ¬ (5 ∣ σ 1 (3 ^ (2 * e))) := by
  have hmod3 : ∀ k : ℕ, 3 ^ (2 * k + 1) % 5 = 3 ∨ 3 ^ (2 * k + 1) % 5 = 2 := by
    intro k
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      have hsp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [hsp, pow_add, Nat.mul_mod]
      rcases ih with h3 | h2
      · rw [h3]; exact Or.inr (by decide)
      · rw [h2]; exact Or.inl (by decide)
  intro h5
  have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
  have hme := hmod3 e
  rcases h5 with ⟨k, hk⟩
  rw [hk] at hgeom
  omega

/-- **Block 2 (`L5` — 100% Unconditional `g = 13` Kill via the 9-Prime `M₁⁽¹⁾` Chain)**:
No `1`-restrained OPN has `P.α = 1`, `n.factorization 3 = 8`, and `P.p = 757`.
Chases the 9 distinct primes `{7, 13, 37, 61, 67, 97, 151, 379, 787} ⊆ M₁⁽¹⁾`, contradicting
`|M₁⁽¹⁾| = 2 * e₃ = 8`. -/
theorem one_restrained_v3_eight_p_757_impossible_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hv3 : n.factorization 3 = 8) (hp757 : P.p = 757) : False := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1r h34
  obtain ⟨_, _, _, _, _, _, hM11_card, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
  have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 :=
    params_fac_n_eq_two_m_ork P (by omega)
  have he3_eq4 : P.m.factorization 3 = 4 := by omega
  set M11 : Finset ℕ := n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)
  have hcard8 : M11.card = 8 := by change _ = 2 * P.m.factorization 3 at hM11_card; omega
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
  have hp_mem : 757 ∈ n.primeFactors := by
    rw [← hp757, (omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self _ _
  have hfp_eq1 : n.factorization 757 = 1 := by
    rw [← hp757, params_fac_p_ork P, hα1]
  -- Helper: from `q ∈ n.primeFactors` with `q ≠ 757, q ≠ 3` and odd prime `r ∣ q^2 + q + 1`, `r ∈ n.primeFactors`
  have hstep : ∀ {q r : ℕ}, q ∈ n.primeFactors → q ≠ 757 → q ≠ 3 →
      r.Prime → Odd r → r ∣ q ^ 2 + q + 1 → r ∈ n.primeFactors := by
    intro q r hqm hqp hq3 hr_pr hr_odd hdvd
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hfq : n.factorization q = 2 := hrest_eq2 q hqm (by omega) hq3
    have hdvd_σ : r ∣ σ 1 (q ^ n.factorization q) := by
      rw [hfq, sigma_prime_sq_eq_ork hq_pr]; exact hdvd
    exact odd_prime_dvd_sigma_mem_n_ork hperf hqm hr_pr hr_odd hdvd_σ
  -- Step 1: `13 ∣ σ 1 (3 ^ 8) = 9841 = 13 * 757`
  have h13_mem : 13 ∈ n.primeFactors := by
    have hσ38 : σ 1 (3 ^ 8) = 13 * 757 := by
      rw [sigma_one_prime_pow Nat.prime_three 8]; decide
    refine odd_prime_dvd_sigma_mem_n_ork hperf h3_mem (by norm_num) (by decide) ?_
    rw [hv3, hσ38]; exact dvd_mul_right 13 757
  -- Step 2: `379 ∣ σ 1 (757 ^ 1) = 758 = 2 * 379`
  have h379_mem : 379 ∈ n.primeFactors := by
    have hσp : σ 1 (757 ^ 1) = 2 * 379 := by
      rw [pow_one, sigma_one_apply, Nat.Prime.divisors (by norm_num : Nat.Prime 757)]
      decide
    refine odd_prime_dvd_sigma_mem_n_ork hperf hp_mem (by norm_num) (by decide) ?_
    rw [hfp_eq1, hσp]; exact dvd_mul_left 379 2
  -- Step 3: `61 ∣ 13^2 + 13 + 1 = 183 = 3 * 61`
  have h61_mem : 61 ∈ n.primeFactors :=
    hstep h13_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  -- Step 4: `787 ∣ 379^2 + 379 + 1 = 144021 = 183 * 787`
  have h787_mem : 787 ∈ n.primeFactors :=
    hstep h379_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  -- Step 5: `97 ∣ 61^2 + 61 + 1 = 3783 = 39 * 97`
  have h97_mem : 97 ∈ n.primeFactors :=
    hstep h61_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  -- Step 6: `37, 151 ∣ 787^2 + 787 + 1 = 620157 = 3 * 37^2 * 151`
  have h37_mem : 37 ∈ n.primeFactors :=
    hstep h787_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have h151_mem : 151 ∈ n.primeFactors :=
    hstep h787_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  -- Step 7: `7, 67 ∣ 37^2 + 37 + 1 = 1407 = 3 * 7 * 67`
  have h7_mem : 7 ∈ n.primeFactors :=
    hstep h37_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have h67_mem : 67 ∈ n.primeFactors :=
    hstep h37_mem (by decide) (by decide) (by norm_num) (by decide) (by decide)
  set S9 : Finset ℕ := {7, 13, 37, 61, 67, 97, 151, 379, 787}
  have hS9_sub : S9 ⊆ M11 := by
    intro r hr
    simp only [S9, Finset.mem_insert, Finset.mem_singleton] at hr
    refine Finset.mem_filter.mpr ?_
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨h7_mem, by omega, by decide⟩
    · exact ⟨h13_mem, by omega, by decide⟩
    · exact ⟨h37_mem, by omega, by decide⟩
    · exact ⟨h61_mem, by omega, by decide⟩
    · exact ⟨h67_mem, by omega, by decide⟩
    · exact ⟨h97_mem, by omega, by decide⟩
    · exact ⟨h151_mem, by omega, by decide⟩
    · exact ⟨h379_mem, by omega, by decide⟩
    · exact ⟨h787_mem, by omega, by decide⟩
  have hS9_card : S9.card = 9 := by decide
  have hle : S9.card ≤ M11.card := Finset.card_le_card hS9_sub
  omega

/-- **Block 2 (`L5` — Unconditional Exact Tier C Whenever `σ(3^{v₃})` Is Composite)**:
If `n` is a `1`-restrained OPN with `P.p ∣ σ 1 (3 ^ n.factorization 3)` and
`¬ (σ 1 (3 ^ n.factorization 3)).Prime`, then `(radical n) ^ 2 < n`. -/
theorem one_restrained_q0_three_tier_C_of_composite_sigma_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hp_dvd : P.p ∣ σ 1 (3 ^ (n.factorization 3)))
    (hcomp : ¬ (σ 1 (3 ^ (n.factorization 3))).Prime) :
    (radical n) ^ 2 < n := by
  by_cases hα1 : P.α = 1
  · by_contra hnot
    have hfail : n ≤ (radical n) ^ 2 := by omega
    have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
    rcases one_restrained_euler_gen_three_rad_ge_sqrt_pinch n P hodd hperf h1r h34 hα1
        hp_dvd hfail with hσ_eq | ⟨hv3_8, hp757⟩
    · exact hcomp (hσ_eq ▸ P.hp_prime)
    · exact one_restrained_v3_eight_p_757_impossible_unconditional hodd hperf h1r P hα1 hv3_8 hp757
  · exact (radical_sq_lt_iff_alpha_one_p_lt_K_sq P).mpr (fun h ↦ absurd h hα1)

/-- Elementary prime-exponent necessity for base-3 repunit primes:
if `5 ≤ L` and `2 * p + 1 = 3 ^ L` with `p.Prime`, then `L.Prime`. -/
private lemma base3_repunit_prime_exp_prime_ork {p L : ℕ} (hp : p.Prime) (hL5 : 5 ≤ L)
    (heq : 2 * p + 1 = 3 ^ L) : L.Prime := by
  by_contra hnp
  set d := L.minFac
  have hd_pr : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ L := Nat.minFac_dvd L
  have hd2 : 2 ≤ d := hd_pr.two_le
  have hd_lt : d < L := lt_of_le_of_ne (Nat.minFac_le (by omega)) fun he ↦ hnp (he ▸ hd_pr)
  obtain ⟨k, hk⟩ := hd_dvd
  have h3d_ge9 : 9 ≤ 3 ^ d := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hd2)
  have hmod_step : 1 ≡ 3 ^ d [MOD 3 ^ d - 1] :=
    (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
  have hmod_L : 1 ≡ 3 ^ L [MOD 3 ^ d - 1] := by
    rw [hk, pow_mul]
    simpa only [one_pow] using hmod_step.pow k
  have hdvd_sub : 3 ^ d - 1 ∣ 3 ^ L - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow L 3 (by decide))).mp hmod_L
  have h3d_odd : Odd (3 ^ d) := (by decide : Odd 3).pow
  have h2_dvd_3d1 : 2 ∣ 3 ^ d - 1 := by
    rcases h3d_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have h2_eq_3d1 : 2 * ((3 ^ d - 1) / 2) = 3 ^ d - 1 := Nat.mul_div_cancel' h2_dvd_3d1
  have h2p_eq : 2 * p = 3 ^ L - 1 := by omega
  have hmul_dvd : 2 * ((3 ^ d - 1) / 2) ∣ 2 * p := by rw [h2_eq_3d1, h2p_eq]; exact hdvd_sub
  have hdvd_p : (3 ^ d - 1) / 2 ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hmul_dvd
  have h3d_lt_3L : 3 ^ d < 3 ^ L := Nat.pow_lt_pow_right (by decide) hd_lt
  have hgt1 : 1 < (3 ^ d - 1) / 2 := by omega
  have hlt_p : (3 ^ d - 1) / 2 < p := by omega
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hself <;> omega

/-- **Block 2 (`L5` — Complete `g = 1` Base-3 Repunit Anatomy)**:
Whenever a `1`-restrained OPN with `P.p ∣ σ 1 (3 ^ n.factorization 3)` fails Exact Tier C
(`n ≤ (radical n) ^ 2`), it is forced into the unique `g = 1` base-3 repunit corridor:
`P.α = 1`, `L = 2 * e₃ + 1 ≥ 7` prime, `2 * P.p + 1 = 3 ^ L`, `4 * (P.s * P.v ^ 2) = 3 ^ L + 1`,
every prime factor `q ∣ P.s * P.v ^ 2` satisfies `q % (2 * L) = 1 ∧ q % 3 = 1`, and
`13 * n < (radical n) ^ 2 ∧ 2 * (radical n) ^ 2 < 27 * n`. -/
theorem one_restrained_q0_three_tier_C_failure_repunit_anatomy
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hp_dvd : P.p ∣ σ 1 (3 ^ (n.factorization 3)))
    (hfail : n ≤ (radical n) ^ 2) :
    let e₃ := P.m.factorization 3
    let L := 2 * e₃ + 1
    P.α = 1 ∧ 7 ≤ L ∧ L.Prime ∧
    2 * P.p + 1 = 3 ^ L ∧
    4 * (P.s * P.v ^ 2) = 3 ^ L + 1 ∧
    (∀ q ∈ (P.s * P.v ^ 2).primeFactors, q % (2 * L) = 1 ∧ q % 3 = 1) ∧
    13 * n < (radical n) ^ 2 ∧ 2 * (radical n) ^ 2 < 27 * n := by
  intro e₃ L
  have hα1 : P.α = 1 := by
    by_contra hne
    have hlt := (radical_sq_lt_iff_alpha_one_p_lt_K_sq P).mpr (fun h ↦ absurd h hne)
    omega
  have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
  have hσ_eq : σ 1 (3 ^ n.factorization 3) = P.p := by
    rcases one_restrained_euler_gen_three_rad_ge_sqrt_pinch n P hodd hperf h1r h34 hα1
        hp_dvd hfail with h | ⟨hv3_8, hp757⟩
    · exact h
    · exfalso
      exact one_restrained_v3_eight_p_757_impossible_unconditional hodd hperf h1r P hα1 hv3_8 hp757
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * e₃ := params_fac_n_eq_two_m_ork P h3_ne_p
  obtain ⟨he₃_ge2, _, _, _, _, _, _, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
  have h2p1 : 2 * P.p + 1 = 3 ^ L := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
    rw [hv3_eq] at hσ_eq
    rw [hσ_eq] at hgeom
    dsimp only [L]; omega
  have hL_ge5 : 5 ≤ L := by dsimp only [L]; omega
  have hL_ge7 : 7 ≤ L := by
    by_contra hlt
    have he₃_eq2 : e₃ = 2 := by dsimp only [L] at hlt; omega
    have hL5 : L = 5 := by dsimp only [L]; omega
    rw [hL5] at h2p1
    have hp121 : P.p = 121 := by omega
    exact absurd (hp121 ▸ P.hp_prime) (by norm_num : ¬ Nat.Prime 121)
  have hL_pr : L.Prime := base3_repunit_prime_exp_prime_ork P.hp_prime hL_ge5 h2p1
  have hp1_eq : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    linarith
  have h4sv2 : 4 * (P.s * P.v ^ 2) = 3 ^ L + 1 := by omega
  have hq_congr : ∀ q ∈ (P.s * P.v ^ 2).primeFactors, q % (2 * L) = 1 ∧ q % 3 = 1 := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sv2 : q ∣ P.s * P.v ^ 2 := Nat.dvd_of_mem_primeFactors hq
    have hq_dvd_3L1 : q ∣ 3 ^ L + 1 := dvd_trans hq_dvd_sv2 ⟨4, by rw [← h4sv2, mul_comm]⟩
    have hq_dvd_n : q ∣ n := by
      have hq_dvd_m : q ∣ P.m := by
        rcases hq_pr.dvd_mul.mp hq_dvd_sv2 with hs | hv2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs P.u) P.v
        · exact dvd_mul_of_dvd_right (hq_pr.dvd_of_dvd_pow hv2) (P.s * P.u)
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hq_dvd_m (by decide)) _
    have hq_odd : Odd q := odd_of_dvd_odd_ork hodd hq_dvd_n
    have hq_ne2 : q ≠ 2 := fun h ↦ by rw [h] at hq_odd; exact absurd hq_odd (by decide)
    have hq_ne3 : q ≠ 3 := by
      intro h3
      rw [h3] at hq_dvd_3L1
      have h3_dvd_pow : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
      have h3_dvd_1 : 3 ∣ 1 := (Nat.dvd_add_right h3_dvd_pow).mp hq_dvd_3L1
      exact absurd h3_dvd_1 (by decide)
    -- Part A: `q % (2 * L) = 1` via exact order `orderOf u = 2 * L` in `(ZMod q)ˣ`
    have hq_mod2L : q % (2 * L) = 1 := by
      have : Fact q.Prime := ⟨hq_pr⟩
      have h3_ne0 : (3 : ZMod q) ≠ 0 := by
        intro h0
        have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h0
        exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_three).mp hd3)
      let u : (ZMod q)ˣ := Units.mk0 (3 : ZMod q) h3_ne0
      have hu_powL : u ^ L = -1 := by
        apply Units.ext
        have h0 : ((3 ^ L + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_3L1
        push_cast at h0
        change (3 : ZMod q) ^ L = -1
        exact eq_neg_of_add_eq_zero_left h0
      have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
        intro heq
        have h20 : (2 : ZMod q) = 0 := by
          have : (1 : ZMod q) + 1 = 0 := by
            calc (1 : ZMod q) + 1 = -1 + 1 := by rw [heq]
              _ = 0 := neg_add_cancel 1
          norm_num at this ⊢
          exact this
        have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
        exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hd2)
      have hu_powL_ne1 : u ^ L ≠ 1 := fun h1 ↦ by
        have hval : ((u ^ L : (ZMod q)ˣ) : ZMod q) = 1 := congrArg Units.val h1
        rw [hu_powL] at hval
        exact hneg1_ne1 hval
      have hu_pow2L : u ^ (2 * L) = 1 := by
        rw [mul_comm, pow_mul, hu_powL]; norm_num
      have hord_dvd_2L : orderOf u ∣ 2 * L := orderOf_dvd_iff_pow_eq_one.mpr hu_pow2L
      have hord_ndvd_L : ¬ (orderOf u ∣ L) := fun h ↦
        hu_powL_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
      have hL_dvd_ord : L ∣ orderOf u := by
        by_contra hndvd
        have hcop : Nat.Coprime (orderOf u) L := (hL_pr.coprime_iff_not_dvd.mpr hndvd).symm
        have hord_dvd_2 : orderOf u ∣ 2 := hcop.dvd_of_dvd_mul_right hord_dvd_2L
        have hu2 : u ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_2
        have h3sq : (3 : ZMod q) ^ 2 = 1 := congrArg Units.val hu2
        have h80 : ((8 : ℕ) : ZMod q) = 0 := by
          have : (3 : ZMod q) ^ 2 - 1 = 0 := sub_eq_zero.mpr h3sq
          norm_num at this ⊢
          exact this
        have hd8 : q ∣ 8 := (ZMod.natCast_eq_zero_iff 8 q).mp h80
        have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp
          (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by simpa using hd8))
        exact hq_ne2 hq2
      obtain ⟨t, ht⟩ := hL_dvd_ord
      have ht_dvd2 : t ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hL_pr.pos
        (by rw [← ht, mul_comm L 2]; exact hord_dvd_2L)
      have ht_ne1 : t ≠ 1 := fun h1 ↦ hord_ndvd_L (by rw [ht, h1, mul_one])
      have ht2 : t = 2 := by
        rcases Nat.prime_two.eq_one_or_self_of_dvd t ht_dvd2 with h1 | h2
        · exact absurd h1 ht_ne1
        · exact h2
      have hord_eq : orderOf u = 2 * L := by rw [ht, ht2, mul_comm]
      have h2L_dvd : 2 * L ∣ q - 1 := by
        have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime hq_pr]
        rw [← hord_eq, ← hcard]
        exact orderOf_dvd_card
      rcases h2L_dvd with ⟨k, hk⟩
      have hq_eq : q = 1 + (2 * L) * k := by have := hq_pr.one_le; omega
      rw [hq_eq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    -- Part B: `q % 3 = 1` via `4 * (y^2 + y + 1) = 3 * (3^L + 1)` with `2 * y + 1 = 3^(e₃ + 1)`
    have hq_mod3 : q % 3 = 1 := by
      have h3e_odd : Odd (3 ^ (e₃ + 1)) := (by decide : Odd 3).pow
      set y : ℕ := (3 ^ (e₃ + 1) - 1) / 2
      have h2y1 : 2 * y + 1 = 3 ^ (e₃ + 1) := by rcases h3e_odd with ⟨t, ht⟩; omega
      have hid : 4 * (y ^ 2 + y + 1) = 3 * (3 ^ L + 1) := by
        have hpow : (3 ^ (e₃ + 1)) ^ 2 = 3 * 3 ^ L := by
          dsimp only [L]; rw [← pow_mul, ← pow_succ']; congr 1; ring
        calc 4 * (y ^ 2 + y + 1) = (2 * y + 1) ^ 2 + 3 := by ring
          _ = (3 ^ (e₃ + 1)) ^ 2 + 3 := by rw [h2y1]
          _ = 3 * 3 ^ L + 3 := by rw [hpow]
          _ = 3 * (3 ^ L + 1) := by ring
      have hq_dvd_4phi : q ∣ 4 * (y ^ 2 + y + 1) := by
        rw [hid]; exact dvd_mul_of_dvd_right hq_dvd_3L1 3
      have hcop4 : Nat.Coprime q 4 := by
        have hcop2 : Nat.Coprime q 2 := hq_pr.coprime_iff_not_dvd.mpr fun hd ↦
          hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hd)
        simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using hcop2.pow_right 2
      have hq_dvd_phi : q ∣ y ^ 2 + y + 1 := hcop4.dvd_of_dvd_mul_left hq_dvd_4phi
      exact (phi3_prime_factor_mod_three hq_pr hq_dvd_phi).resolve_left hq_ne3
    exact ⟨hq_mod2L, hq_mod3⟩
  -- Exact radical ratio `13 * n < (radical n)^2 ∧ 2 * (radical n)^2 < 27 * n`
  have hm_pos := m_pos_ork P
  have h3pow_dvd_m : 3 ^ e₃ ∣ P.m :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hm_pos.ne').mpr le_rfl
  set m' : ℕ := P.m / 3 ^ e₃
  have hm_eq : P.m = 3 ^ e₃ * m' := (Nat.mul_div_cancel' h3pow_dvd_m).symm
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos h3pow_dvd_m) (pow_pos (by decide) _)
  have hcop_3m' : Nat.Coprime 3 m' := by
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have hfm : P.m.factorization 3 = (3 ^ e₃).factorization 3 + m'.factorization 3 := by
      rw [hm_eq, Nat.factorization_mul (pow_ne_zero e₃ (by decide)) hm'_pos.ne', add_apply]
    rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_same] at hfm
    have hm'3 : 1 ≤ m'.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hm'_pos.ne').mp hd
    omega
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1r h34
  have hrad_m' : radical m' = m' := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm'_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m' : q ∣ m' := Nat.dvd_of_mem_primeFactors hq
    have hq_ne3 : q ≠ 3 := fun h ↦
      Nat.prime_three.not_dvd_one (hcop_3m'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hq_dvd_m'))
    have hq_dvd_m : q ∣ P.m := dvd_trans hq_dvd_m' ⟨3 ^ e₃, by rw [hm_eq, mul_comm]⟩
    have hq_mem_m : q ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq_pr, hq_dvd_m⟩
    have hq_mem_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hq_mem_m
    have hq_ne_p : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq_mem_m)
    have hvq_n : n.factorization q = 2 := hrest_eq2 q hq_mem_n hq_ne_p hq_ne3
    have hvq_m : P.m.factorization q = 1 := by
      have := params_fac_n_eq_two_m_ork P hq_ne_p; omega
    have hvq_m' : m'.factorization q = 1 := by
      have hfm : P.m.factorization q = (3 ^ e₃).factorization q + m'.factorization q := by
        rw [hm_eq, Nat.factorization_mul (pow_ne_zero e₃ (by decide)) hm'_pos.ne', add_apply]
      rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_of_ne hq_ne3, zero_add] at hfm
      omega
    rw [hvq_m', pow_one]
  have hrad_n : radical n = 3 * P.p * m' := by
    have hrad_m : radical P.m = 3 * m' := by
      unfold radical
      rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e₃ (by decide)) hm'_pos.ne',
        Nat.primeFactors_prime_pow (by omega : e₃ ≠ 0) Nat.prime_three]
      have h3_not_m' : 3 ∉ m'.primeFactors := fun hm3 ↦
        Nat.prime_three.not_dvd_one
          (hcop_3m'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm3))
      rw [Finset.singleton_union, Finset.prod_insert h3_not_m']
      exact congrArg (3 * ·) hrad_m'
    rw [(omega_and_radical_eq_of_params n P).2.2.2, hrad_m]
    ring
  have hn_val : n = (P.p * m' ^ 2) * 3 ^ (2 * e₃) := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one, show P.s * P.u * P.v = P.m from rfl, hm_eq]
    ring
  have hrad2_val : (radical n) ^ 2 = (P.p * m' ^ 2) * (9 * P.p) := by
    rw [hrad_n]; ring
  have hfactor_pos : 0 < P.p * m' ^ 2 := Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2)
  have h3pow_eq : 3 ^ L = 3 * 3 ^ (2 * e₃) := by dsimp only [L]; rw [pow_succ']
  have he₃_ge3 : 3 ≤ e₃ := by dsimp only [L] at hL_ge7; omega
  have h3pow_gt9 : 9 < 3 ^ (2 * e₃) := by
    calc 9 < 3 ^ 6 := by decide
      _ ≤ 3 ^ (2 * e₃) := Nat.pow_le_pow_right (by decide) (by omega)
  have h13n : 13 * n < (radical n) ^ 2 := by
    rw [hrad2_val]
    conv_lhs => rw [hn_val]
    have hcore : 13 * 3 ^ (2 * e₃) < 9 * P.p := by omega
    calc 13 * ((P.p * m' ^ 2) * 3 ^ (2 * e₃))
        = (P.p * m' ^ 2) * (13 * 3 ^ (2 * e₃)) := by ring
      _ < (P.p * m' ^ 2) * (9 * P.p) := Nat.mul_lt_mul_of_pos_left hcore hfactor_pos
  have h27n : 2 * (radical n) ^ 2 < 27 * n := by
    rw [hrad2_val]
    conv_rhs => rw [hn_val]
    have hcore : 2 * (9 * P.p) < 27 * 3 ^ (2 * e₃) := by omega
    calc 2 * ((P.p * m' ^ 2) * (9 * P.p))
        = (P.p * m' ^ 2) * (2 * (9 * P.p)) := by ring
      _ < (P.p * m' ^ 2) * (27 * 3 ^ (2 * e₃)) := Nat.mul_lt_mul_of_pos_left hcore hfactor_pos
      _ = 27 * ((P.p * m' ^ 2) * 3 ^ (2 * e₃)) := by ring
  exact ⟨hα1, hL_ge7, hL_pr, h2p1, h4sv2, hq_congr, h13n, h27n⟩

/-! ### Block 3 (`L6` & `V5S-1A`) — Unconditional `3 ∉ S_p` Lock B Kill (`5 ≤ α ≤ 21` under OZ) -/

private lemma add_one_le_three_pow_triple_add_two_ork (a : ℕ) : a + 1 ≤ 3 ^ (3 * a + 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hsp : 3 * (a + 1) + 2 = (3 * a + 2) + 3 := by omega
    rw [hsp, pow_add]
    have h27 : 27 = 3 ^ 3 := by decide
    omega

private lemma lt_three_pow_self_ork (k : ℕ) : k < 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- **Block 3 (`L6` — Unconditional `3 ∈ S_p` Lock B `e₃`-Bounds)**:
For every `1`-restrained Lock B OPN (`P.m < P.p ^ P.α`) with `3 ∈ S_p`
(`P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))`):
1. Universal (all `α ≥ 1`): `P.m.factorization 3 < 3 ^ (3 * P.α + 2)`;
2. Sharp `α = 5`: `P.m.factorization 3 ≤ 35`. -/
theorem one_restrained_lock_b_three_in_Sp_e3_bound_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    P.m.factorization 3 < 3 ^ (3 * P.α + 2) ∧
    (P.α = 5 → P.m.factorization 3 ≤ 35) := by
  set e₃ := P.m.factorization 3
  set v := (P.α + 1).factorization 3
  set M := 2 * e₃ - v
  obtain ⟨he₃_ge2, _, _, _, _, _, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1r
  have hm_lb : 3 ^ e₃ * (6 ^ M * Nat.factorial M) ≤ P.m :=
    one_restrained_m_factorial_lower_ork hodd hperf h1r P
  have h2p_lt : 2 * P.p < 3 ^ (2 * e₃ + 1) := by
    have hle := Nat.le_of_dvd (sigma_prime_pow_pos_ork Nat.prime_three (2 * e₃)) hp_dvd
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
    omega
  have h2m_lt : 2 ^ P.α * (3 ^ e₃ * (6 ^ M * Nat.factorial M)) < 3 ^ (P.α * (2 * e₃ + 1)) := by
    have hα_ne : P.α ≠ 0 := by have := P.hα4; omega
    calc 2 ^ P.α * (3 ^ e₃ * (6 ^ M * Nat.factorial M))
        ≤ 2 ^ P.α * P.m := Nat.mul_le_mul_left _ hm_lb
      _ < 2 ^ P.α * P.p ^ P.α := Nat.mul_lt_mul_of_pos_left hm_lt (pow_pos (by decide) _)
      _ = (2 * P.p) ^ P.α := (mul_pow 2 P.p P.α).symm
      _ < (3 ^ (2 * e₃ + 1)) ^ P.α := Nat.pow_lt_pow_left h2p_lt hα_ne
      _ = 3 ^ (P.α * (2 * e₃ + 1)) := by rw [← pow_mul, mul_comm]
  -- Part 1: Universal `e₃ < 3 ^ (3 * P.α + 2)`
  have hpart1 : e₃ < 3 ^ (3 * P.α + 2) := by
    by_contra hge
    push Not at hge
    have hv_le : v ≤ P.α + 1 := by
      have h3v : 3 ^ v ≤ P.α + 1 :=
        Nat.le_of_dvd (Nat.succ_pos P.α)
          ((Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero P.α)).mpr le_rfl)
      have hv_lt := lt_three_pow_self_ork v
      omega
    have hv_le_e₃ : v ≤ e₃ := le_trans hv_le (le_trans (add_one_le_three_pow_triple_add_two_ork P.α) hge)
    have hM_ge : e₃ ≤ M := by omega
    have hbase : 3 ^ (3 * P.α + 2) ≤ 2 * M := by omega
    have hpow_ge : 3 ^ (P.α * (2 * e₃ + 1)) ≤ 2 ^ P.α * (3 ^ e₃ * (6 ^ M * Nat.factorial M)) := by
      have hexp : P.α * (2 * e₃ + 1) ≤ (3 * P.α + 2) * e₃ := by nlinarith
      calc 3 ^ (P.α * (2 * e₃ + 1))
          ≤ 3 ^ ((3 * P.α + 2) * e₃) := Nat.pow_le_pow_right (by decide) hexp
        _ = (3 ^ (3 * P.α + 2)) ^ e₃ := pow_mul 3 _ _
        _ ≤ (2 * M) ^ e₃ := Nat.pow_le_pow_left hbase e₃
        _ ≤ (2 * M) ^ M := Nat.pow_le_pow_right (by omega) hM_ge
        _ ≤ 6 ^ M * Nat.factorial M := two_mul_pow_le_six_pow_factorial_ork M
        _ ≤ 3 ^ e₃ * (6 ^ M * Nat.factorial M) := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
        _ ≤ 2 ^ P.α * (3 ^ e₃ * (6 ^ M * Nat.factorial M)) :=
            Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
    omega
  -- Part 2: Sharp `P.α = 5 → e₃ ≤ 35`
  have hpart2 : P.α = 5 → e₃ ≤ 35 := by
    intro hα5
    by_contra hgt
    have he36 : 36 ≤ e₃ := by omega
    have hv1 : v = 1 := by
      have h6 : (6 : ℕ).factorization 3 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
          add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_self,
          Finsupp.single_eq_of_ne (by decide)]
      dsimp only [v]; rwa [hα5]
    have hM_eq : M = 2 * e₃ - 1 := by omega
    have hM71 : 71 ≤ M := by omega
    have he_lt : Real.exp 1 < 27182818286 / 10 ^ 10 :=
      lt_of_lt_of_eq Real.exp_one_lt_d9 (by norm_num)
    have hbase_gt : (1567 / 10 : ℝ) < (6 * (M : ℝ)) / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      have hMr : (71 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM71
      have hcalc : (1567 / 10 : ℝ) * (27182818286 / 10 ^ 10) < 6 * (71 : ℝ) := by norm_num
      have hmul := mul_lt_mul_of_pos_left he_lt (by norm_num : (0 : ℝ) < 1567 / 10)
      linarith
    have hstirl : ((1567 / 10 : ℝ)) ^ M ≤ (6 : ℝ) ^ M * (Nat.factorial M : ℝ) := by
      have h1 : ((6 * (M : ℝ)) / Real.exp 1) ^ M ≤ (6 : ℝ) ^ M * (Nat.factorial M : ℝ) := by
        rw [div_pow, mul_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) M)]
        have hexp_eq : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by
          rw [← Real.exp_natCast_mul, mul_one]
        rw [hexp_eq]
        have hfl := factorial_lower_elem_ork M
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) M]
      exact le_trans (pow_le_pow_left₀ (by norm_num) hbase_gt.le M) h1
    have h3_lt_real : (3 : ℝ) ^ (9 * e₃ + 5) < 32 * ((1567 / 10 : ℝ)) ^ M := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he36
      have hM_k : M = 71 + 2 * k := by omega
      have hbase36 : (3 : ℝ) ^ 329 < 32 * ((1567 / 10 : ℝ)) ^ 71 := by
        have hchunk : (3 : ℝ) ^ 165 * (3 : ℝ) ^ 164 < 32 * ((1567 / 10 : ℝ)) ^ 71 := by norm_num
        rw [← pow_add] at hchunk
        exact hchunk
      have hstep_k : (3 : ℝ) ^ 9 ≤ ((1567 / 10 : ℝ)) ^ 2 := by norm_num
      have hexp_eq : 9 * e₃ + 5 = 329 + 9 * k := by omega
      rw [hexp_eq, hM_k, pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc]
      calc (3 : ℝ) ^ 329 * ((3 : ℝ) ^ 9) ^ k
          < (32 * ((1567 / 10 : ℝ)) ^ 71) * ((3 : ℝ) ^ 9) ^ k :=
            mul_lt_mul_of_pos_right hbase36 (by positivity)
        _ ≤ (32 * ((1567 / 10 : ℝ)) ^ 71) * (((1567 / 10 : ℝ)) ^ 2) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_k k) (by positivity)
    have h2m_r : (32 : ℝ) * (3 : ℝ) ^ e₃ * ((6 : ℝ) ^ M * (Nat.factorial M : ℝ)) <
        (3 : ℝ) ^ (10 * e₃ + 5) := by
      have h5 := h2m_lt
      rw [hα5, show 5 * (2 * e₃ + 1) = 10 * e₃ + 5 by ring, show (2 : ℕ) ^ 5 = 32 by decide] at h5
      have hcast : ((32 * (3 ^ e₃ * (6 ^ M * Nat.factorial M)) : ℕ) : ℝ) <
          ((3 ^ (10 * e₃ + 5) : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at hcast
      linarith
    have hcontra : (3 : ℝ) ^ (10 * e₃ + 5) <
        32 * (3 : ℝ) ^ e₃ * ((6 : ℝ) ^ M * (Nat.factorial M : ℝ)) := by
      calc (3 : ℝ) ^ (10 * e₃ + 5) = (3 : ℝ) ^ e₃ * (3 : ℝ) ^ (9 * e₃ + 5) := by
            rw [← pow_add]; congr 1; omega
        _ < (3 : ℝ) ^ e₃ * (32 * ((1567 / 10 : ℝ)) ^ M) :=
            mul_lt_mul_of_pos_left h3_lt_real (by positivity)
        _ = 32 * (3 : ℝ) ^ e₃ * ((1567 / 10 : ℝ)) ^ M := by ring
        _ ≤ 32 * (3 : ℝ) ^ e₃ * ((6 : ℝ) ^ M * (Nat.factorial M : ℝ)) :=
            mul_le_mul_of_nonneg_left hstirl (by positivity)
    linarith
  exact ⟨hpart1, hpart2⟩

/-- **Block 3 (`V5S-1A` — Zero-`abc` Ochem–Zelinsky Kill of `3 ∈ S_p` for ALL `P.α ≤ 21`)**:
Under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`), NO `1`-restrained Lock B OPN with
`P.α ≤ 21` (i.e. `α ∈ {1, 5, 9, 13, 17, 21}`) has `3 ∈ S_p`. -/
theorem one_restrained_lock_b_three_not_in_Sp_of_ochem_zelinsky
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (hOZ : 23 * 10 ^ 9 ≤ n.factorization 3)
    (P : OddPerfectParams n) (hα21 : P.α ≤ 21) (hm_lt : P.m < P.p ^ P.α) :
    ¬ (P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) := by
  intro hp_dvd
  set e₃ := P.m.factorization 3
  set v := (P.α + 1).factorization 3
  set M := 2 * e₃ - v
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * e₃ := params_fac_n_eq_two_m_ork P h3_ne_p
  have hv_le2 : v ≤ 2 := by
    by_contra hgt
    have h33 : 3 ^ 3 ∣ P.α + 1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : P.α + 1 ≠ 0)).mpr (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < P.α + 1) h33
    omega
  have hM_lb : 2 * e₃ - 2 ≤ M := by omega
  have hbase : 3 ^ 22 ≤ 2 * M := by
    have h322 : 3 ^ 22 = 31381059609 := by norm_num
    omega
  have hm_lb : 3 ^ e₃ * (6 ^ M * Nat.factorial M) ≤ P.m :=
    one_restrained_m_factorial_lower_ork hodd hperf h1r P
  have hp_lt_3pow : P.p < 3 ^ (2 * e₃ + 1) := by
    have hle := Nat.le_of_dvd (sigma_prime_pow_pos_ork Nat.prime_three (2 * e₃)) hp_dvd
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
    omega
  have hm_ub : P.m < 3 ^ (42 * e₃ + 21) := by
    have hα_ne : P.α ≠ 0 := by have := P.hα4; omega
    calc P.m < P.p ^ P.α := hm_lt
      _ < (3 ^ (2 * e₃ + 1)) ^ P.α := Nat.pow_lt_pow_left hp_lt_3pow hα_ne
      _ = 3 ^ ((2 * e₃ + 1) * P.α) := (pow_mul 3 _ _).symm
      _ ≤ 3 ^ (42 * e₃ + 21) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hm_ge : 3 ^ (45 * e₃ - 44) ≤ P.m := by
    calc 3 ^ (45 * e₃ - 44) = 3 ^ e₃ * 3 ^ (22 * (2 * e₃ - 2)) := by
          rw [← pow_add]; congr 1; omega
      _ = 3 ^ e₃ * (3 ^ 22) ^ (2 * e₃ - 2) := by rw [pow_mul]
      _ ≤ 3 ^ e₃ * (2 * M) ^ (2 * e₃ - 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ ≤ 3 ^ e₃ * (2 * M) ^ M :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hM_lb)
      _ ≤ 3 ^ e₃ * (6 ^ M * Nat.factorial M) :=
          Nat.mul_le_mul_left _ (two_mul_pow_le_six_pow_factorial_ork M)
      _ ≤ P.m := hm_lb
  have hlt_pow : 3 ^ (45 * e₃ - 44) < 3 ^ (42 * e₃ + 21) := lt_of_le_of_lt hm_ge hm_ub
  have hle_pow : 3 ^ (42 * e₃ + 21) ≤ 3 ^ (45 * e₃ - 44) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### Block 4 (`L7`, `L10`, `p1_prober 1F`, & `JRB`-Only Lock B Finiteness) -/

private lemma coprime_fac_zero_or_zero_ork {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (q : ℕ) :
    a.factorization q = 0 ∨ b.factorization q = 0 := by
  by_cases hq : q.Prime
  · by_contra h
    push Not at h
    have hqa : q ∣ a := (hq.dvd_iff_one_le_factorization ha).mpr (by omega)
    have hqb : q ∣ b := (hq.dvd_iff_one_le_factorization hb).mpr (by omega)
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqa hqb)
  · left; exact Nat.factorization_eq_zero_of_not_prime a hq

private lemma sqfree_fac_le_one_ork {x : ℕ} (hsf : Squarefree x) (q : ℕ) :
    x.factorization q ≤ 1 := by
  by_cases hq : q.Prime
  · by_contra hgt
    have hd : q ^ 2 ∣ x := (hq.pow_dvd_iff_le_factorization hsf.ne_zero).mpr (by omega)
    exact hq.not_isUnit (hsf q (by simpa only [sq] using hd))
  · rw [Nat.factorization_eq_zero_of_not_prime x hq]; exact Nat.zero_le 1

/-- **Block 4 (`L7` — Unconditional `α = 5` Pairwise-Coprime Splitting & Universal Lock B `v`-Bound)**:
1. At `P.α = 5`: `(P.p + 1) / 2`, `P.p ^ 2 - P.p + 1`, and `(P.p ^ 2 + P.p + 1) / 3` are pairwise
   coprime and coprime to `3`, yielding an exact splitting `3 * s₀ * s₁ * s₂ = P.s`,
   `v₀ * v₁ * v₂ = P.v`, and `Squarefree (P.s * P.v)`;
2. Universally in Lock B (`P.m < P.p ^ P.α`, ALL `α ≥ 1`, including `9 ∣ P.α + 1`):
   `3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3) < 2 * (P.v / 3 ^ (P.v.factorization 3))`. -/
theorem one_restrained_alpha_five_coprime_splitting_and_lock_b_v_lb
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (P : OddPerfectParams n) :
    (P.α = 5 →
      ∃ s₀ s₁ s₂ v₀ v₁ v₂ : ℕ,
        (P.p + 1) / 2 = s₀ * v₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * v₁ ^ 2 ∧
        (P.p ^ 2 + P.p + 1) / 3 = s₂ * v₂ ^ 2 ∧
        3 * s₀ * s₁ * s₂ = P.s ∧ v₀ * v₁ * v₂ = P.v ∧
        Squarefree (P.s * P.v)) ∧
    (P.m < P.p ^ P.α →
      3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3) <
        2 * (P.v / 3 ^ (P.v.factorization 3))) := by
  constructor
  · intro hα5
    obtain ⟨_, _, hp12, hp13, h3s, _, h3v, hsf_v, hcop_sv, hsf_sv, _⟩ :=
      one_restrained_alpha_five_no_preimage_dvd_v n P hodd hperf h1r hα5
    set A₀ : ℕ := (P.p + 1) / 2
    set A₁ : ℕ := P.p ^ 2 - P.p + 1
    set A₂ : ℕ := (P.p ^ 2 + P.p + 1) / 3
    have h2A₀ : 2 * A₀ = P.p + 1 := by dsimp only [A₀]; omega
    have h3_dvd_phi : 3 ∣ P.p ^ 2 + P.p + 1 := (three_dvd_phi3_iff P.p).mpr (by omega)
    have h3A₂ : 3 * A₂ = P.p ^ 2 + P.p + 1 := Nat.mul_div_cancel' h3_dvd_phi
    have hA₀_pos : 0 < A₀ := by omega
    have hA₁_pos : 0 < A₁ := by
      have : P.p ≤ P.p ^ 2 := by nlinarith
      dsimp only [A₁]; omega
    have hA₂_pos : 0 < A₂ := by
      have : 3 ≤ P.p ^ 2 + P.p + 1 := by nlinarith
      omega
    have hσ5 : σ 1 (P.p ^ 5) = 2 * 3 * (A₀ * A₁ * A₂) := by
      have hsum : σ 1 (P.p ^ 5) = 1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 + P.p ^ 5 := by
        rw [sigma_one_prime_pow P.hp_prime 5]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hmul : 2 * 3 * (A₀ * A₁ * A₂) = (2 * A₀) * A₁ * (3 * A₂) := by ring
      rw [hsum, hmul, h2A₀, h3A₂]
      dsimp only [A₁]
      have hle : P.p ≤ P.p ^ 2 := by nlinarith
      zify [hle]
      ring
    set s' : ℕ := P.s / 3
    have h3s' : 3 * s' = P.s := Nat.mul_div_cancel' h3s
    have hs'_pos : 0 < s' := by
      rcases Nat.eq_zero_or_pos s' with h0 | hpos
      · rw [h0, mul_zero] at h3s'; exact absurd h3s'.symm P.hs_pos.ne'
      · exact hpos
    have hprod_eq : A₀ * A₁ * A₂ = s' * P.v ^ 2 := by
      have hσ_eq : 2 * 3 * (A₀ * A₁ * A₂) = 2 * 3 * (s' * P.v ^ 2) := by
        rw [← hσ5, ← hα5, P.hsigma_p, ← h3s']; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 * 3) hσ_eq
    have hcop_01 : Nat.Coprime A₀ A₁ := by
      refine Nat.coprime_of_dvd fun q hq hq0 hq1 ↦ ?_
      have hq_p1 : q ∣ P.p + 1 := h2A₀ ▸ dvd_mul_of_dvd_right hq0 2
      have hle : P.p ≤ P.p ^ 2 := by nlinarith
      have hid : (P.p + 1) * (P.p - 2) + 3 = A₁ := by
        dsimp only [A₁]; zify [(by omega : 2 ≤ P.p), hle]; ring
      have hq3 : q ∣ 3 := by
        have hsub : A₁ - (P.p + 1) * (P.p - 2) = 3 := by omega
        rw [← hsub]; exact Nat.dvd_sub hq1 (dvd_mul_of_dvd_left hq_p1 _)
      have hq_eq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      subst hq_eq3
      omega
    have hcop_02 : Nat.Coprime A₀ A₂ := by
      refine Nat.coprime_of_dvd fun q hq hq0 hq2 ↦ ?_
      have hq_p1 : q ∣ P.p + 1 := h2A₀ ▸ dvd_mul_of_dvd_right hq0 2
      have hq_phi : q ∣ P.p ^ 2 + P.p + 1 := h3A₂ ▸ dvd_mul_of_dvd_right hq2 3
      have hsub : P.p ^ 2 + P.p + 1 - P.p * (P.p + 1) = 1 := by
        have : P.p ^ 2 + P.p + 1 = P.p * (P.p + 1) + 1 := by ring
        omega
      have hq1 : q ∣ 1 := by rw [← hsub]; exact Nat.dvd_sub hq_phi (dvd_mul_of_dvd_right hq_p1 _)
      exact hq.not_dvd_one hq1
    have hcop_12 : Nat.Coprime A₁ A₂ := by
      refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
      have hq_phi : q ∣ P.p ^ 2 + P.p + 1 := h3A₂ ▸ dvd_mul_of_dvd_right hq2 3
      have hle : P.p ≤ P.p ^ 2 := by nlinarith
      have hsub : P.p ^ 2 + P.p + 1 - A₁ = 2 * P.p := by dsimp only [A₁]; omega
      have hq_2p : q ∣ 2 * P.p := by rw [← hsub]; exact Nat.dvd_sub hq_phi hq1
      rcases hq.dvd_mul.mp hq_2p with hq2' | hqp
      · have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2'
        subst hq_eq2
        have hA1_odd : Odd A₁ := by
          obtain ⟨t, ht⟩ : ∃ t, P.p = 2 * t + 1 := ⟨P.p / 2, by omega⟩
          refine ⟨2 * t ^ 2 + t, ?_⟩
          dsimp only [A₁]; zify [hle]; rw [ht]; push_cast; ring
        exact (Nat.not_even_iff_odd.mpr hA1_odd) (even_iff_two_dvd.mpr hq1)
      · have hsub1 : P.p ^ 2 + P.p + 1 - P.p * (P.p + 1) = 1 := by
          have : P.p ^ 2 + P.p + 1 = P.p * (P.p + 1) + 1 := by ring
          omega
        have hq1' : q ∣ 1 := by rw [← hsub1]; exact Nat.dvd_sub hq_phi (dvd_mul_of_dvd_left hqp _)
        exact hq.not_dvd_one hq1'
    have hsf_s' : Squarefree s' := P.hs_squarefree.squarefree_of_dvd ⟨3, by rw [← h3s', mul_comm]⟩
    have hcop_s'v : Nat.Coprime s' P.v := hcop_sv.coprime_dvd_left ⟨3, by rw [← h3s', mul_comm]⟩
    set s₀ : ℕ := Nat.gcd A₀ s'
    set s₁ : ℕ := Nat.gcd A₁ s'
    set s₂ : ℕ := Nat.gcd A₂ s'
    set v₀ : ℕ := Nat.gcd A₀ P.v
    set v₁ : ℕ := Nat.gcd A₁ P.v
    set v₂ : ℕ := Nat.gcd A₂ P.v
    have hs₀_pos : 0 < s₀ := Nat.gcd_pos_of_pos_left s' hA₀_pos
    have hs₁_pos : 0 < s₁ := Nat.gcd_pos_of_pos_left s' hA₁_pos
    have hs₂_pos : 0 < s₂ := Nat.gcd_pos_of_pos_left s' hA₂_pos
    have hv₀_pos : 0 < v₀ := Nat.gcd_pos_of_pos_left P.v hA₀_pos
    have hv₁_pos : 0 < v₁ := Nat.gcd_pos_of_pos_left P.v hA₁_pos
    have hv₂_pos : 0 < v₂ := Nat.gcd_pos_of_pos_left P.v hA₂_pos
    have hfac_eq : ∀ q : ℕ,
        A₀.factorization q + A₁.factorization q + A₂.factorization q =
          s'.factorization q + 2 * P.v.factorization q := by
      intro q
      have h := congrArg (fun x ↦ x.factorization q) hprod_eq
      rw [Nat.factorization_mul (Nat.mul_pos hA₀_pos hA₁_pos).ne' hA₂_pos.ne', add_apply,
        Nat.factorization_mul hA₀_pos.ne' hA₁_pos.ne', add_apply,
        Nat.factorization_mul hs'_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul] at h
      exact h
    have hA₀_eq : A₀ = s₀ * v₀ ^ 2 := by
      refine Nat.eq_of_factorization_eq hA₀_pos.ne' (Nat.mul_pos hs₀_pos (pow_pos hv₀_pos 2)).ne'
        fun q ↦ ?_
      rw [Nat.factorization_mul hs₀_pos.ne' (pow_ne_zero 2 hv₀_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_gcd hA₀_pos.ne' hs'_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₀_pos.ne' P.hv_pos.ne', Finsupp.inf_apply]
      have h01 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₁_pos.ne' hcop_01 q
      have h02 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₂_pos.ne' hcop_02 q
      have hsv := coprime_fac_zero_or_zero_ork hs'_pos.ne' P.hv_pos.ne' hcop_s'v q
      have hs1 := sqfree_fac_le_one_ork hsf_s' q
      have hv1 := sqfree_fac_le_one_ork hsf_v q
      have hsum := hfac_eq q
      omega
    have hA₁_eq : A₁ = s₁ * v₁ ^ 2 := by
      refine Nat.eq_of_factorization_eq hA₁_pos.ne' (Nat.mul_pos hs₁_pos (pow_pos hv₁_pos 2)).ne'
        fun q ↦ ?_
      rw [Nat.factorization_mul hs₁_pos.ne' (pow_ne_zero 2 hv₁_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_gcd hA₁_pos.ne' hs'_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₁_pos.ne' P.hv_pos.ne', Finsupp.inf_apply]
      have h01 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₁_pos.ne' hcop_01 q
      have h12 := coprime_fac_zero_or_zero_ork hA₁_pos.ne' hA₂_pos.ne' hcop_12 q
      have hsv := coprime_fac_zero_or_zero_ork hs'_pos.ne' P.hv_pos.ne' hcop_s'v q
      have hs1 := sqfree_fac_le_one_ork hsf_s' q
      have hv1 := sqfree_fac_le_one_ork hsf_v q
      have hsum := hfac_eq q
      omega
    have hA₂_eq : A₂ = s₂ * v₂ ^ 2 := by
      refine Nat.eq_of_factorization_eq hA₂_pos.ne' (Nat.mul_pos hs₂_pos (pow_pos hv₂_pos 2)).ne'
        fun q ↦ ?_
      rw [Nat.factorization_mul hs₂_pos.ne' (pow_ne_zero 2 hv₂_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_gcd hA₂_pos.ne' hs'_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₂_pos.ne' P.hv_pos.ne', Finsupp.inf_apply]
      have h02 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₂_pos.ne' hcop_02 q
      have h12 := coprime_fac_zero_or_zero_ork hA₁_pos.ne' hA₂_pos.ne' hcop_12 q
      have hsv := coprime_fac_zero_or_zero_ork hs'_pos.ne' P.hv_pos.ne' hcop_s'v q
      have hs1 := sqfree_fac_le_one_ork hsf_s' q
      have hv1 := sqfree_fac_le_one_ork hsf_v q
      have hsum := hfac_eq q
      omega
    have hs_prod : s₀ * s₁ * s₂ = s' := by
      refine Nat.eq_of_factorization_eq (Nat.mul_pos (Nat.mul_pos hs₀_pos hs₁_pos) hs₂_pos).ne'
        hs'_pos.ne' fun q ↦ ?_
      rw [Nat.factorization_mul (Nat.mul_pos hs₀_pos hs₁_pos).ne' hs₂_pos.ne', add_apply,
        Nat.factorization_mul hs₀_pos.ne' hs₁_pos.ne', add_apply,
        Nat.factorization_gcd hA₀_pos.ne' hs'_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₁_pos.ne' hs'_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₂_pos.ne' hs'_pos.ne', Finsupp.inf_apply]
      have h01 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₁_pos.ne' hcop_01 q
      have h02 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₂_pos.ne' hcop_02 q
      have h12 := coprime_fac_zero_or_zero_ork hA₁_pos.ne' hA₂_pos.ne' hcop_12 q
      have hsv := coprime_fac_zero_or_zero_ork hs'_pos.ne' P.hv_pos.ne' hcop_s'v q
      have hs1 := sqfree_fac_le_one_ork hsf_s' q
      have hv1 := sqfree_fac_le_one_ork hsf_v q
      have hsum := hfac_eq q
      omega
    have hv_prod : v₀ * v₁ * v₂ = P.v := by
      refine Nat.eq_of_factorization_eq (Nat.mul_pos (Nat.mul_pos hv₀_pos hv₁_pos) hv₂_pos).ne'
        P.hv_pos.ne' fun q ↦ ?_
      rw [Nat.factorization_mul (Nat.mul_pos hv₀_pos hv₁_pos).ne' hv₂_pos.ne', add_apply,
        Nat.factorization_mul hv₀_pos.ne' hv₁_pos.ne', add_apply,
        Nat.factorization_gcd hA₀_pos.ne' P.hv_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₁_pos.ne' P.hv_pos.ne', Finsupp.inf_apply,
        Nat.factorization_gcd hA₂_pos.ne' P.hv_pos.ne', Finsupp.inf_apply]
      have h01 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₁_pos.ne' hcop_01 q
      have h02 := coprime_fac_zero_or_zero_ork hA₀_pos.ne' hA₂_pos.ne' hcop_02 q
      have h12 := coprime_fac_zero_or_zero_ork hA₁_pos.ne' hA₂_pos.ne' hcop_12 q
      have hsv := coprime_fac_zero_or_zero_ork hs'_pos.ne' P.hv_pos.ne' hcop_s'v q
      have hs1 := sqfree_fac_le_one_ork hsf_s' q
      have hv1 := sqfree_fac_le_one_ork hsf_v q
      have hsum := hfac_eq q
      omega
    refine ⟨s₀, s₁, s₂, v₀, v₁, v₂, hA₀_eq, hA₁_eq, hA₂_eq, ?_, hv_prod, hsf_sv⟩
    calc 3 * s₀ * s₁ * s₂ = 3 * (s₀ * s₁ * s₂) := by ring
      _ = 3 * s' := by rw [hs_prod]
      _ = P.s := h3s'
  · intro hm_lt
    obtain ⟨_, _, _, _, _, hv3_σp, _, _, _, _, _⟩ :=
      one_restrained_three_structure_all_alpha n P hodd hperf h1r
    have hv3_σp_sv : (σ 1 (P.p ^ P.α)).factorization 3 =
        P.s.factorization 3 + 2 * P.v.factorization 3 := by
      rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide : 2 ≠ 0) P.hs_pos.ne')
        (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_mul (by decide : 2 ≠ 0) P.hs_pos.ne', add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hv3_m : P.m.factorization 3 =
        P.s.factorization 3 + P.u.factorization 3 + P.v.factorization 3 := by
      change (P.s * P.u * P.v).factorization 3 = _
      rw [Nat.factorization_mul (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne', add_apply,
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne', add_apply]
    have h3v_dvd : 3 ^ P.v.factorization 3 ∣ P.v :=
      (Nat.prime_three.pow_dvd_iff_le_factorization P.hv_pos.ne').mpr le_rfl
    have h3v_eq : 3 ^ P.v.factorization 3 * (P.v / 3 ^ P.v.factorization 3) = P.v :=
      Nat.mul_div_cancel' h3v_dvd
    have hv_quot_pos : 0 < P.v / 3 ^ P.v.factorization 3 :=
      Nat.div_pos (Nat.le_of_dvd P.hv_pos h3v_dvd) (pow_pos (by decide) _)
    by_cases hle : P.m.factorization 3 ≤ (P.α + 1).factorization 3
    · have h0 : P.m.factorization 3 - (P.α + 1).factorization 3 = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, pow_zero]
      omega
    · have hu_lt_2v : P.u < 2 * P.v := by
        have hα1 : 1 ≤ P.α := by have := P.hα4; omega
        have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
          rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
          have hpos : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
            Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr hα1⟩
          omega
        rw [P.hsigma_p] at hσ_gt
        have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
          calc (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
            _ < P.p ^ P.α := hm_lt
            _ < 2 * P.s * P.v ^ 2 := hσ_gt
            _ = (P.s * P.v) * (2 * P.v) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hexp : P.m.factorization 3 - (P.α + 1).factorization 3 + P.v.factorization 3 =
          P.u.factorization 3 := by omega
      have h3u_le : 3 ^ P.u.factorization 3 ≤ P.u :=
        Nat.le_of_dvd P.hu_pos
          ((Nat.prime_three.pow_dvd_iff_le_factorization P.hu_pos.ne').mpr le_rfl)
      have hmul_lt : 3 ^ P.v.factorization 3 * 3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3) <
          3 ^ P.v.factorization 3 * (2 * (P.v / 3 ^ P.v.factorization 3)) := by
        calc 3 ^ P.v.factorization 3 * 3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3)
            = 3 ^ (P.m.factorization 3 - (P.α + 1).factorization 3 + P.v.factorization 3) := by
                rw [← pow_add, add_comm]
          _ = 3 ^ P.u.factorization 3 := by rw [hexp]
          _ ≤ P.u := h3u_le
          _ < 2 * P.v := hu_lt_2v
          _ = 3 ^ P.v.factorization 3 * (2 * (P.v / 3 ^ P.v.factorization 3)) := by
                conv_lhs => rw [← h3v_eq]
                ring
      exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Block 4 (`L10` & `p1_prober 1F` — Explicit `(v₃, α)` Nielsen Bound & OZ `21 ≤ omega n`)**:
1. Unconditionally for ALL `1`-restrained OPNs with `n.factorization 3 ≤ V` and `P.α ≤ A`:
   `omega n ≤ (4 * V + 4 * A + 5) / 3` and `n < 2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3))`;
2. Under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`), EVERY `1`-restrained OPN (ALL `α ≥ 1`,
   including `9 ∣ α + 1`!) satisfies `21 ≤ omega n`. -/
theorem one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21 :
    (∀ V A n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
      ∀ P : OddPerfectParams n, n.factorization 3 ≤ V → P.α ≤ A →
        omega n ≤ (4 * V + 4 * A + 5) / 3 ∧ n < 2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3))) ∧
    (∀ n : ℕ, Odd n → Nat.Perfect n → IsOneRestrained n →
      23 * 10 ^ 9 ≤ n.factorization 3 → 21 ≤ omega n) := by
  constructor
  · intro V A n hodd hperf h1r P hv3_le hα_le
    have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
    have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 :=
      params_fac_n_eq_two_m_ork P h3_ne_p
    have hpinch := (one_restrained_omega_pinch_unconditional n P hodd hperf h1r).1
    have hω_le : omega n ≤ (4 * V + 4 * A + 5) / 3 := by omega
    have hnielsen := nielsen_upper_bound n hodd hperf
    have hpow : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hω_le)
    exact ⟨hω_le, lt_of_lt_of_le hnielsen hpow⟩
  · intro n hodd hperf h1r hOZ
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    have hn_gt : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) :=
      ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hOZ).1
    by_contra hlt21
    have hω20 : omega n ≤ 20 := by omega
    set E : ℕ := 4 ^ 20
    set K : ℕ := 503 * 10 ^ 9
    have hn_lt : n < 2 ^ E :=
      lt_of_lt_of_le (nielsen_upper_bound n hodd hperf)
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hω20))
    have hn_lt_r : (n : ℝ) < (2 : ℝ) ^ E := by
      have hcast := (Nat.cast_lt (α := ℝ)).mpr hn_lt
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h2_le_10 : (2 : ℝ) ^ E ≤ (10 : ℝ) ^ K := by
      have hexp : E ≤ 3 * K := by dsimp only [E, K]; decide
      calc (2 : ℝ) ^ E
          ≤ (2 : ℝ) ^ (3 * K) := pow_le_pow_right₀ (by norm_num) hexp
        _ = ((2 : ℝ) ^ 3) ^ K := pow_mul 2 3 K
        _ ≤ (10 : ℝ) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
    change (10 : ℝ) ^ K < (n : ℝ) at hn_gt
    exact not_lt_of_ge h2_le_10 (lt_trans hn_gt hn_lt_r)

/-- **100% Unconditional Fixed-`α` Finiteness of `1`-Restrained Lock B OPNs with `3 ∈ S_p`**
(ZERO `abc`, ZERO `JRB`, ZERO `Poly`!): combines Block 3's `e₃ < 3 ^ (3 * A + 2)` with `L10`. -/
theorem one_restrained_lock_b_three_in_Sp_fixed_alpha_finite_unconditional (A : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
      ∃ P : OddPerfectParams n, P.α = A ∧ P.m < P.p ^ P.α ∧
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))}.Finite := by
  set V : ℕ := 2 * 3 ^ (3 * A + 2)
  refine (Set.finite_Iio (2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3)))).subset ?_
  rintro n ⟨hodd, hperf, h1r, P, hαA, hm_lt, hp_dvd⟩
  have he₃_lt := (one_restrained_lock_b_three_in_Sp_e3_bound_unconditional hodd hperf h1r P hm_lt
    hp_dvd).1
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 :=
    params_fac_n_eq_two_m_ork P h3_ne_p
  have hv3_le : n.factorization 3 ≤ V := by rw [hv3_eq, hαA] at *; omega
  exact (one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21.1 V A n hodd hperf h1r P
    hv3_le (by omega)).2

/-- **Block 4 (`JRB`-Only Fixed-`α` Finiteness of `1`-Restrained Lock B, ZERO `abc`, ZERO OZ)**:
For EVERY `A : ℕ`, under `JointRadicalBoundStmt` alone, there exist `Rmax`, a fixed finite family
of nonzero polynomials `Poly r : MvPolynomial (Fin (r + 1)) ℚ` (`1 ≤ r ≤ Rmax`), and an explicit
bound `B : ℕ` such that ALL `1`-restrained Lock B OPNs (`P.α = A ∧ P.m < P.p ^ P.α`) off
`Poly r = 0` satisfy `n < B` (and therefore form a finite set).
(Note: the `Poly r = 0` disjunct is mathematically necessary for `3 ∉ S_p` under
`JointRadicalBoundStmt`, matching `OneRestrainedCompleteAttack.one_restrained_alpha_one_P1_subpoly_of_jrb`.) -/
theorem one_restrained_lock_b_fixed_alpha_finite_of_jrb
    (hJRB : JointRadicalBoundStmt) (A : ℕ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧
        ∃ P : OddPerfectParams n, P.α = A ∧ P.m < P.p ^ P.α ∧
          ¬ (∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0)}.Finite ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n →
        ∀ (P : OddPerfectParams n), P.α = A → P.m < P.p ^ P.α →
          n < B ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  by_cases hA5 : 5 ≤ A
  · set δ : ℝ := 1 / (7 * (A : ℝ))
    have hδ_pos : 0 < δ := by
      have : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    obtain ⟨Rmax, Poly, C₁, hPoly_ne, hC₁_pos, hJ_all⟩ :=
      opn_v_and_m_largest_prime_subpoly_of_joint_radical hJRB δ hδ_pos
    set V : ℕ := 2 * 3 ^ (3 * A + 2)
    set B₁ : ℕ := 2 ^ (4 ^ ((4 * V + 4 * A + 5) / 3))
    set B₂ : ℕ := Nat.ceil ((2 * C₁ ^ 2) ^ (21 * A)) + 1
    set B : ℕ := max B₁ B₂
    have hmain : ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n →
        ∀ (P : OddPerfectParams n), P.α = A → P.m < P.p ^ P.α →
          n < B ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0 := by
      intro n hodd hperf h1r P hαA hm_lt
      by_cases h3Sp : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))
      · left
        have he₃_lt := (one_restrained_lock_b_three_in_Sp_e3_bound_unconditional hodd hperf h1r P
          hm_lt h3Sp).1
        have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
        have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 :=
          params_fac_n_eq_two_m_ork P h3_ne_p
        have hv3_le : n.factorization 3 ≤ V := by rw [hv3_eq, hαA] at *; omega
        have hn_lt1 : n < B₁ :=
          (one_restrained_bounded_v3_alpha_explicit_nielsen_and_oz_omega_21.1 V A n hodd hperf h1r
            P hv3_le (by omega)).2
        exact lt_of_lt_of_le hn_lt1 (le_max_left B₁ B₂)
      · rcases hJ_all n hodd hperf P with ⟨_, hm_sub⟩ | hpoly
        · left
          have hm_pos := m_pos_ork P
          have hσm_prod :
              σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
            have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
            rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
            refine Finset.prod_congr rfl fun q _ ↦ ?_
            rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
          have hp_dvd_prod :
              P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
            rw [← hσm_prod, P.hsigma_m]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _) _
          have hex_q : ∃ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
            classical
            revert hp_dvd_prod
            induction P.m.primeFactors using Finset.induction_on with
            | empty =>
              intro hd; rw [Finset.prod_empty] at hd; exact absurd hd P.hp_prime.not_dvd_one
            | insert a s ha ih =>
              intro hd
              rw [Finset.prod_insert ha] at hd
              rcases P.hp_prime.dvd_mul.mp hd with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a s, h1⟩
              · obtain ⟨q, hqs, hqd⟩ := ih h2
                exact ⟨q, Finset.mem_insert_of_mem hqs, hqd⟩
          obtain ⟨q, hq_m, hp_dvd_q⟩ := hex_q
          have hq_ne3 : q ≠ 3 := fun h3 ↦ h3Sp (h3 ▸ hp_dvd_q)
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
          have h34 : 3 ^ 4 ∣ n := one_restrained_q0_eq_three n hperf hodd h1r
          obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1r h34
          have hq_n : q ∈ n.primeFactors := by
            rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hq_m
          have hq_ne_p : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq_m)
          have hfq_m : P.m.factorization q = 1 := by
            have := hrest_eq2 q hq_n hq_ne_p hq_ne3
            have := params_fac_n_eq_two_m_ork P hq_ne_p
            omega
          have hp_lt_2q2 : P.p < 2 * q ^ 2 := by
            rw [hfq_m, mul_one, sigma_prime_sq_eq_ork hq_pr] at hp_dvd_q
            have hle := Nat.le_of_dvd (by positivity) hp_dvd_q
            have hq2 : 2 ≤ q := hq_pr.two_le
            nlinarith
          have hq_r : (q : ℝ) ≤ C₁ * (n : ℝ) ^ δ := hm_sub q hq_m
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
          have hp_r : (P.p : ℝ) < 2 * C₁ ^ 2 * (n : ℝ) ^ (2 * δ) := by
            have h1 : (P.p : ℝ) < 2 * (q : ℝ) ^ 2 := by exact_mod_cast hp_lt_2q2
            have h2 : (q : ℝ) ^ 2 ≤ C₁ ^ 2 * (n : ℝ) ^ (2 * δ) := by
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_r 2
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le] at hsq
              simpa only [Nat.cast_ofNat, mul_comm δ 2] using hsq
            linarith
          have hn_lt_p3A : (n : ℝ) < (P.p : ℝ) ^ (3 * A) := by
            have hnat : n < P.p ^ (3 * A) := by
              rw [hαA] at hm_lt
              calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
                _ = P.p ^ A * P.m ^ 2 := by rw [hαA]
                _ < P.p ^ A * (P.p ^ A) ^ 2 :=
                    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
                      (pow_pos P.hp_prime.pos A)
                _ = P.p ^ (3 * A) := by rw [← pow_mul, ← pow_add]; congr 1; ring
            exact_mod_cast hnat
          have hn_pow_lt : (n : ℝ) < (2 * C₁ ^ 2) ^ (3 * A) * (n : ℝ) ^ (6 / 7 : ℝ) := by
            have hpow := pow_lt_pow_left₀ hp_r (Nat.cast_nonneg P.p) (by omega : 3 * A ≠ 0)
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * δ)) (3 * A),
              ← Real.rpow_mul hn_pos.le] at hpow
            have hexp : 2 * δ * ((3 * A : ℕ) : ℝ) = 6 / 7 := by
              have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              dsimp only [δ]; push_cast; field_simp [hA_ne]; ring
            rw [hexp] at hpow
            exact lt_trans hn_lt_p3A hpow
          have hn17 : (n : ℝ) ^ (1 / 7 : ℝ) < (2 * C₁ ^ 2) ^ (3 * A) := by
            have hsplit : (n : ℝ) = (n : ℝ) ^ (1 / 7 : ℝ) * (n : ℝ) ^ (6 / 7 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            conv_lhs at hn_pow_lt => rw [hsplit]
            exact lt_of_mul_lt_mul_right hn_pow_lt (Real.rpow_pos_of_pos hn_pos _).le
          have hn_lt_r : (n : ℝ) < (2 * C₁ ^ 2) ^ (21 * A) := by
            have h7 := pow_lt_pow_left₀ hn17 (by positivity) (by decide : 7 ≠ 0)
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 7 : ℝ)) 7, ← Real.rpow_mul hn_pos.le,
              ← pow_mul] at h7
            have h17 : (1 / 7 : ℝ) * ((7 : ℕ) : ℝ) = 1 := by norm_num
            rw [h17, Real.rpow_one, show 3 * A * 7 = 21 * A by ring] at h7
            exact h7
          have hn_lt2 : n < B₂ := by
            have hle_ceil : (n : ℝ) < (B₂ : ℝ) := by
              have h1 := Nat.le_ceil ((2 * C₁ ^ 2) ^ (21 * A))
              dsimp only [B₂]; push_cast; linarith
            exact_mod_cast hle_ceil
          exact lt_of_lt_of_le hn_lt2 (le_max_right B₁ B₂)
        · exact Or.inr hpoly
    refine ⟨Rmax, Poly, B, hPoly_ne, ?_, hmain⟩
    refine (Set.finite_Iio B).subset ?_
    rintro n ⟨hodd, hperf, h1r, P, hαA, hm_lt, hno⟩
    exact (hmain n hodd hperf h1r P hαA hm_lt).resolve_right hno
  · refine ⟨1, fun _ ↦ 1, 1, fun _ _ _ ↦ one_ne_zero, ?_, ?_⟩
    · refine (Set.finite_Iio 1).subset ?_
      rintro n ⟨hodd, hperf, h1r, P, hαA, hm_lt, _⟩
      exfalso
      have hα4 := P.hα4
      have hα1 : P.α = 1 := by omega
      exact one_restrained_dris_narrow_band_impossible_unconditional hodd hperf h1r P hα1
        (by simpa only [hα1, pow_one] using hm_lt)
    · intro n hodd hperf h1r P hαA hm_lt
      exfalso
      have hα4 := P.hα4
      have hα1 : P.α = 1 := by omega
      exact one_restrained_dris_narrow_band_impossible_unconditional hodd hperf h1r P hα1
        (by simpa only [hα1, pow_one] using hm_lt)

/-! ### Block 5 (`L8` & Repaired `V5S-1B`) — Ochem–Zelinsky + `EffectiveABC` Impossibilities -/

private lemma false_of_ten_pow_lt_of_lt_pow_ork {x K : ℝ} {k e m : ℕ}
    (hK0 : 0 ≤ K) (hgt : (10 : ℝ) ^ k < x) (hlt : x < K ^ e)
    (hKm : K ≤ (10 : ℝ) ^ m) (hexp : e * m ≤ k) : False := by
  have h1 : K ^ e ≤ (10 : ℝ) ^ k := by
    calc K ^ e ≤ ((10 : ℝ) ^ m) ^ e := pow_le_pow_left₀ hK0 hKm e
      _ = (10 : ℝ) ^ (m * e) := (pow_mul (10 : ℝ) m e).symm
      _ = (10 : ℝ) ^ (e * m) := by rw [mul_comm]
      _ ≤ (10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hexp
  exact not_lt_of_ge h1 (lt_trans hgt hlt)

private lemma sigma_pp_lt_two_mul_pow_ork {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : (q - 1) * σ 1 (q ^ k) < (q - 1) * (2 * q ^ k) := by
    calc (q - 1) * σ 1 (q ^ k) < q ^ (k + 1) := by omega
      _ = q * q ^ k := pow_succ' q k
      _ ≤ (2 * (q - 1)) * q ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma three_pow_sub_three_gt_cube_ork {p : ℕ} (hp13 : 13 ≤ p) :
    p ^ 3 < 3 ^ (p - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp13
  clear hp13
  induction k with
  | zero => decide
  | succ k ih =>
    have hsub : 13 + (k + 1) - 3 = (13 + k - 3) + 1 := by omega
    rw [hsub, pow_succ]
    have hstep : (13 + (k + 1)) ^ 3 ≤ (13 + k) ^ 3 * 3 := by
      have hx : 13 ≤ 13 + k := by omega
      have h2 : 13 * (13 + k) ≤ (13 + k) ^ 2 := by nlinarith
      have h3 : 13 * (13 + k) ^ 2 ≤ (13 + k) ^ 3 := by nlinarith
      nlinarith
    exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_right ih (by decide))

private lemma fac_div_radical_eq_pred_ork {x : ℕ} (hx : x ≠ 0) (q : ℕ) :
    (x / radical x).factorization q = x.factorization q - 1 := by
  have hrad := radical_dvd_self hx
  have hmul : radical x * (x / radical x) = x := Nat.mul_div_cancel' hrad.1
  have hq_ne : x / radical x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hx hmul.symm
  have hsum : (radical x).factorization q + (x / radical x).factorization q = x.factorization q := by
    rw [← add_apply, ← Nat.factorization_mul hrad.2.ne' hq_ne, hmul]
  have hrad_f : (radical x).factorization q = if q ∈ x.primeFactors then 1 else 0 := by
    unfold radical
    rw [Nat.factorization_prod_apply (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
    have hcongr : ∑ r ∈ x.primeFactors, r.factorization q =
        ∑ r ∈ x.primeFactors, (if q = r then 1 else 0) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
    rw [hcongr, Finset.sum_ite_eq]
  rw [hrad_f] at hsum
  by_cases hmem : q ∈ x.primeFactors
  · simp only [hmem, ↓reduceIte] at hsum; omega
  · simp only [hmem, ↓reduceIte, zero_add] at hsum
    have hx0 : x.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hmem
    omega

private lemma surplus_preimage_p_cube_lt_two_vsq_sq_ork
    {a b R S n q : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hq : q ∈ eulerPreimages P) (hr3 : 3 ≤ eulerPreimageOrderQuot P q) :
    P.p ^ 3 < 2 * (4 * eulerVsq P) ^ 2 := by
  have hm_pos := m_pos_ork P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q := by
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    exact odd_of_dvd_odd_ork hodd hq_n
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, rfl⟩; omega
  have hq_pow_le_km : q ^ (P.m.factorization q - 1) ≤ P.m / radical P.m := by
    refine Nat.le_of_dvd hkm_pos ?_
    rw [hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne', fac_div_radical_eq_pred_ork hm_pos.ne' q]
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have h2km_lt : 2 * (P.m / radical P.m) < 4 * eulerVsq P :=
    (radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt
  have hdecomp := eulerPreimage_order_lte_decomposition hodd P hq
  dsimp only at hdecomp
  obtain ⟨hd1, hd_odd, _, _, _, hdr_eq, _, hv_eq_ab, _, htypeII⟩ := hdecomp
  have hv_ge1 : 1 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p := by
    have hσ_pos := sigma_prime_pow_pos_ork hq_pr (2 * P.m.factorization q)
    exact (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hq).2
  rcases Nat.eq_zero_or_pos (eulerPreimageLiftVal P q) with hb0 | hb_pos
  · have hd_ne1 : eulerPreimageOrder P q ≠ 1 := by
      intro hd1_eq
      have ha0 : eulerPreimageBaseVal P q = 0 := by
        unfold eulerPreimageBaseVal
        rw [hd1_eq]
        simp only [Nat.sub_self, pow_zero, sigma_one_apply, Nat.divisors_one,
          Finset.sum_singleton, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply]
      omega
    have hd3 : 3 ≤ eulerPreimageOrder P q := by rcases hd_odd with ⟨t, ht⟩; omega
    have ha1 : 1 ≤ eulerPreimageBaseVal P q := (htypeII hd_ne1).2.1
    have hσd_pos := sigma_prime_pow_pos_ork hq_pr (eulerPreimageOrder P q - 1)
    have hp_dvd_σd : P.p ∣ σ 1 (q ^ (eulerPreimageOrder P q - 1)) :=
      (P.hp_prime.dvd_iff_one_le_factorization hσd_pos.ne').mpr ha1
    have hp_lt_2qd : P.p < 2 * q ^ (eulerPreimageOrder P q - 1) :=
      lt_of_le_of_lt (Nat.le_of_dvd hσd_pos hp_dvd_σd)
        (sigma_pp_lt_two_mul_pow_ork hq_pr (eulerPreimageOrder P q - 1))
    have hexp_le : 3 * (eulerPreimageOrder P q - 1) ≤ 2 * (P.m.factorization q - 1) := by
      have hmul_ge : 3 * eulerPreimageOrder P q ≤
          eulerPreimageOrder P q * eulerPreimageOrderQuot P q := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hr3
      omega
    calc P.p ^ 3 < (2 * q ^ (eulerPreimageOrder P q - 1)) ^ 3 :=
          Nat.pow_lt_pow_left hp_lt_2qd (by decide)
      _ = 8 * q ^ (3 * (eulerPreimageOrder P q - 1)) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 8 * q ^ (2 * (P.m.factorization q - 1)) :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hq_pr.pos hexp_le)
      _ = 2 * (2 * q ^ (P.m.factorization q - 1)) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 2 * (2 * (P.m / radical P.m)) ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hq_pow_le_km) 2)
      _ < 2 * (4 * eulerVsq P) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h2km_lt (by decide)) (by decide)
  · have hr_pos : 0 < eulerPreimageOrderQuot P q := by omega
    have hp_dvd_r : P.p ∣ eulerPreimageOrderQuot P q :=
      (P.hp_prime.dvd_iff_one_le_factorization hr_pos.ne').mpr hb_pos
    have hp_le_2e1 : P.p ≤ 2 * P.m.factorization q + 1 :=
      Nat.le_of_dvd (by omega)
        (dvd_trans hp_dvd_r ⟨eulerPreimageOrder P q, by rw [← hdr_eq, mul_comm]⟩)
    have hexp_le : P.p - 3 ≤ 2 * (P.m.factorization q - 1) := by have := hB.hp13; omega
    have hkm_lt_4V : P.m / radical P.m < 4 * eulerVsq P := by omega
    calc P.p ^ 3 < 3 ^ (P.p - 3) := three_pow_sub_three_gt_cube_ork hB.hp13
      _ ≤ q ^ (P.p - 3) := Nat.pow_le_pow_left hq3 _
      _ ≤ q ^ (2 * (P.m.factorization q - 1)) := Nat.pow_le_pow_right hq_pr.pos hexp_le
      _ = (q ^ (P.m.factorization q - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (P.m / radical P.m) ^ 2 := Nat.pow_le_pow_left hq_pow_le_km 2
      _ < (4 * eulerVsq P) ^ 2 := Nat.pow_lt_pow_left hkm_lt_4V (by decide)
      _ ≤ 2 * (4 * eulerVsq P) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)

private lemma surplus_preimage_oz_false_of_N_ork
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n q : ℕ} {P : OddPerfectParams n}
    (hodd : Odd n) (hB : ResLockBAlpha5 a b R S n P)
    (hn_gt : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ))
    (hq : q ∈ eulerPreimages P) (hr3 : 3 ≤ eulerPreimageOrderQuot P q)
    (N kK : ℕ) (hN12 : 12 ≤ N) (hK_le : K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK)
    (hexp : 5 * (N + 1) + 30 * N * kK ≤ (N - 11) * (503 * 10 ^ 9)) : False := by
  have hp3_lt := surplus_preimage_p_cube_lt_two_vsq_sq_ork hodd hB hq hr3
  have hvN : ((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1) <
      K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + 7) := by
    have h := euler_eq_v_sq_upper_of_effective_abc K hABC P N (by omega)
    rw [hB.hα5] at h
    exact h
  have hK_pos : 0 < K (1 / (N : ℝ)) :=
    (hABC (1 / (N : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))).1
  have hp3_r : (P.p : ℝ) ^ 3 < 2 * ((4 * eulerVsq P : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp3_lt
  have hp_bd : (P.p : ℝ) ^ (N - 11) < (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) := by
    have hcomb : (P.p : ℝ) ^ (3 * (N + 1)) <
        (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * N + 14) := by
      calc (P.p : ℝ) ^ (3 * (N + 1))
          = ((P.p : ℝ) ^ 3) ^ (N + 1) := by rw [← pow_mul]
        _ < (2 * ((4 * eulerVsq P : ℕ) : ℝ) ^ 2) ^ (N + 1) :=
            pow_lt_pow_left₀ hp3_r (by positivity) (Nat.succ_ne_zero N)
        _ = (2 : ℝ) ^ (N + 1) * (((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (N + 1)]
        _ < (2 : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + 7)) ^ 2 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hvN (by positivity) (by decide : 2 ≠ 0))
              (by positivity)
        _ = (2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N) * (P.p : ℝ) ^ (2 * N + 14) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]; congr 2; ring; ring
    have hsp : (P.p : ℝ) ^ (3 * (N + 1)) = (P.p : ℝ) ^ (N - 11) * (P.p : ℝ) ^ (2 * N + 14) := by
      rw [← pow_add]; congr 1; omega
    rw [hsp] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hnat : n < P.p ^ 15 := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hB.hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hB.hm_lt (by decide))
              (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hnat
  set L : ℕ := 503 * 10 ^ 9
  have hn_lt : (n : ℝ) ^ (N - 11) < (10 : ℝ) ^ ((N - 11) * L) := by
    have h2_le : (2 : ℝ) ^ (15 * (N + 1)) ≤ (10 : ℝ) ^ (5 * (N + 1)) := by
      calc (2 : ℝ) ^ (15 * (N + 1)) = ((2 : ℝ) ^ 3) ^ (5 * (N + 1)) := by
            rw [← pow_mul]; congr 1; ring
        _ ≤ (10 : ℝ) ^ (5 * (N + 1)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hK_pow : K (1 / (N : ℝ)) ^ (30 * N) ≤ (10 : ℝ) ^ (30 * N * kK) := by
      calc K (1 / (N : ℝ)) ^ (30 * N) ≤ ((10 : ℝ) ^ kK) ^ (30 * N) :=
            pow_le_pow_left₀ hK_pos.le hK_le _
        _ = (10 : ℝ) ^ (30 * N * kK) := by rw [← pow_mul, mul_comm]
    calc (n : ℝ) ^ (N - 11)
        < ((P.p : ℝ) ^ 15) ^ (N - 11) := pow_lt_pow_left₀ hn15 (by positivity) (by omega)
      _ = ((P.p : ℝ) ^ (N - 11)) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < ((2 : ℝ) ^ (N + 1) * K (1 / (N : ℝ)) ^ (2 * N)) ^ 15 :=
          pow_lt_pow_left₀ hp_bd (by positivity) (by decide)
      _ = (2 : ℝ) ^ (15 * (N + 1)) * K (1 / (N : ℝ)) ^ (30 * N) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring
      _ ≤ (10 : ℝ) ^ (5 * (N + 1)) * (10 : ℝ) ^ (30 * N * kK) :=
          mul_le_mul h2_le hK_pow (by positivity) (by positivity)
      _ = (10 : ℝ) ^ (5 * (N + 1) + 30 * N * kK) := (pow_add _ _ _).symm
      _ ≤ (10 : ℝ) ^ ((N - 11) * L) := pow_le_pow_right₀ (by norm_num) hexp
  have hn_gt_pow : (10 : ℝ) ^ ((N - 11) * L) < (n : ℝ) ^ (N - 11) := by
    calc (10 : ℝ) ^ ((N - 11) * L) = ((10 : ℝ) ^ L) ^ (N - 11) := by rw [← pow_mul, mul_comm]
      _ < (n : ℝ) ^ (N - 11) := pow_lt_pow_left₀ hn_gt (by positivity) (by omega)
  exact lt_asymm hn_lt hn_gt_pow

private lemma card4_v1_e1_dvd_u_n_lt_K75_ork
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n q : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlpha5 a b R S n P) (hcard4 : (eulerPreimages P).card = 4)
    (hq : q ∈ eulerPreimages P)
    (hvq1 : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1)
    (hqu : q ∣ P.u) (heq1 : P.m.factorization q = 1) :
    (n : ℝ) < K (1 / 96) ^ 75 := by
  have hK1 : 1 < K (1 / 96) := by
    have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
    norm_num at h7; linarith
  have hm_pos := m_pos_ork P
  have hm_lt : P.m < P.p ^ P.α := by simpa only [hB.hα5] using hB.hm_lt
  have hsum5 : ∑ r ∈ eulerPreimages P,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p = 5 := by
    have h := (eulerPreimages_sum_factorization_and_card_bounds P).1
    rwa [hB.hα5] at h
  have hex_q1 : ∃ q₁ ∈ eulerPreimages P,
      (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 := by
    by_contra hno
    push Not at hno
    have hle1 : ∀ r ∈ eulerPreimages P,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p ≤ 1 := fun r hr ↦ by
      have := hB.hcandA_val r hr; have := hno r hr; omega
    have hsum_le : ∑ r ∈ eulerPreimages P,
        (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p ≤ 4 := by
      calc ∑ r ∈ eulerPreimages P, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p
          ≤ ∑ _r ∈ eulerPreimages P, 1 := Finset.sum_le_sum hle1
        _ = (eulerPreimages P).card := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ = 4 := hcard4
    omega
  obtain ⟨q₁, hq₁, hv₁2⟩ := hex_q1
  rcases resLockBAlpha5_v2_preimage_dvd_u_or_n_lt K hABC hB hq₁ hv₁2 with hq₁_u | hlt68
  · have hq_ne : q ≠ q₁ := fun heq ↦ by rw [heq] at hvq1; omega
    have hq₁m : q₁ ∈ P.m.primeFactors := (Finset.mem_filter.mp hq₁).1
    have hq₁_pr : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁m
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he₁_ge1 : 1 ≤ P.m.factorization q₁ :=
      (hq₁_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₁m)
    have he₁_le2 : P.m.factorization q₁ ≤ 2 := hB.hcandA_v2 q₁ hq₁ hv₁2
    have hp97_q1 : (P.p : ℝ) ^ 97 < K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102 := by
      rcases (by omega : P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) with he1 | he2
      · exact resLockBAlpha5_v2_e1_preimage_abc_96 K hABC P hq₁ he1
          (by simpa only [he1, mul_one] using hv₁2)
      · exact resLockBAlpha5_v2_preimage_abc_96 K hABC P hq₁ he2 hv₁2
    have hv97 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 97 < K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103 := by
      have h := euler_eq_v_sq_upper_of_effective_abc K hABC P 96 (by decide)
      rwa [hB.hα5] at h
    have hu_lt_2v : P.u < 2 * P.v := by
      have hα1 : 1 ≤ P.α := by have := P.hα4; omega
      have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
        rw [sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
        have hpos : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
          Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr hα1⟩
        omega
      rw [P.hsigma_p] at hσ_gt
      have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
        calc (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
          _ < P.p ^ P.α := hm_lt
          _ < 2 * P.s * P.v ^ 2 := hσ_gt
          _ = (P.s * P.v) * (2 * P.v) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hv_le_vsq : P.v ≤ eulerVsq P := by
      unfold eulerVsq
      have hrad_v := radical_dvd_self P.hv_pos.ne'
      have hkv_pos : 0 < P.v / radical P.v :=
        Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v.1) hrad_v.2
      have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left P.v P.hs_pos
      calc P.v = P.v * 1 * 1 := by ring
        _ ≤ P.v * Nat.gcd P.s P.v * (P.v / radical P.v) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left P.v hg_pos) hkv_pos
    have hcop : Nat.Coprime q₁ q := (Nat.coprime_primes hq₁_pr hq_pr).mpr hq_ne.symm
    have hq1q_lt : q₁ * q < 2 * eulerVsq P :=
      lt_of_le_of_lt (Nat.le_of_dvd P.hu_pos (hcop.mul_dvd_of_dvd_of_dvd hq₁_u hqu))
        (lt_of_lt_of_le hu_lt_2v (Nat.mul_le_mul_left 2 hv_le_vsq))
    have hp_lt_2q2 : P.p < 2 * q ^ 2 := by
      have hσ_pos := sigma_prime_pow_pos_ork hq_pr 2
      have hdvd := (Finset.mem_filter.mp hq).2
      rw [heq1, mul_one] at hdvd
      exact lt_of_le_of_lt (Nat.le_of_dvd hσ_pos hdvd) (sigma_pp_lt_two_mul_pow_ork hq_pr 2)
    have hq1_2_p : q₁ ^ 2 * P.p < (4 * eulerVsq P) ^ 2 := by
      calc q₁ ^ 2 * P.p
          < q₁ ^ 2 * (2 * q ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt_2q2 (pow_pos hq₁_pr.pos 2)
        _ = 2 * (q₁ * q) ^ 2 := by ring
        _ ≤ 4 * (q₁ * q) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = (2 * (q₁ * q)) ^ 2 := by ring
        _ < (4 * eulerVsq P) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hq1_2_p_r : (q₁ : ℝ) ^ 2 * (P.p : ℝ) < ((4 * eulerVsq P : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hq1_2_p
    have hq1_194 : (q₁ : ℝ) ^ 194 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109 := by
      have h1 : (q₁ : ℝ) ^ 194 * (P.p : ℝ) ^ 97 < K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 := by
        calc (q₁ : ℝ) ^ 194 * (P.p : ℝ) ^ 97
            = ((q₁ : ℝ) ^ 2 * (P.p : ℝ)) ^ 97 := by rw [mul_pow, ← pow_mul]
          _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 2) ^ 97 :=
              pow_lt_pow_left₀ hq1_2_p_r (by positivity) (by decide)
          _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 97) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ 103) ^ 2 :=
              pow_lt_pow_left₀ hv97 (by positivity) (by decide)
          _ = K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have hsp : K (1 / 96) ^ 192 * (P.p : ℝ) ^ 206 =
          (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) * (P.p : ℝ) ^ 97 := by
        rw [mul_assoc, ← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hp3850 : (P.p : ℝ) ^ 3850 < K (1 / 96) ^ 19104 := by
      have h1 : (P.p : ℝ) ^ 9409 < K (1 / 96) ^ 19104 * (P.p : ℝ) ^ 5559 := by
        calc (P.p : ℝ) ^ 9409 = ((P.p : ℝ) ^ 97) ^ 97 := by rw [← pow_mul]
          _ < (K (1 / 96) ^ 96 * (q₁ : ℝ) ^ 102) ^ 97 :=
              pow_lt_pow_left₀ hp97_q1 (by positivity) (by decide)
          _ = K (1 / 96) ^ 9312 * ((q₁ : ℝ) ^ 194) ^ 51 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ < K (1 / 96) ^ 9312 * (K (1 / 96) ^ 192 * (P.p : ℝ) ^ 109) ^ 51 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq1_194 (by positivity) (by decide))
                (by positivity)
          _ = K (1 / 96) ^ 19104 * (P.p : ℝ) ^ 5559 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      have hsp : (P.p : ℝ) ^ 9409 = (P.p : ℝ) ^ 3850 * (P.p : ℝ) ^ 5559 := by rw [← pow_add]
      rw [hsp] at h1
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
      have hnat : n < P.p ^ 15 := by
        calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
          _ = P.p ^ 5 * P.m ^ 2 := by rw [hB.hα5]
          _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hB.hm_lt (by decide))
                (pow_pos P.hp_prime.pos 5)
          _ = P.p ^ 15 := by ring
      exact_mod_cast hnat
    have hn_pow : (n : ℝ) ^ 3850 < (K (1 / 96) ^ 75) ^ 3850 := by
      calc (n : ℝ) ^ 3850 < ((P.p : ℝ) ^ 15) ^ 3850 :=
            pow_lt_pow_left₀ hn15 (by positivity) (by decide)
        _ = ((P.p : ℝ) ^ 3850) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (K (1 / 96) ^ 19104) ^ 15 := pow_lt_pow_left₀ hp3850 (by positivity) (by decide)
        _ = K (1 / 96) ^ 286560 := by rw [← pow_mul]
        _ ≤ K (1 / 96) ^ 288750 := pow_le_pow_right₀ hK1.le (by decide)
        _ = (K (1 / 96) ^ 75) ^ 3850 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 3850 (by positivity) hn_pow
  · exact lt_of_lt_of_le hlt68 (pow_le_pow_right₀ hK1.le (by decide))

/-- **Block 5 (`L8` & ORACLE-3 REPAIRED `V5S-1B`)**:
Ochem–Zelinsky (`v₃ ≥ 23·10^9`) + `EffectiveABC` 10-billion-digit impossibilities on
`1`-restrained `α = 5` Lock B (`ResLockBAlpha5`).
(REPAIRED: `10^14845486110` strictly on surplus preimage `r_q ≥ 3`; `|S_p| = 4` `K^75` branch
requires a `v_p = 1` preimage dividing `P.u`, matching `LockBAlphaFiveCompleteZeroPoly`.) -/
theorem one_restrained_alpha_five_lock_b_oz_effective_abc_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (hOZ : 23 * 10 ^ 9 ≤ n.factorization 3)
    (P : OddPerfectParams n) (hB : ResLockBAlpha5 a b R S n P)
    (hcase :
      ((∃ q ∈ eulerPreimages P, 3 ≤ eulerPreimageOrderQuot P q) ∧
        (K (1 / 96) ≤ 10 ^ 14845486110 ∨ K (1 / 24) ≤ 10 ^ 9081944444 ∨
         K (1 / 12) ≤ 10 ^ 1397222222)) ∨
      ((eulerPreimages P).card ≤ 3 ∧ K (1 / 96) ≤ 10 ^ 7397058823) ∨
      ((eulerPreimages P).card = 4 ∧
        (∃ q ∈ eulerPreimages P,
          (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
          q ∣ P.u ∧ P.m.factorization q = 1) ∧
        K (1 / 96) ≤ 10 ^ 6706666666) ∨
      (5 ≤ 2 * eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
          eulerPreimagesValSum P
            ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ∧
        K (1 / 96) ≤ 10 ^ 6367088607) ∨
      (K (1 / 96) ≤ 10 ^ 2406698564 ∧
        (eulerPreimages P).card = 4 ∧
        ¬ (∃ q₁ ∈ eulerPreimages P, q₁ ∣ P.u ∧
          (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
          ∀ q ∈ (eulerPreimages P).erase q₁, q ∈ eulerPreimagesSqfreeS P))) : False := by
  have hn_gt : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) :=
    ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hOZ).1
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  rcases hcase with ⟨⟨q, hq, hr3⟩, hK96 | hK24 | hK12⟩ | ⟨hcard3, hK68⟩ |
      ⟨hcard4, ⟨q, hq, hvq1, hqu, heq1⟩, hK75⟩ | ⟨hwt5, hK79⟩ | ⟨hK209, hcard4, hdev⟩
  · exact surplus_preimage_oz_false_of_N_ork K hABC hodd hB hn_gt hq hr3 96 14845486110
      (by decide) (by simpa only [Nat.cast_ofNat] using hK96) (by decide)
  · exact surplus_preimage_oz_false_of_N_ork K hABC hodd hB hn_gt hq hr3 24 9081944444
      (by decide) (by simpa only [Nat.cast_ofNat] using hK24) (by decide)
  · exact surplus_preimage_oz_false_of_N_ork K hABC hodd hB hn_gt hq hr3 12 1397222222
      (by decide) (by simpa only [Nat.cast_ofNat] using hK12) (by decide)
  · have hn_lt68 : (n : ℝ) < K (1 / 96) ^ 68 := by
      by_contra hge
      push Not at hge
      have h4 := ((resLockBAlpha5_effective_abc_master_tight K hABC hB).1 hge).1
      omega
    exact false_of_ten_pow_lt_of_lt_pow_ork hK96_pos.le hn_gt hn_lt68 hK68 (by decide)
  · have hn_lt75 : (n : ℝ) < K (1 / 96) ^ 75 :=
      card4_v1_e1_dvd_u_n_lt_K75_ork K hABC hB hcard4 hq hvq1 hqu heq1
    exact false_of_ten_pow_lt_of_lt_pow_ork hK96_pos.le hn_gt hn_lt75 hK75 (by decide)
  · have hn_lt79 : (n : ℝ) < K (1 / 96) ^ 79 := by
      by_contra hge
      push Not at hge
      have hle4 := (resLockBAlpha5_card5_weighted_bound_abc K hABC hodd hB hge).1
      omega
    exact false_of_ten_pow_lt_of_lt_pow_ork hK96_pos.le hn_gt hn_lt79 hK79 (by decide)
  · have hn_lt209 : (n : ℝ) < K (1 / 96) ^ 209 := by
      by_contra hge
      push Not at hge
      obtain ⟨q₁, hq₁, _, hq₁u, he₁12, hrest⟩ :=
        resLockBAlpha5_card4_structural_collapse_abc K hABC hodd hB hcard4 hge
      apply hdev
      refine ⟨q₁, hq₁, hq₁u, he₁12, fun q hq_er ↦ ?_⟩
      obtain ⟨_, he1, hqs, _, _⟩ := hrest q hq_er
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq_er, hqs, he1⟩
    exact false_of_ten_pow_lt_of_lt_pow_ork hK96_pos.le hn_gt hn_lt209 hK209 (by decide)

/-! ### Block 6 (`p1_prober Sec 2.2B` Closed-Form Baker `α = 5`, `L9(1)` `α = 9..41`,
### & Cleaned `L9(2)`/`V5S-1D` Repunit Tier C) -/

private lemma log_ten_gt_ork : (23025850926 / 10 ^ 10 : ℝ) < Real.log 10 := by
  have h10 : (10 : ℝ) = 2 * 5 := by norm_num
  rw [h10, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma log_twelve_gt_ork : (24849066491 / 10 ^ 10 : ℝ) < Real.log 12 := by
  have h12 : (12 : ℝ) = 2 * (2 * 3) := by norm_num
  rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private lemma log_thirty_gt_ork : (34011973811 / 10 ^ 10 : ℝ) < Real.log 30 := by
  have h30 : (30 : ℝ) = 2 * (3 * 5) := by norm_num
  rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

private lemma baker_prime_prod_12_6_lt_ork :
    bakerPrimeProdFactor (1 / 12) (1 / 6) < (10 : ℝ) ^ (260935 : ℕ) := by
  have hcutoff : (1 / 12 : ℝ) ^ (-(1 / (1 / 6 : ℝ))) = 2985984 := by
    rw [show -(1 / (1 / 6 : ℝ)) = (-6 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcf := baker_prime_prod_upper_closed_form (ε₀ := 1 / 12) (δ := 1 / 6)
    (by norm_num) (by norm_num) (by rw [hcutoff]; norm_num)
  rw [hcutoff, show (1 : ℝ) / (1 / 12 : ℝ) = 12 by norm_num] at hcf
  have hlog12 := log_twelve_gt_ork
  have hlog10 := log_ten_gt_ork
  have hlog12_pos : (0 : ℝ) < Real.log 12 := by linarith
  set E : ℕ := 260935
  have hexp_lt : 18 * (1 / 6 : ℝ) ^ 2 / Real.log 12 * 2985984 < (E : ℝ) * Real.log 10 := by
    have hrew : 18 * (1 / 6 : ℝ) ^ 2 / Real.log 12 * 2985984 = 1492992 / Real.log 12 := by ring
    rw [hrew, div_lt_iff₀ hlog12_pos]
    have hnum : (1492992 : ℝ) <
        (E : ℝ) * (23025850926 / 10 ^ 10) * (24849066491 / 10 ^ 10) := by
      dsimp only [E]; norm_num
    have hmul : (E : ℝ) * (23025850926 / 10 ^ 10) * (24849066491 / 10 ^ 10) <
        (E : ℝ) * Real.log 10 * Real.log 12 := by
      have h1 : (E : ℝ) * (23025850926 / 10 ^ 10) < (E : ℝ) * Real.log 10 :=
        mul_lt_mul_of_pos_left hlog10 (by dsimp only [E]; positivity)
      exact mul_lt_mul'' h1 hlog12 (by dsimp only [E]; positivity) (by norm_num)
    exact lt_trans hnum hmul
  have hexp_eq : Real.exp ((E : ℝ) * Real.log 10) = (10 : ℝ) ^ E := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  exact lt_of_le_of_lt hcf (hexp_eq ▸ Real.exp_lt_exp.mpr hexp_lt)

private lemma baker_prime_prod_30_6_lt_ork :
    bakerPrimeProdFactor (1 / 30) (1 / 6) < (10 : ℝ) ^ (46542533 : ℕ) := by
  have hcutoff : (1 / 30 : ℝ) ^ (-(1 / (1 / 6 : ℝ))) = 729000000 := by
    rw [show -(1 / (1 / 6 : ℝ)) = (-6 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcf := baker_prime_prod_upper_closed_form (ε₀ := 1 / 30) (δ := 1 / 6)
    (by norm_num) (by norm_num) (by rw [hcutoff]; norm_num)
  rw [hcutoff, show (1 : ℝ) / (1 / 30 : ℝ) = 30 by norm_num] at hcf
  have hlog30 := log_thirty_gt_ork
  have hlog10 := log_ten_gt_ork
  have hlog30_pos : (0 : ℝ) < Real.log 30 := by linarith
  set E : ℕ := 46542533
  have hexp_lt : 18 * (1 / 6 : ℝ) ^ 2 / Real.log 30 * 729000000 < (E : ℝ) * Real.log 10 := by
    have hrew : 18 * (1 / 6 : ℝ) ^ 2 / Real.log 30 * 729000000 = 364500000 / Real.log 30 := by ring
    rw [hrew, div_lt_iff₀ hlog30_pos]
    have hnum : (364500000 : ℝ) <
        (E : ℝ) * (23025850926 / 10 ^ 10) * (34011973811 / 10 ^ 10) := by
      dsimp only [E]; norm_num
    have hmul : (E : ℝ) * (23025850926 / 10 ^ 10) * (34011973811 / 10 ^ 10) <
        (E : ℝ) * Real.log 10 * Real.log 30 := by
      have h1 : (E : ℝ) * (23025850926 / 10 ^ 10) < (E : ℝ) * Real.log 10 :=
        mul_lt_mul_of_pos_left hlog10 (by dsimp only [E]; positivity)
      exact mul_lt_mul'' h1 hlog30 (by dsimp only [E]; positivity) (by norm_num)
    exact lt_trans hnum hmul
  have hexp_eq : Real.exp ((E : ℝ) * Real.log 10) = (10 : ℝ) ^ E := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
  exact lt_of_le_of_lt hcf (hexp_eq ▸ Real.exp_lt_exp.mpr hexp_lt)

private lemma baker_effective_of_pair_ork (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {ε₀ δ B : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hB : bakerPrimeProdFactor ε₀ δ ≤ B)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) < (B * C) * (radical (a * b * c) : ℝ) ^ (1 + ε₀ + δ) := by
  set M : ℕ := a * b * c
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
  have hR_pos : (0 : ℝ) < (radical M : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hM).2
  have hstep := hBaker ε₀ hε₀ a b c ha hb hab hcop
  have habs := baker_prime_prod_absorption hε₀ hδ hM
  have hR_add : (radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀) =
      (radical M : ℝ) ^ (1 + ε₀ + δ) := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc (c : ℝ)
      < C * ε₀ ^ (-(omega M : ℤ)) * (radical M : ℝ) ^ (1 + ε₀) := hstep
    _ ≤ C * (bakerPrimeProdFactor ε₀ δ * (radical M : ℝ) ^ δ) * (radical M : ℝ) ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
    _ = (bakerPrimeProdFactor ε₀ δ * C) *
          ((radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀)) := by ring
    _ = (bakerPrimeProdFactor ε₀ δ * C) * (radical M : ℝ) ^ (1 + ε₀ + δ) := by rw [hR_add]
    _ ≤ (B * C) * (radical M : ℝ) ^ (1 + ε₀ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hC.le) (by positivity)

private lemma euler_rad_sq_lt_s_p_pow_ork {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) :
    let b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
    let c : ℕ := P.p ^ 6
    (radical (1 * b * c) : ℝ) ^ 2 < (P.s : ℝ) * (P.p : ℝ) ^ 9 := by
  intro b c
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  have hrad_le_nat : radical (1 * b * c) ≤ ((P.p - 1) / 2) * P.s * P.v * P.p := by
    have hT_pos : 0 < ((P.p - 1) / 2) * P.s * P.v * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hhalf_pos P.hs_pos) P.hv_pos) P.hp_prime.pos
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with hrb | hrc
    · rcases hrp.dvd_mul.mp hrb with hrpm1 | hr2sv2
      · have hpm1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
        rw [hpm1_eq] at hrpm1
        rcases hrp.dvd_mul.mp hrpm1 with hr2 | hrhalf
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hr2 h2_dvd_half) P.s) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrhalf P.s) P.v) P.p
      · rcases hrp.dvd_mul.mp hr2sv2 with hr2s | hrv2
        · rcases hrp.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans hr2 h2_dvd_half) P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _) P.p
    · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrc) _
  have h8sv2_lt : 8 * P.s * P.v ^ 2 < 5 * P.p ^ 5 := by
    have hgeom : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ 6 := by
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      rw [P.hsigma_p, hα5] at h
      change 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ 6 at h
      omega
    have h4p : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    have hmul : (P.p - 1) * (8 * P.s * P.v ^ 2) < (P.p - 1) * (5 * P.p ^ 5) := by
      calc (P.p - 1) * (8 * P.s * P.v ^ 2) = 4 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by ring
        _ < 4 * P.p ^ 6 := Nat.mul_lt_mul_of_pos_left hgeom (by decide)
        _ = (4 * P.p) * P.p ^ 5 := by rw [pow_succ']; ring
        _ ≤ (5 * (P.p - 1)) * P.p ^ 5 := Nat.mul_le_mul_right _ h4p
        _ = (P.p - 1) * (5 * P.p ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hR_lt_nat : (radical (1 * b * c)) ^ 2 < P.s * P.p ^ 9 := by
    have h2h : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
    have hle2 : 2 * radical (1 * b * c) ≤ P.p ^ 2 * P.s * P.v := by
      calc 2 * radical (1 * b * c) ≤ 2 * (((P.p - 1) / 2) * P.s * P.v * P.p) :=
            Nat.mul_le_mul_left 2 hrad_le_nat
        _ = (2 * ((P.p - 1) / 2)) * P.s * P.v * P.p := by ring
        _ = (P.p - 1) * P.s * P.v * P.p := by rw [h2h]
        _ ≤ P.p * P.s * P.v * P.p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = P.p ^ 2 * P.s * P.v := by ring
    have hsq := Nat.pow_le_pow_left hle2 2
    have h2le8 : 2 * P.s * P.v ^ 2 ≤ 8 * P.s * P.v ^ 2 := by
      have h : 2 * (P.s * P.v ^ 2) ≤ 8 * (P.s * P.v ^ 2) := Nat.mul_le_mul_right _ (by decide)
      linarith
    have h8sq : 8 * (radical (1 * b * c)) ^ 2 < 8 * (P.s * P.p ^ 9) := by
      calc 8 * (radical (1 * b * c)) ^ 2 = 2 * (2 * radical (1 * b * c)) ^ 2 := by ring
        _ ≤ 2 * (P.p ^ 2 * P.s * P.v) ^ 2 := Nat.mul_le_mul_left 2 hsq
        _ = P.p ^ 4 * P.s * (2 * P.s * P.v ^ 2) := by ring
        _ ≤ P.p ^ 4 * P.s * (8 * P.s * P.v ^ 2) := Nat.mul_le_mul_left _ h2le8
        _ < P.p ^ 4 * P.s * (5 * P.p ^ 5) :=
            Nat.mul_lt_mul_of_pos_left h8sv2_lt (Nat.mul_pos (pow_pos P.hp_prime.pos 4) P.hs_pos)
        _ = 5 * (P.s * P.p ^ 9) := by ring
        _ ≤ 8 * (P.s * P.p ^ 9) := Nat.mul_le_mul_right _ (by decide)
    exact Nat.lt_of_mul_lt_mul_left h8sq
  exact_mod_cast hR_lt_nat

private lemma alpha_five_p_cube_lt_of_baker_12_6_ork
    (C B : ℝ) (hC : 0 < C) (hB_pos : 0 < B)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hB_le : bakerPrimeProdFactor (1 / 12) (1 / 6) ≤ B)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) :
    (P.p : ℝ) ^ 3 < B ^ 8 * C ^ 8 * (P.s : ℝ) ^ 5 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  set b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
  set c : ℕ := P.p ^ 6
  have hb_pos : 0 < b := Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have hsum : 1 + b = c := by
    dsimp only [b, c]
    rw [← P.hsigma_p, hα5]
    exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime 5
  have habc := baker_effective_of_pair_ork C hC hBaker (by norm_num) (by norm_num) hB_le
    Nat.zero_lt_one hb_pos hsum (Nat.coprime_one_left b)
  have hR_sq := euler_rad_sq_lt_s_p_pow_ork P hα5
  have hR_pos : (0 : ℝ) < (radical (1 * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self (mul_ne_zero (mul_ne_zero one_ne_zero hb_pos.ne')
      (pow_ne_zero 6 P.hp_prime.ne_zero))).2
  have hpow8 := pow_lt_pow_left₀ habc (by positivity) (by decide : 8 ≠ 0)
  have hL : ((c : ℝ)) ^ 8 = (P.p : ℝ) ^ 48 := by
    dsimp only [c]; rw [Nat.cast_pow, ← pow_mul]
  have hR10 : ((radical (1 * b * c) : ℝ) ^ (1 + 1 / 12 + 1 / 6 : ℝ)) ^ (8 : ℕ) =
      ((radical (1 * b * c) : ℝ) ^ 2) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast ((radical (1 * b * c) : ℝ) ^ _) 8, ← Real.rpow_mul hR_pos.le,
      ← pow_mul]
    have hexp : (1 + 1 / 12 + 1 / 6 : ℝ) * ((8 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hL, mul_pow, mul_pow, hR10] at hpow8
  have hcomb : (P.p : ℝ) ^ 48 < B ^ 8 * C ^ 8 * (P.s : ℝ) ^ 5 * (P.p : ℝ) ^ 45 := by
    calc (P.p : ℝ) ^ 48 < B ^ 8 * C ^ 8 * ((radical (1 * b * c) : ℝ) ^ 2) ^ 5 := hpow8
      _ < B ^ 8 * C ^ 8 * ((P.s : ℝ) * (P.p : ℝ) ^ 9) ^ 5 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_sq (by positivity) (by decide))
            (by positivity)
      _ = B ^ 8 * C ^ 8 * (P.s : ℝ) ^ 5 * (P.p : ℝ) ^ 45 := by
          rw [mul_pow, ← pow_mul]; ring
  have hsp : (P.p : ℝ) ^ 48 = (P.p : ℝ) ^ 3 * (P.p : ℝ) ^ 45 := by rw [← pow_add]
  rw [hsp] at hcomb
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private lemma alpha_five_subpower_false_ork {p B C : ℝ} {Bexp Nexp d e kC : ℕ}
    (hp0 : 0 ≤ p) (hC0 : 0 ≤ C) (hd : 0 < d)
    (hp15_gt : (10 : ℝ) ^ Nexp < p ^ 15) (hB_eq : B = (10 : ℝ) ^ Bexp)
    (hpd : p ^ d < B ^ e * C ^ e) (hCk : C ≤ (10 : ℝ) ^ kC)
    (hexp : 15 * e * Bexp + 15 * e * kC ≤ d * Nexp) : False := by
  have hBC : B ^ (15 * e) * C ^ (15 * e) ≤ (10 : ℝ) ^ (d * Nexp) := by
    have hBpow : B ^ (15 * e) = (10 : ℝ) ^ (15 * e * Bexp) := by
      rw [hB_eq, ← pow_mul, mul_comm]
    have hCpow : C ^ (15 * e) ≤ (10 : ℝ) ^ (15 * e * kC) := by
      calc C ^ (15 * e) ≤ ((10 : ℝ) ^ kC) ^ (15 * e) := pow_le_pow_left₀ hC0 hCk _
        _ = (10 : ℝ) ^ (15 * e * kC) := by rw [← pow_mul, mul_comm]
    calc B ^ (15 * e) * C ^ (15 * e)
        ≤ (10 : ℝ) ^ (15 * e * Bexp) * (10 : ℝ) ^ (15 * e * kC) := by
          rw [hBpow]; exact mul_le_mul_of_nonneg_left hCpow (by positivity)
      _ = (10 : ℝ) ^ (15 * e * Bexp + 15 * e * kC) := (pow_add _ _ _).symm
      _ ≤ (10 : ℝ) ^ (d * Nexp) := pow_le_pow_right₀ (by norm_num) hexp
  have hlt : ((10 : ℝ) ^ Nexp) ^ d < (10 : ℝ) ^ (d * Nexp) := by
    calc ((10 : ℝ) ^ Nexp) ^ d < (p ^ 15) ^ d :=
          pow_lt_pow_left₀ hp15_gt (by positivity) hd.ne'
      _ = (p ^ d) ^ 15 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (B ^ e * C ^ e) ^ 15 := pow_lt_pow_left₀ hpd (by positivity) (by decide)
      _ = B ^ (15 * e) * C ^ (15 * e) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e 15]
      _ ≤ (10 : ℝ) ^ (d * Nexp) := hBC
  have heq : ((10 : ℝ) ^ Nexp) ^ d = (10 : ℝ) ^ (d * Nexp) := by rw [← pow_mul, mul_comm]
  rw [heq] at hlt
  exact lt_irrefl _ hlt

private lemma alpha_five_p15_lt_of_p3_ork {p B C s : ℝ} (hp0 : 0 ≤ p)
    (hp3 : p ^ 3 < B ^ 8 * C ^ 8 * s ^ 5) :
    p ^ 15 < B ^ 40 * C ^ 40 * s ^ 25 := by
  have h5 := pow_lt_pow_left₀ hp3 (by positivity) (by decide : 5 ≠ 0)
  calc p ^ 15 = (p ^ 3) ^ 5 := by ring
    _ < (B ^ 8 * C ^ 8 * s ^ 5) ^ 5 := h5
    _ = B ^ 40 * C ^ 40 * s ^ 25 := by ring

private lemma alpha_five_sub3_ork {p B C s : ℝ} (hp : 0 < p)
    (hs0 : 0 ≤ s) (hp3 : p ^ 3 < B ^ 8 * C ^ 8 * s ^ 5) (hs3 : s ^ 3 ≤ p) :
    p ^ 4 < B ^ 24 * C ^ 24 := by
  have hpow3 := pow_lt_pow_left₀ hp3 (by positivity) (by decide : 3 ≠ 0)
  have h1 : p ^ 4 * p ^ 5 < (B ^ 24 * C ^ 24) * p ^ 5 := by
    calc p ^ 4 * p ^ 5 = (p ^ 3) ^ 3 := by ring
      _ < (B ^ 8 * C ^ 8 * s ^ 5) ^ 3 := hpow3
      _ = (B ^ 24 * C ^ 24) * (s ^ 3) ^ 5 := by ring
      _ ≤ (B ^ 24 * C ^ 24) * p ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs3 5) (by positivity)
  exact lt_of_mul_lt_mul_right h1 (by positivity)

private lemma alpha_five_sub2_ork {p B C s : ℝ} (hp : 0 < p)
    (hp3 : p ^ 3 < B ^ 8 * C ^ 8 * s ^ 5) (hs2 : s ^ 2 ≤ p) :
    p ^ 1 < B ^ 16 * C ^ 16 := by
  have hpow2 := pow_lt_pow_left₀ hp3 (by positivity) (by decide : 2 ≠ 0)
  have h1 : p ^ 1 * p ^ 5 < (B ^ 16 * C ^ 16) * p ^ 5 := by
    calc p ^ 1 * p ^ 5 = (p ^ 3) ^ 2 := by ring
      _ < (B ^ 8 * C ^ 8 * s ^ 5) ^ 2 := hpow2
      _ = (B ^ 16 * C ^ 16) * (s ^ 2) ^ 5 := by ring
      _ ≤ (B ^ 16 * C ^ 16) * p ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs2 5) (by positivity)
  exact lt_of_mul_lt_mul_right h1 (by positivity)

private lemma alpha_five_sub9_ork {p B C s : ℝ} (hp : 0 < p)
    (hs0 : 0 ≤ s) (hp3 : p ^ 3 < B ^ 8 * C ^ 8 * s ^ 5) (hs9 : s ^ 9 ≤ p ^ 5) :
    p ^ 2 < B ^ 72 * C ^ 72 := by
  have hpow9 := pow_lt_pow_left₀ hp3 (by positivity) (by decide : 9 ≠ 0)
  have h1 : p ^ 2 * p ^ 25 < (B ^ 72 * C ^ 72) * p ^ 25 := by
    calc p ^ 2 * p ^ 25 = (p ^ 3) ^ 9 := by ring
      _ < (B ^ 8 * C ^ 8 * s ^ 5) ^ 9 := hpow9
      _ = (B ^ 72 * C ^ 72) * (s ^ 9) ^ 5 := by ring
      _ ≤ (B ^ 72 * C ^ 72) * (p ^ 5) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs9 5) (by positivity)
      _ = (B ^ 72 * C ^ 72) * p ^ 25 := by ring
  exact lt_of_mul_lt_mul_right h1 (by positivity)

/-- **Block 6 (`p1_prober Sec 2.2B` — Zero-Table Closed-Form Baker `α = 5` Lock B)**:
Uses `baker_prime_prod_upper_closed_form` at `(1 / 12, 1 / 6)` (`B < 10 ^ 260935`, ZERO prime table!)
against Ochem–Zelinsky `n > 10 ^ (503 * 10 ^ 9)` to close all 6 exact `α = 5` Lock B thresholds
(bounded `P.s ≤ 10 ^ 7738440644`, `P.s ≤ 10 ^ 1000`, and all 4 unbounded sub-powers
`P.s ^ 3 ≤ P.p`, `P.s ^ 5 ≤ P.p ^ 2`, `P.s ^ 2 ≤ P.p`, `P.s ^ 9 ≤ P.p ^ 5`). -/
theorem one_restrained_alpha_five_lock_b_oz_baker_closed_form_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (hOZ : 23 * 10 ^ 9 ≤ n.factorization 3)
    (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5)
    (hcase :
      (C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 7738440644) ∨
      (P.s ≤ 10 ^ 1000 ∧ C ≤ 10 ^ 5029985769) ∨
      (P.s ^ 3 ≤ P.p ∧ C ≤ 10 ^ 5588627953) ∨
      (P.s ^ 5 ≤ P.p ^ 2 ∧ C ≤ 10 ^ 4191405731) ∨
      (P.s ^ 2 ≤ P.p ∧ C ≤ 10 ^ 2095572397) ∨
      (P.s ^ 9 ≤ P.p ^ 5 ∧ C ≤ 10 ^ 931220545)) : False := by
  have hn_gt : (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) :=
    ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hOZ).1
  have hn15 : (n : ℝ) < (P.p : ℝ) ^ 15 := by
    have hnat : n < P.p ^ 15 := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
              (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by ring
    exact_mod_cast hnat
  set Nexp : ℕ := 503 * 10 ^ 9
  set Bexp : ℕ := 260935
  have hp15_gt : (10 : ℝ) ^ Nexp < (P.p : ℝ) ^ 15 := lt_trans hn_gt hn15
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hB_pos : (0 : ℝ) < (10 : ℝ) ^ Bexp := by positivity
  have hp3_lt : (P.p : ℝ) ^ 3 < ((10 : ℝ) ^ Bexp) ^ 8 * C ^ 8 * (P.s : ℝ) ^ 5 :=
    alpha_five_p_cube_lt_of_baker_12_6_ork C ((10 : ℝ) ^ Bexp) hC hB_pos hBaker
      baker_prime_prod_12_6_lt_ork.le P hα5
  rcases hcase with ⟨hC65, hs_bd⟩ | ⟨hs_bd, hC_bd⟩ | ⟨hs3, hC_bd⟩ |
      ⟨hs5, hC_bd⟩ | ⟨hs2, hC_bd⟩ | ⟨hs9, hC_bd⟩
  · -- Case 1: `C ≤ 6/5 ∧ P.s ≤ 10 ^ 7738440644`
    set ks : ℕ := 7738440644
    have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hC40 : C ^ 40 ≤ (10 : ℝ) ^ 4 :=
      le_trans (pow_le_pow_left₀ hC.le hC65 40) (by norm_num)
    have h15 := alpha_five_p15_lt_of_p3_ork hp_pos.le hp3_lt
    have hp15_lt : (P.p : ℝ) ^ 15 < (10 : ℝ) ^ Nexp := by
      have hB40 : ((10 : ℝ) ^ Bexp) ^ 40 = (10 : ℝ) ^ (40 * Bexp) := by rw [← pow_mul, mul_comm]
      have hs25 : (P.s : ℝ) ^ 25 ≤ (10 : ℝ) ^ (25 * ks) := by
        calc (P.s : ℝ) ^ 25 ≤ ((10 : ℝ) ^ ks) ^ 25 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 25
          _ = (10 : ℝ) ^ (25 * ks) := by rw [← pow_mul, mul_comm]
      have hexp : 40 * Bexp + 4 + 25 * ks ≤ Nexp := by dsimp only [Bexp, ks, Nexp]; decide
      calc (P.p : ℝ) ^ 15 < ((10 : ℝ) ^ Bexp) ^ 40 * C ^ 40 * (P.s : ℝ) ^ 25 := h15
        _ ≤ (10 : ℝ) ^ (40 * Bexp) * (10 : ℝ) ^ 4 * (10 : ℝ) ^ (25 * ks) := by
            rw [hB40]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hC40 (by positivity)) hs25
              (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (40 * Bexp + 4 + 25 * ks) := by rw [← pow_add, ← pow_add]
        _ ≤ (10 : ℝ) ^ Nexp := pow_le_pow_right₀ (by norm_num) hexp
    exact lt_asymm hp15_gt hp15_lt
  · -- Case 2: `P.s ≤ 10 ^ 1000 ∧ C ≤ 10 ^ 5029985769`
    set ks : ℕ := 1000
    set kC : ℕ := 5029985769
    have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h15 := alpha_five_p15_lt_of_p3_ork hp_pos.le hp3_lt
    have hp15_lt : (P.p : ℝ) ^ 15 < (10 : ℝ) ^ Nexp := by
      have hB40 : ((10 : ℝ) ^ Bexp) ^ 40 = (10 : ℝ) ^ (40 * Bexp) := by rw [← pow_mul, mul_comm]
      have hC40 : C ^ 40 ≤ (10 : ℝ) ^ (40 * kC) := by
        calc C ^ 40 ≤ ((10 : ℝ) ^ kC) ^ 40 := pow_le_pow_left₀ hC.le hC_bd 40
          _ = (10 : ℝ) ^ (40 * kC) := by rw [← pow_mul, mul_comm]
      have hs25 : (P.s : ℝ) ^ 25 ≤ (10 : ℝ) ^ (25 * ks) := by
        calc (P.s : ℝ) ^ 25 ≤ ((10 : ℝ) ^ ks) ^ 25 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 25
          _ = (10 : ℝ) ^ (25 * ks) := by rw [← pow_mul, mul_comm]
      have hexp : 40 * Bexp + 40 * kC + 25 * ks ≤ Nexp := by dsimp only [Bexp, kC, ks, Nexp]; decide
      calc (P.p : ℝ) ^ 15 < ((10 : ℝ) ^ Bexp) ^ 40 * C ^ 40 * (P.s : ℝ) ^ 25 := h15
        _ ≤ (10 : ℝ) ^ (40 * Bexp) * (10 : ℝ) ^ (40 * kC) * (10 : ℝ) ^ (25 * ks) := by
            rw [hB40]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hC40 (by positivity)) hs25
              (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (40 * Bexp + 40 * kC + 25 * ks) := by rw [← pow_add, ← pow_add]
        _ ≤ (10 : ℝ) ^ Nexp := pow_le_pow_right₀ (by norm_num) hexp
    exact lt_asymm hp15_gt hp15_lt
  · -- Case 3: `P.s ^ 3 ≤ P.p ∧ C ≤ 10 ^ 5588627953`
    have hs3_r : (P.s : ℝ) ^ 3 ≤ (P.p : ℝ) := by exact_mod_cast hs3
    have hp4 := alpha_five_sub3_ork hp_pos (Nat.cast_nonneg _) hp3_lt hs3_r
    exact alpha_five_subpower_false_ork hp_pos.le hC.le (by decide) hp15_gt rfl hp4
      hC_bd (by dsimp only [Bexp, Nexp]; decide)
  · -- Case 4: `P.s ^ 5 ≤ P.p ^ 2 ∧ C ≤ 10 ^ 4191405731`
    have hs5_r : (P.s : ℝ) ^ 5 ≤ (P.p : ℝ) ^ 2 := by exact_mod_cast hs5
    have hp1 : (P.p : ℝ) ^ 1 < ((10 : ℝ) ^ Bexp) ^ 8 * C ^ 8 := by
      have h1 : (P.p : ℝ) ^ 1 * (P.p : ℝ) ^ 2 < (((10 : ℝ) ^ Bexp) ^ 8 * C ^ 8) * (P.p : ℝ) ^ 2 := by
        calc (P.p : ℝ) ^ 1 * (P.p : ℝ) ^ 2 = (P.p : ℝ) ^ 3 := by rw [← pow_add]
          _ < ((10 : ℝ) ^ Bexp) ^ 8 * C ^ 8 * (P.s : ℝ) ^ 5 := hp3_lt
          _ ≤ ((10 : ℝ) ^ Bexp) ^ 8 * C ^ 8 * (P.p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hs5_r (by positivity)
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    exact alpha_five_subpower_false_ork hp_pos.le hC.le (by decide) hp15_gt rfl hp1
      hC_bd (by dsimp only [Bexp, Nexp]; decide)
  · -- Case 5: `P.s ^ 2 ≤ P.p ∧ C ≤ 10 ^ 2095572397`
    have hs2_r : (P.s : ℝ) ^ 2 ≤ (P.p : ℝ) := by exact_mod_cast hs2
    have hp1 := alpha_five_sub2_ork hp_pos hp3_lt hs2_r
    exact alpha_five_subpower_false_ork hp_pos.le hC.le (by decide) hp15_gt rfl hp1
      hC_bd (by dsimp only [Bexp, Nexp]; decide)
  · -- Case 6: `P.s ^ 9 ≤ P.p ^ 5 ∧ C ≤ 10 ^ 931220545`
    have hs9_r : (P.s : ℝ) ^ 9 ≤ (P.p : ℝ) ^ 5 := by exact_mod_cast hs9
    have hp2 := alpha_five_sub9_ork hp_pos (Nat.cast_nonneg _) hp3_lt hs9_r
    exact alpha_five_subpower_false_ork hp_pos.le hC.le (by decide) hp15_gt rfl hp2
      hC_bd (by dsimp only [Bexp, Nexp]; decide)

/-- **Block 6 (`L9(1)` `α = 9..41` & Cleaned `L9(2)`/`V5S-1D` Repunit Tier C)**:
Under Ochem–Zelinsky (`v₃ ≥ 23·10^9`) and `BakerExplicitABC`:
1. Lock B (`α = 9, 13, 17, 21, 41`, uniform `α ≥ 13`, uniform `α ≥ 17`) via the 54-prime
   `baker_prime_prod_quarter_quarter_cert` (`≤ 20381853`);
2. Repunit Tier C (`P.p ∣ σ 1 (3 ^ n.factorization 3) ∧ n ≤ (radical n)^2`, cleanly reduced to
   primitive `g = 1` via Block 2 `L5`!) via closed-form `(1/30, 1/6)` (`B < 10^46542533`) and
   `(1/4, 1/4)` (`≤ 20381853`). -/
theorem one_restrained_lock_b_alpha_ge9_and_tier_C_oz_baker_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h1r : IsOneRestrained n)
    (hOZ : 23 * 10 ^ 9 ≤ n.factorization 3) (P : OddPerfectParams n)
    (hcase :
      (P.m < P.p ^ P.α ∧ (
        (P.α = 9 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6209876533) ∨
        (P.α = 13 ∧ P.s ≤ P.p ∧ C ≤ 10 ^ 6448717941) ∨
        (P.α = 17 ∧ P.s ≤ P.p ^ 2 ∧ C ≤ 10 ^ 7397058816) ∨
        (P.α = 21 ∧ P.s ≤ P.p ^ 3 ∧ C ≤ 10 ^ 7984126977) ∨
        (P.α = 41 ∧ P.s ≤ P.p ^ 8 ∧ C ≤ 10 ^ 9201219505) ∨
        (13 ≤ P.α ∧ P.s ≤ 10 ^ (20 * 10 ^ 9) ∧ C ≤ 10 ^ 9) ∨
        (17 ≤ P.α ∧ P.s ≤ 10 ^ (28 * 10 ^ 9) ∧ C ≤ 10 ^ 9))) ∨
      (P.p ∣ σ 1 (3 ^ (n.factorization 3)) ∧ n ≤ (radical n) ^ 2 ∧ (
        (C ≤ 6 / 5 ∧ P.s ≤ 10 ^ (723 * 10 ^ 7)) ∨
        (P.s ≤ 10 ^ 8 ∧ C ≤ 10 ^ (434 * 10 ^ 7)) ∨
        (P.s = 1 ∧ C ≤ 10 ^ (273 * 10 ^ 7))))) : False := by
  set Nexp : ℕ := 503 * 10 ^ 9
  have hn_gt : (10 : ℝ) ^ Nexp < (n : ℝ) :=
    ((one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1r).2.2 hOZ).1
  rcases hcase with ⟨hm_lt, hLB⟩ | ⟨hp_dvd, hfail, hTC⟩
  · -- Branch 1: Lock B (`α ≥ 9`)
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
    have hn_lt_p3a : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
      have hnat : n < P.p ^ (3 * P.α) := by
        calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
          _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
                (pow_pos P.hp_prime.pos _)
          _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      exact_mod_cast hnat
    have hpow4 : 9 ≤ P.α → (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := by
      intro hα9
      have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have h1 := (lock_b_bounded_and_subpower_s_baker_impossible C hC hBaker).1 n hodd hperf P hα9
      have h4 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 4 ≠ 0)
      have hL : ((P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4)) ^ (4 : ℕ) = (P.p : ℝ) ^ (P.α - 8) := by
        rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 4, ← Real.rpow_mul hp_pos_r.le]
        have hexp : (((P.α : ℝ) - 8) / 4) * ((4 : ℕ) : ℝ) = ((P.α - 8 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hexp, Real.rpow_natCast]
      have hR : (20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) ^ (4 : ℕ) =
          ((20381853 : ℝ) ^ 4 * 125 / 32768) * C ^ 4 * (P.s : ℝ) ^ 3 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity)]
        have h3 : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h3, Real.rpow_natCast]
        ring
      have hcoef : (20381853 : ℝ) ^ 4 * 125 / 32768 ≤ (10 : ℝ) ^ 27 := by norm_num
      rw [hL, hR] at h4
      exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity))
    -- Unified sub-power closer for `α₀ ∈ {13, 17, 21, 41}`
    have hsub_close : ∀ (α₀ θ kC : ℕ), P.α = α₀ → 9 ≤ α₀ → 3 * θ < α₀ - 8 →
        P.s ≤ P.p ^ θ → C ≤ (10 : ℝ) ^ kC →
        3 * α₀ * (27 + 4 * kC) ≤ (α₀ - 8 - 3 * θ) * Nexp → False := by
      intro α₀ θ kC hαeq hα9 hgap hs_le hC_le hexp
      set d : ℕ := α₀ - 8 - 3 * θ
      have hd_pos : 0 < d := by omega
      have hbd := hpow4 (by omega)
      rw [hαeq] at hbd hn_lt_p3a
      have hs_r : (P.s : ℝ) ≤ (P.p : ℝ) ^ θ := by exact_mod_cast hs_le
      have hs3 : (P.s : ℝ) ^ 3 ≤ (P.p : ℝ) ^ (3 * θ) := by
        calc (P.s : ℝ) ^ 3 ≤ ((P.p : ℝ) ^ θ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
          _ = (P.p : ℝ) ^ (3 * θ) := by rw [← pow_mul, mul_comm]
      have hC4 : C ^ 4 ≤ (10 : ℝ) ^ (4 * kC) := by
        calc C ^ 4 ≤ ((10 : ℝ) ^ kC) ^ 4 := pow_le_pow_left₀ hC.le hC_le 4
          _ = (10 : ℝ) ^ (4 * kC) := by rw [← pow_mul, mul_comm]
      have hpd : (P.p : ℝ) ^ d < (10 : ℝ) ^ (27 + 4 * kC) := by
        have hsp : (P.p : ℝ) ^ (α₀ - 8) = (P.p : ℝ) ^ d * (P.p : ℝ) ^ (3 * θ) := by
          rw [← pow_add]; congr 1; omega
        have h1 : (P.p : ℝ) ^ d * (P.p : ℝ) ^ (3 * θ) <
            (10 : ℝ) ^ (27 + 4 * kC) * (P.p : ℝ) ^ (3 * θ) := by
          calc (P.p : ℝ) ^ d * (P.p : ℝ) ^ (3 * θ) = (P.p : ℝ) ^ (α₀ - 8) := hsp.symm
            _ < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := hbd
            _ ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ (4 * kC) * (P.p : ℝ) ^ (3 * θ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                  (by positivity) (by positivity)
            _ = (10 : ℝ) ^ (27 + 4 * kC) * (P.p : ℝ) ^ (3 * θ) := by rw [← pow_add]
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hnd_lt : (n : ℝ) ^ d < (10 : ℝ) ^ (d * Nexp) := by
        calc (n : ℝ) ^ d < ((P.p : ℝ) ^ (3 * α₀)) ^ d :=
              pow_lt_pow_left₀ hn_lt_p3a (Nat.cast_nonneg _) hd_pos.ne'
          _ = ((P.p : ℝ) ^ d) ^ (3 * α₀) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ (27 + 4 * kC)) ^ (3 * α₀) :=
              pow_lt_pow_left₀ hpd (by positivity) (by omega)
          _ = (10 : ℝ) ^ (3 * α₀ * (27 + 4 * kC)) := by rw [← pow_mul, mul_comm]
          _ ≤ (10 : ℝ) ^ (d * Nexp) := pow_le_pow_right₀ (by norm_num) hexp
      have hnd_gt : (10 : ℝ) ^ (d * Nexp) < (n : ℝ) ^ d := by
        calc (10 : ℝ) ^ (d * Nexp) = ((10 : ℝ) ^ Nexp) ^ d := by rw [← pow_mul, mul_comm]
          _ < (n : ℝ) ^ d := pow_lt_pow_left₀ hn_gt (by positivity) hd_pos.ne'
      exact lt_asymm hnd_lt hnd_gt
    rcases hLB with ⟨h9, hC65, hs_bd⟩ | ⟨h13, hs_bd, hC_bd⟩ | ⟨h17, hs_bd, hC_bd⟩ |
        ⟨h21, hs_bd, hC_bd⟩ | ⟨h41, hs_bd, hC_bd⟩ | ⟨h13, hs_bd, hC9⟩ | ⟨h17, hs_bd, hC9⟩
    · -- `α = 9, C ≤ 6/5, s ≤ 10 ^ 6209876533`
      set ks : ℕ := 6209876533
      have hbd := hpow4 (by omega)
      rw [h9] at hbd hn_lt_p3a
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hC4 : (10 : ℝ) ^ 27 * C ^ 4 ≤ (10 : ℝ) ^ 28 := by
        have h1 : C ^ 4 ≤ (6 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hC.le hC65 4
        have h2 : (10 : ℝ) ^ 27 * (6 / 5 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 28 := by norm_num
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
      have hp_lt : (P.p : ℝ) < (10 : ℝ) ^ (28 + 3 * ks) := by
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ (3 * ks) := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ ks) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ (3 * ks) := by rw [← pow_mul, mul_comm]
        rw [show 9 - 8 = 1 by decide, pow_one] at hbd
        calc (P.p : ℝ) < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := hbd
          _ ≤ (10 : ℝ) ^ 28 * (10 : ℝ) ^ (3 * ks) :=
              mul_le_mul hC4 hs3 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (28 + 3 * ks) := (pow_add _ _ _).symm
      have hn_lt : (n : ℝ) < (10 : ℝ) ^ Nexp := by
        have hexp : 27 * (28 + 3 * ks) ≤ Nexp := by dsimp only [ks, Nexp]; decide
        calc (n : ℝ) < (P.p : ℝ) ^ 27 := hn_lt_p3a
          _ < ((10 : ℝ) ^ (28 + 3 * ks)) ^ 27 := pow_lt_pow_left₀ hp_lt (by positivity) (by decide)
          _ = (10 : ℝ) ^ (27 * (28 + 3 * ks)) := by rw [← pow_mul, mul_comm]
          _ ≤ (10 : ℝ) ^ Nexp := pow_le_pow_right₀ (by norm_num) hexp
      exact lt_asymm hn_gt hn_lt
    · exact hsub_close 13 1 6448717941 h13 (by decide) (by decide)
        (by simpa only [pow_one] using hs_bd) hC_bd (by dsimp only [Nexp]; decide)
    · exact hsub_close 17 2 7397058816 h17 (by decide) (by decide) hs_bd hC_bd
        (by dsimp only [Nexp]; decide)
    · exact hsub_close 21 3 7984126977 h21 (by decide) (by decide) hs_bd hC_bd
        (by dsimp only [Nexp]; decide)
    · exact hsub_close 41 8 9201219505 h41 (by decide) (by decide) hs_bd hC_bd
        (by dsimp only [Nexp]; decide)
    · -- `13 ≤ P.α, s ≤ 10 ^ (20 * 10 ^ 9), C ≤ 10 ^ 9`
      set ks : ℕ := 20 * 10 ^ 9
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hbase_lt : (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ (63 + 3 * ks) := by
        have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 36 := by
          calc C ^ 4 ≤ ((10 : ℝ) ^ 9) ^ 4 := pow_le_pow_left₀ hC.le hC9 4
            _ = (10 : ℝ) ^ 36 := by rw [← pow_mul]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ (3 * ks) := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ ks) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ (3 * ks) := by rw [← pow_mul, mul_comm]
        calc (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := hpow4 (by omega)
          _ ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ 36 * (10 : ℝ) ^ (3 * ks) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (63 + 3 * ks) := by rw [← pow_add, ← pow_add]
      have hn5_lt : (n : ℝ) ^ 5 < (10 : ℝ) ^ (5 * Nexp) := by
        have hexp : 39 * (63 + 3 * ks) ≤ 5 * Nexp := by dsimp only [ks, Nexp]; decide
        calc (n : ℝ) ^ 5 < ((P.p : ℝ) ^ (3 * P.α)) ^ 5 :=
              pow_lt_pow_left₀ hn_lt_p3a (Nat.cast_nonneg _) (by decide)
          _ = (P.p : ℝ) ^ (15 * P.α) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (P.p : ℝ) ^ (39 * (P.α - 8)) := pow_le_pow_right₀ hp_ge1 (by omega)
          _ = ((P.p : ℝ) ^ (P.α - 8)) ^ 39 := by rw [← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ (63 + 3 * ks)) ^ 39 := pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
          _ = (10 : ℝ) ^ (39 * (63 + 3 * ks)) := by rw [← pow_mul, mul_comm]
          _ ≤ (10 : ℝ) ^ (5 * Nexp) := pow_le_pow_right₀ (by norm_num) hexp
      have hn5_gt : (10 : ℝ) ^ (5 * Nexp) < (n : ℝ) ^ 5 := by
        calc (10 : ℝ) ^ (5 * Nexp) = ((10 : ℝ) ^ Nexp) ^ 5 := by rw [← pow_mul, mul_comm]
          _ < (n : ℝ) ^ 5 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn5_lt hn5_gt
    · -- `17 ≤ P.α, s ≤ 10 ^ (28 * 10 ^ 9), C ≤ 10 ^ 9`
      set ks : ℕ := 28 * 10 ^ 9
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hbase_lt : (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ (63 + 3 * ks) := by
        have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 36 := by
          calc C ^ 4 ≤ ((10 : ℝ) ^ 9) ^ 4 := pow_le_pow_left₀ hC.le hC9 4
            _ = (10 : ℝ) ^ 36 := by rw [← pow_mul]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ (3 * ks) := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ ks) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ (3 * ks) := by rw [← pow_mul, mul_comm]
        calc (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := hpow4 (by omega)
          _ ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ 36 * (10 : ℝ) ^ (3 * ks) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (63 + 3 * ks) := by rw [← pow_add, ← pow_add]
      have hn3_lt : (n : ℝ) ^ 3 < (10 : ℝ) ^ (3 * Nexp) := by
        have hexp : 17 * (63 + 3 * ks) ≤ 3 * Nexp := by dsimp only [ks, Nexp]; decide
        calc (n : ℝ) ^ 3 < ((P.p : ℝ) ^ (3 * P.α)) ^ 3 :=
              pow_lt_pow_left₀ hn_lt_p3a (Nat.cast_nonneg _) (by decide)
          _ = (P.p : ℝ) ^ (9 * P.α) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (P.p : ℝ) ^ (17 * (P.α - 8)) := pow_le_pow_right₀ hp_ge1 (by omega)
          _ = ((P.p : ℝ) ^ (P.α - 8)) ^ 17 := by rw [← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ (63 + 3 * ks)) ^ 17 := pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
          _ = (10 : ℝ) ^ (17 * (63 + 3 * ks)) := by rw [← pow_mul, mul_comm]
          _ ≤ (10 : ℝ) ^ (3 * Nexp) := pow_le_pow_right₀ (by norm_num) hexp
      have hn3_gt : (10 : ℝ) ^ (3 * Nexp) < (n : ℝ) ^ 3 := by
        calc (10 : ℝ) ^ (3 * Nexp) = ((10 : ℝ) ^ Nexp) ^ 3 := by rw [← pow_mul, mul_comm]
          _ < (n : ℝ) ^ 3 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn3_lt hn3_gt
  · -- Branch 2: Repunit Tier C (`g = 1`, `1 + 3 ^ L = 4 * P.s * P.v ^ 2`)
    obtain ⟨_, hL7, _, _, h4sv2, _, _, _⟩ :=
      one_restrained_q0_three_tier_C_failure_repunit_anatomy hodd hperf h1r P hp_dvd hfail
    set e₃ : ℕ := P.m.factorization 3
    set L : ℕ := 2 * e₃ + 1
    have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
    have hv3_eq : n.factorization 3 = 2 * e₃ := params_fac_n_eq_two_m_ork P h3_ne_p
    have hL_oz : 23 * 10 ^ 9 ≤ L := by dsimp only [L]; omega
    set c : ℕ := 4 * (P.s * P.v ^ 2)
    have hsum : 1 + 3 ^ L = c := by dsimp only [c]; omega
    have hcop : Nat.Coprime 1 (3 ^ L) := Nat.coprime_one_left _
    set q3 : ℕ := 23 * 10 ^ 9 / 109
    set E3 : ℕ := 52 * q3
    have hc_gt : (10 : ℝ) ^ E3 < (c : ℝ) := by
      have h10_3 : (10 : ℝ) ^ 52 < (3 : ℝ) ^ 109 := by norm_num
      have h109_le : 109 * q3 ≤ L := by dsimp only [q3]; omega
      have h3L_lt_c : (3 : ℝ) ^ L < (c : ℝ) := by
        have hnat : 3 ^ L < c := by omega
        have hcast := (Nat.cast_lt (α := ℝ)).mpr hnat
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      calc (10 : ℝ) ^ E3 = ((10 : ℝ) ^ 52) ^ q3 := by dsimp only [E3]; rw [← pow_mul]
        _ < ((3 : ℝ) ^ 109) ^ q3 := pow_lt_pow_left₀ h10_3 (by positivity) (by dsimp only [q3]; decide)
        _ = (3 : ℝ) ^ (109 * q3) := by rw [← pow_mul]
        _ ≤ (3 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) h109_le
        _ < (c : ℝ) := h3L_lt_c
    have hR_le_nat : radical (1 * 3 ^ L * c) ≤ 6 * P.s * P.v := by
      have hT_pos : 0 < 6 * P.s * P.v := Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos
      refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      rw [one_mul] at hrd
      rcases hrp.dvd_mul.mp hrd with hr3 | hrc
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_trans (hrp.dvd_of_dvd_pow hr3) (by decide : 3 ∣ 6)) P.s) P.v
      · dsimp only [c] at hrc
        rcases hrp.dvd_mul.mp hrc with hr4 | hrsv2
        · have hr2 : r ∣ 2 := hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hr2 (by decide : 2 ∣ 6)) P.s) P.v
        · rcases hrp.dvd_mul.mp hrsv2 with hrs | hrv2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs 6) P.v
          · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) (6 * P.s)
    have hR_sq : (radical (1 * 3 ^ L * c) : ℝ) ^ 2 ≤ 9 * (P.s : ℝ) * (c : ℝ) := by
      have hnat : (radical (1 * 3 ^ L * c)) ^ 2 ≤ 9 * P.s * c := by
        calc (radical (1 * 3 ^ L * c)) ^ 2 ≤ (6 * P.s * P.v) ^ 2 := Nat.pow_le_pow_left hR_le_nat 2
          _ = 9 * P.s * (4 * (P.s * P.v ^ 2)) := by ring
          _ = 9 * P.s * c := rfl
      exact_mod_cast hnat
    have hR_pos : (0 : ℝ) < (radical (1 * 3 ^ L * c) : ℝ) :=
      Nat.cast_pos.mpr (radical_dvd_self (mul_ne_zero (mul_ne_zero one_ne_zero
        (pow_ne_zero L (by decide))) (by omega))).2
    have hc_pos : (0 : ℝ) < (c : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)))
    have hrep_c2 : ∀ (B : ℝ), 0 < B → bakerPrimeProdFactor (1 / 30) (1 / 6) ≤ B →
        (c : ℝ) ^ 2 < 729 * B ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3 := by
      intro B hB_pos hB_le
      have habc := baker_effective_of_pair_ork C hC hBaker (by norm_num) (by norm_num)
        hB_le Nat.zero_lt_one (pow_pos (by decide) L) hsum hcop
      have hpow5 := pow_lt_pow_left₀ habc (by positivity) (by decide : 5 ≠ 0)
      have hR6 : ((radical (1 * 3 ^ L * c) : ℝ) ^ (1 + 1 / 30 + 1 / 6 : ℝ)) ^ (5 : ℕ) =
          ((radical (1 * 3 ^ L * c) : ℝ) ^ 2) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((radical (1 * 3 ^ L * c) : ℝ) ^ _) 5, ← Real.rpow_mul hR_pos.le,
          ← pow_mul]
        have hexp : (1 + 1 / 30 + 1 / 6 : ℝ) * ((5 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
        rw [hexp, Real.rpow_natCast]
      rw [mul_pow, mul_pow, hR6] at hpow5
      have hcomb : (c : ℝ) ^ 2 * (c : ℝ) ^ 3 <
          (729 * B ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3) * (c : ℝ) ^ 3 := by
        calc (c : ℝ) ^ 2 * (c : ℝ) ^ 3 = (c : ℝ) ^ 5 := (pow_add _ _ _).symm
          _ < B ^ 5 * C ^ 5 * ((radical (1 * 3 ^ L * c) : ℝ) ^ 2) ^ 3 := hpow5
          _ ≤ B ^ 5 * C ^ 5 * (9 * (P.s : ℝ) * (c : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_sq 3) (by positivity)
          _ = (729 * B ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3) * (c : ℝ) ^ 3 := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    rcases hTC with ⟨hC65, hs_bd⟩ | ⟨hs_bd, hC_bd⟩ | ⟨hs1, hC_bd⟩
    · -- Subcase 2a: `C ≤ 6/5 ∧ P.s ≤ 10 ^ (723 * 10 ^ 7)` at `(1/30, 1/6)`
      set Bexp : ℕ := 46542533
      set ks : ℕ := 723 * 10 ^ 7
      have hc2_lt : (c : ℝ) ^ 2 < 729 * ((10 : ℝ) ^ Bexp) ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3 :=
        hrep_c2 ((10 : ℝ) ^ Bexp) (by positivity) baker_prime_prod_30_6_lt_ork.le
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ ks := by
        have hcast := (Nat.cast_le (α := ℝ)).mpr hs_bd
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have h729C : 729 * C ^ 5 ≤ (10 : ℝ) ^ 4 := by
        have h1 : C ^ 5 ≤ (6 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ hC.le hC65 5
        have h2 : (729 : ℝ) * (6 / 5) ^ 5 ≤ (10 : ℝ) ^ 4 := by norm_num
        exact le_trans (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
      have hc2_ub : (c : ℝ) ^ 2 < (10 : ℝ) ^ (2 * E3) := by
        have hB5 : ((10 : ℝ) ^ Bexp) ^ 5 = (10 : ℝ) ^ (5 * Bexp) := by rw [← pow_mul, mul_comm]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ (3 * ks) := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ ks) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ (3 * ks) := by rw [← pow_mul, mul_comm]
        have hexp : 4 + 5 * Bexp + 3 * ks ≤ 2 * E3 := by dsimp only [Bexp, ks, E3, q3]; decide
        have hrearr : 729 * ((10 : ℝ) ^ Bexp) ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3 =
            (729 * C ^ 5) * (10 : ℝ) ^ (5 * Bexp) * (P.s : ℝ) ^ 3 := by
          rw [hB5, mul_right_comm (729 : ℝ) ((10 : ℝ) ^ (5 * Bexp)) (C ^ 5)]
        calc (c : ℝ) ^ 2 < (729 * C ^ 5) * (10 : ℝ) ^ (5 * Bexp) * (P.s : ℝ) ^ 3 :=
              hrearr ▸ hc2_lt
          _ ≤ (10 : ℝ) ^ 4 * (10 : ℝ) ^ (5 * Bexp) * (10 : ℝ) ^ (3 * ks) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h729C (by positivity)) hs3
                (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (4 + 5 * Bexp + 3 * ks) := by rw [← pow_add, ← pow_add]
          _ ≤ (10 : ℝ) ^ (2 * E3) := pow_le_pow_right₀ (by norm_num) hexp
      have hc2_lb : (10 : ℝ) ^ (2 * E3) < (c : ℝ) ^ 2 := by
        calc (10 : ℝ) ^ (2 * E3) = ((10 : ℝ) ^ E3) ^ 2 := by rw [← pow_mul, mul_comm]
          _ < (c : ℝ) ^ 2 := pow_lt_pow_left₀ hc_gt (by positivity) (by decide)
      exact lt_asymm hc2_ub hc2_lb
    · -- Subcase 2b: `P.s ≤ 10 ^ 8 ∧ C ≤ 10 ^ (434 * 10 ^ 7)` at `(1/30, 1/6)`
      set Bexp : ℕ := 46542533
      set kC : ℕ := 434 * 10 ^ 7
      have hc2_lt : (c : ℝ) ^ 2 < 729 * ((10 : ℝ) ^ Bexp) ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3 :=
        hrep_c2 ((10 : ℝ) ^ Bexp) (by positivity) baker_prime_prod_30_6_lt_ork.le
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ 8 := by exact_mod_cast hs_bd
      have hc2_ub : (c : ℝ) ^ 2 < (10 : ℝ) ^ (2 * E3) := by
        have hB5 : ((10 : ℝ) ^ Bexp) ^ 5 = (10 : ℝ) ^ (5 * Bexp) := by rw [← pow_mul, mul_comm]
        have hC5 : C ^ 5 ≤ (10 : ℝ) ^ (5 * kC) := by
          calc C ^ 5 ≤ ((10 : ℝ) ^ kC) ^ 5 := pow_le_pow_left₀ hC.le hC_bd 5
            _ = (10 : ℝ) ^ (5 * kC) := by rw [← pow_mul, mul_comm]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ 24 := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ 24 := by rw [← pow_mul]
        have h729 : (729 : ℝ) ≤ (10 : ℝ) ^ 3 := by norm_num
        have hexp : 3 + 5 * Bexp + 5 * kC + 24 ≤ 2 * E3 := by dsimp only [Bexp, kC, E3, q3]; decide
        calc (c : ℝ) ^ 2 < 729 * ((10 : ℝ) ^ Bexp) ^ 5 * C ^ 5 * (P.s : ℝ) ^ 3 := hc2_lt
          _ ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ (5 * Bexp) * (10 : ℝ) ^ (5 * kC) * (10 : ℝ) ^ 24 := by
              rw [hB5]
              exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h729 (by positivity)) hC5
                (by positivity) (by positivity)) hs3 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (3 + 5 * Bexp + 5 * kC + 24) := by rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ (10 : ℝ) ^ (2 * E3) := pow_le_pow_right₀ (by norm_num) hexp
      have hc2_lb : (10 : ℝ) ^ (2 * E3) < (c : ℝ) ^ 2 := by
        calc (10 : ℝ) ^ (2 * E3) = ((10 : ℝ) ^ E3) ^ 2 := by rw [← pow_mul, mul_comm]
          _ < (c : ℝ) ^ 2 := pow_lt_pow_left₀ hc_gt (by positivity) (by decide)
      exact lt_asymm hc2_ub hc2_lb
    · -- Subcase 2c: `P.s = 1 ∧ C ≤ 10 ^ (273 * 10 ^ 7)` at `(1/4, 1/4)` (`≤ 20381853`)
      set kC : ℕ := 273 * 10 ^ 7
      have habc := baker_effective_of_pair_ork C hC hBaker (by norm_num) (by norm_num)
        baker_prime_prod_quarter_quarter_cert.2 Nat.zero_lt_one (pow_pos (by decide) L) hsum hcop
      have hc_lt : (c : ℝ) < (20381853 : ℝ) ^ 4 * 729 * C ^ 4 := by
        have hpow4 := pow_lt_pow_left₀ habc (by positivity) (by decide : 4 ≠ 0)
        have hR6 : ((radical (1 * 3 ^ L * c) : ℝ) ^ (1 + 1 / 4 + 1 / 4 : ℝ)) ^ (4 : ℕ) =
            ((radical (1 * 3 ^ L * c) : ℝ) ^ 2) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((radical (1 * 3 ^ L * c) : ℝ) ^ _) 4, ← Real.rpow_mul hR_pos.le,
            ← pow_mul]
          have hexp : (1 + 1 / 4 + 1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
          rw [hexp, Real.rpow_natCast]
        rw [mul_pow, mul_pow, hR6] at hpow4
        rw [hs1, Nat.cast_one, mul_one] at hR_sq
        have hcomb : (c : ℝ) * (c : ℝ) ^ 3 < ((20381853 : ℝ) ^ 4 * 729 * C ^ 4) * (c : ℝ) ^ 3 := by
          calc (c : ℝ) * (c : ℝ) ^ 3 = (c : ℝ) ^ 4 := by ring
            _ < (20381853 : ℝ) ^ 4 * C ^ 4 * ((radical (1 * 3 ^ L * c) : ℝ) ^ 2) ^ 3 := hpow4
            _ ≤ (20381853 : ℝ) ^ 4 * C ^ 4 * (9 * (c : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_sq 3) (by positivity)
            _ = ((20381853 : ℝ) ^ 4 * 729 * C ^ 4) * (c : ℝ) ^ 3 := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hc_ub : (c : ℝ) < (10 : ℝ) ^ E3 := by
        have hcoef : (20381853 : ℝ) ^ 4 * 729 ≤ (10 : ℝ) ^ 33 := by norm_num
        have hC4 : C ^ 4 ≤ (10 : ℝ) ^ (4 * kC) := by
          calc C ^ 4 ≤ ((10 : ℝ) ^ kC) ^ 4 := pow_le_pow_left₀ hC.le hC_bd 4
            _ = (10 : ℝ) ^ (4 * kC) := by rw [← pow_mul, mul_comm]
        have hexp : 33 + 4 * kC ≤ E3 := by dsimp only [kC, E3, q3]; decide
        calc (c : ℝ) < ((20381853 : ℝ) ^ 4 * 729) * C ^ 4 := hc_lt
          _ ≤ (10 : ℝ) ^ 33 * (10 : ℝ) ^ (4 * kC) :=
              mul_le_mul hcoef hC4 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (33 + 4 * kC) := (pow_add _ _ _).symm
          _ ≤ (10 : ℝ) ^ E3 := pow_le_pow_right₀ (by norm_num) hexp
      exact lt_asymm hc_gt hc_ub

/-! ### Block 7 — Anti-Spoof Filter (`descartesSpoof` & Local `p = 73, α = 17` Witness) -/

/-- Anti-spoof filter on Descartes' spoof `N = 198585576189 = 3²·7²·11²·13²·19²·61`:
verifies `¬ Nat.Perfect N`, `IsOneRestrained N` (0 primes have exponent `≥ 4`),
`¬ (3 ^ 4 ∣ N)` (violating Ochem–Zelinsky `q₀ = 3`), `22021 = 19 ^ 2 * 61`,
`σ 1 (3 ^ 8) = 13 * 757`, and the valid `9 ∣ α + 1` local witness `(p = 73, α = 17)`. -/
theorem descartesSpoof_one_restrained_kill_filter :
    let N : ℕ := 198585576189
    ¬ Nat.Perfect N ∧ IsOneRestrained N ∧ ¬ (3 ^ 4 ∣ N) ∧
    22021 = 19 ^ 2 * 61 ∧ σ 1 (3 ^ 8) = 13 * 757 ∧
    (Nat.Prime 73 ∧ 73 % 12 = 1 ∧ 17 % 4 = 1 ∧ 9 ∣ 17 + 1) := by
  intro N
  have hnp : ¬ Nat.Perfect N := descartesSpoof_one_restrained_attack_filter.2.2.2.1
  have hpf : N.primeFactors = {3, 7, 11, 13, 19, 61} := by
    dsimp only [N]
    rw [← descartesSpoofNat_eq]
    exact descartesSpoofNat_primeFactors
  have h1r : IsOneRestrained N := by
    unfold IsOneRestrained
    have hempty : (N.primeFactors.filter fun q ↦ Even (N.factorization q) ∧ 4 ≤ N.factorization q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq ⟨_, h4⟩
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hd4 : q ^ 4 ∣ N := (hq_pr.pow_dvd_iff_le_factorization (by decide : N ≠ 0)).mpr h4
      rw [hpf] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hd4 <;> decide
    rw [hempty, Finset.card_empty]
    decide
  have hσ38 : σ 1 (3 ^ 8) = 13 * 757 := by
    rw [sigma_one_prime_pow Nat.prime_three 8]; decide
  exact ⟨hnp, h1r, by decide, by decide, hσ38, ⟨by norm_num, by decide, by decide, by decide⟩⟩

end Strategy.Proofs
