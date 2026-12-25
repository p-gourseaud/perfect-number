module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RadicalWallHalfJointRadical
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General Lock B (`α ≥ 5`) — Dris Uniform Escape under `JointRadicalBound` & 0-`Poly` `1 - ε` `hdom` Upgrade

Formalizes Front 3B in Lean `v4.37.0` + Mathlib `v4.37.0` (completely proved, standard Lean
foundations only, no new global typeclass instances [`IMP-06`], strictly anti-`IMP-12`):

- **Block 0**: Self-contained private structural helpers (`vsq_lbgd`, `W_lbgd`,
  `km_dvd_W_and_vsq_abc_lbgd`, `non_sqfree_s_preimages_pow_lt_vsq6_lbgd`).
- **Block 1 (0-`Poly` General-`α` Results under `EffectiveABC` ALONE)**:
  - `lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc`: upgrades `266 / 291` to `1 - ε`
    asymptotically for every `ε > 0`;
  - `lock_b_all_alpha_mod3_eq2_uniform_kill_abc`: uniform 0-`Poly` kill
    `(P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79` for ALL
    `5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.p % 3 = 2`;
  - `lock_b_fixed_alpha_surplus_preimages_empty_of_effective_abc`: fixed-`α₀ ≥ 5` elimination of
    all surplus preimages `eulerPreimagesSurplus P = ∅` (handling `P.p = 5` explicitly).
- **Block 2 (Flagship Uniform-in-`p` Dris Escape under `JointRadicalBound` + `EffectiveABC`)**:
  - `lock_b_dris_uniform_escape_of_joint_radical`: forces `K₀ < P.α`, `K₀ < |S_1^s|`,
    `K₀ < ω(P.s)`, and `v_p(σ(q²)) < P.α / max(2 K₀, 200)` off a unified fixed family of nonzero
    polynomials covering Block 4 at `δ`, Block 4 at `δ'`, and `α = 5`.
- **Block 3**: Anti-spoof filter on `descartesSpoof` & Oracle-2 boundary witnesses.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Block 0 — Self-Contained Private Helpers (`_lbgd`) -/

private def vsq_lbgd {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.v * Nat.gcd P.s P.v * (P.v / radical P.v)

private def W_lbgd {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  P.u * Nat.gcd P.s P.v * (P.v / radical P.v)

private theorem m_pos_lbgd {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem p_ge_five_lbgd {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have := P.hp_prime.two_le; have := P.hp4; omega

private theorem sqfree_fac_le_one_lbgd {s : ℕ} (hs : Squarefree s) (q : ℕ) :
    s.factorization q ≤ 1 := by
  by_cases hq : q.Prime
  · by_contra hgt
    have h2 : 2 ≤ s.factorization q := by omega
    have hdvd2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
    exact hq.not_isUnit (hs q (by simpa only [sq] using hdvd2))
  · rw [Nat.factorization_eq_zero_of_not_prime s hq]; exact Nat.zero_le 1

private theorem factorization_radical_lbgd (x q : ℕ) :
    (radical x).factorization q = if q ∈ x.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply (fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  split_ifs with hq
  · have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [Finset.sum_eq_single q]
    · rw [hq_pr.factorization_self]
    · intro r hr hrne
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      rw [hr_pr.factorization, Finsupp.single_eq_of_ne hrne.symm]
    · intro hnot; exact absurd hq hnot
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrne : r ≠ q := fun h ↦ hq (h ▸ hr)
    rw [hr_pr.factorization, Finsupp.single_eq_of_ne hrne.symm]

private theorem factorization_div_radical_lbgd {x : ℕ} (hx : 0 < x) (q : ℕ) :
    (x / radical x).factorization q = x.factorization q - 1 := by
  obtain ⟨hdvd, hrad_pos⟩ := radical_dvd_self hx.ne'
  have hdiv_pos : 0 < x / radical x := Nat.div_pos (Nat.le_of_dvd hx hdvd) hrad_pos
  have hmul : radical x * (x / radical x) = x := Nat.mul_div_cancel' hdvd
  have hfac := congrArg (fun k ↦ k.factorization q) hmul
  rw [Nat.factorization_mul hrad_pos.ne' hdiv_pos.ne', add_apply,
    factorization_radical_lbgd x q] at hfac
  split_ifs at hfac with hq
  · omega
  · have hxq0 : x.factorization q = 0 := by
      by_contra hne
      exact hq (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
    omega

private theorem radical_dvd_of_prime_dvd_lbgd {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ∣ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ ?_
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  exact dvd_trans hdvd (radical_dvd_self hM.ne').1

private theorem prod_pow_dvd_of_prime_pow_dvd_lbgd {M : ℕ} (T : Finset ℕ) (f : ℕ → ℕ)
    (hT_pr : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | @insert q s hqs ih =>
    have hq_pr : q.Prime := hT_pr q (Finset.mem_insert_self q s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hT_pr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes hq_pr (hs_pr r hr)).mpr fun h ↦ hqs (h ▸ hr)).pow _ _
    rw [Finset.prod_insert hqs]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
      (ih hs_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem u_lt_two_v_lbgd {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    P.u < 2 * P.v := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hpα_lt : P.p ^ P.α < 2 * P.s * P.v ^ 2 := by
    rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
    have h0 : 0 < ∑ i ∈ Finset.range P.α, P.p ^ i :=
      Finset.sum_pos (fun j _ ↦ pow_pos P.hp_prime.pos j) ⟨0, Finset.mem_range.mpr hα1⟩
    omega
  have hmul : (P.s * P.v) * P.u < (P.s * P.v) * (2 * P.v) := by
    have hm_eq : (P.s * P.v) * P.u = P.m := by dsimp only [OddPerfectParams.m]; ring
    rw [hm_eq]
    calc P.m < P.p ^ P.α := hm_lt
      _ < 2 * P.s * P.v ^ 2 := hpα_lt
      _ = (P.s * P.v) * (2 * P.v) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem n_lt_p_pow_three_alpha_lbgd {n : ℕ} (P : OddPerfectParams n)
    (hm_lt : P.m < P.p ^ P.α) : n < P.p ^ (3 * P.α) := by
  calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
            (pow_pos P.hp_prime.pos _)
    _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem km_dvd_W_pure_lbgd {n : ℕ} (P : OddPerfectParams n) :
    0 < vsq_lbgd P ∧ 0 < W_lbgd P ∧ (P.m / radical P.m) ∣ W_lbgd P ∧
    (P.m < P.p ^ P.α → W_lbgd P < 2 * vsq_lbgd P ∧ 2 * (P.m / radical P.m) < 4 * vsq_lbgd P) := by
  have hm_pos : 0 < P.m := m_pos_lbgd P
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left _ P.hs_pos
  obtain ⟨hradv_dvd, hradv_pos⟩ := radical_dvd_self P.hv_pos.ne'
  obtain ⟨hradm_dvd, hradm_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKv_pos : 0 < P.v / radical P.v := Nat.div_pos (Nat.le_of_dvd P.hv_pos hradv_dvd) hradv_pos
  have hKm_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hradm_dvd) hradm_pos
  have hvsq_pos : 0 < vsq_lbgd P := Nat.mul_pos (Nat.mul_pos P.hv_pos hg_pos) hKv_pos
  have hW_pos : 0 < W_lbgd P := Nat.mul_pos (Nat.mul_pos P.hu_pos hg_pos) hKv_pos
  have hKm_dvd_W : (P.m / radical P.m) ∣ W_lbgd P := by
    rw [← Nat.factorization_le_iff_dvd hKm_pos.ne' hW_pos.ne']
    intro q
    rw [factorization_div_radical_lbgd hm_pos q]
    have hm_fac : P.m.factorization q =
        P.s.factorization q + P.u.factorization q + P.v.factorization q := by
      dsimp only [OddPerfectParams.m]
      rw [Nat.factorization_mul (Nat.mul_pos P.hs_pos P.hu_pos).ne' P.hv_pos.ne',
        Nat.factorization_mul P.hs_pos.ne' P.hu_pos.ne']
      simp only [add_apply]
    have hW_fac : (W_lbgd P).factorization q =
        P.u.factorization q + min (P.s.factorization q) (P.v.factorization q) +
          (P.v.factorization q - 1) := by
      dsimp only [W_lbgd]
      rw [Nat.factorization_mul (Nat.mul_pos P.hu_pos hg_pos).ne' hKv_pos.ne',
        Nat.factorization_mul P.hu_pos.ne' hg_pos.ne',
        Nat.factorization_gcd P.hs_pos.ne' P.hv_pos.ne']
      simp only [add_apply, Finsupp.inf_apply]
      rw [factorization_div_radical_lbgd P.hv_pos q]
    have hs1 : P.s.factorization q ≤ 1 := sqfree_fac_le_one_lbgd P.hs_squarefree q
    rw [hm_fac, hW_fac]
    omega
  refine ⟨hvsq_pos, hW_pos, hKm_dvd_W, fun hm_lt ↦ ?_⟩
  have hu_lt : P.u < 2 * P.v := u_lt_two_v_lbgd P hm_lt
  have hW_lt : W_lbgd P < 2 * vsq_lbgd P := by
    dsimp only [W_lbgd, vsq_lbgd]
    have h1 : P.u * Nat.gcd P.s P.v < (2 * P.v) * Nat.gcd P.s P.v :=
      Nat.mul_lt_mul_of_pos_right hu_lt hg_pos
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hKv_pos
    linarith
  have hKm_le_W : P.m / radical P.m ≤ W_lbgd P := Nat.le_of_dvd hW_pos hKm_dvd_W
  exact ⟨hW_lt, by omega⟩

private theorem km_dvd_W_and_vsq_abc_lbgd
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) :
    0 < vsq_lbgd P ∧
    0 < W_lbgd P ∧
    (P.m / radical P.m) ∣ W_lbgd P ∧
    (P.m < P.p ^ P.α → W_lbgd P < 2 * vsq_lbgd P ∧ 2 * (P.m / radical P.m) < 4 * vsq_lbgd P) ∧
    (∀ N : ℕ, 1 ≤ N →
      ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) <
        K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) := by
  obtain ⟨hvsq_pos, hW_pos, hKm_dvd_W, hlockb_lt⟩ := km_dvd_W_pure_lbgd P
  have hg_pos : 0 < Nat.gcd P.s P.v := Nat.gcd_pos_of_pos_left _ P.hs_pos
  obtain ⟨hradv_dvd, hradv_pos⟩ := radical_dvd_self P.hv_pos.ne'
  have hvsq_abc : ∀ N : ℕ, 1 ≤ N →
      ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) <
        K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2) := by
    intro N hN1
    obtain ⟨heq_abc, hcop_abc⟩ := euler_abc_equation n P
    have hp5 : 5 ≤ P.p := p_ge_five_lbgd P
    set b : ℕ := 2 * (P.p - 1) * P.s * P.v ^ 2
    have hb_pos : 0 < b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos) (pow_pos P.hv_pos 2)
    set R : ℕ := radical (1 * b * P.p ^ (P.α + 1))
    set g : ℕ := Nat.gcd P.s P.v
    have hg_dvd_s : g ∣ P.s := Nat.gcd_dvd_left P.s P.v
    have hg_dvd_v : g ∣ P.v := Nat.gcd_dvd_right P.s P.v
    set M : ℕ := ((P.p - 1) / 2) * (P.s / g) * radical P.v * P.p
    have hhalf_pos : 0 < (P.p - 1) / 2 := by have := P.hp4; omega
    have hsg_pos : 0 < P.s / g := Nat.div_pos (Nat.le_of_dvd P.hs_pos hg_dvd_s) hg_pos
    have hM_pos : 0 < M :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hhalf_pos hsg_pos) hradv_pos) P.hp_prime.pos
    have hR_dvd_M : R ∣ M := by
      refine radical_dvd_of_prime_dvd_lbgd hM_pos fun r hr hdvd ↦ ?_
      have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := by have := P.hp4; omega
      have hp1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
      have hr_radv : ∀ h : r ∣ P.v, r ∣ radical P.v := fun hv ↦ by
        unfold radical
        exact Finset.dvd_prod_of_mem (fun q ↦ q) (Nat.mem_primeFactors.mpr ⟨hr, hv, P.hv_pos.ne'⟩)
      rw [one_mul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hrb | hrp
      · rcases hr.dvd_mul.mp hrb with hr1 | hrv2
        · rcases hr.dvd_mul.mp hr1 with hr2 | hrs
          · rcases hr.dvd_mul.mp hr2 with hr_two | hr_pm1
            · have hr_half : r ∣ (P.p - 1) / 2 := dvd_trans hr_two h2_dvd_half
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_half _) _) _
            · rw [hp1_eq] at hr_pm1
              have hr_half : r ∣ (P.p - 1) / 2 := by
                rcases hr.dvd_mul.mp hr_pm1 with h2 | hh
                · exact dvd_trans h2 h2_dvd_half
                · exact hh
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr_half _) _) _
          · by_cases hrv : r ∣ P.v
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_radv hrv) _) _
            · have hrg : ¬ (r ∣ g) := fun h ↦ hrv (dvd_trans h hg_dvd_v)
              have hrs_eq : g * (P.s / g) = P.s := Nat.mul_div_cancel' hg_dvd_s
              rw [← hrs_eq] at hrs
              have hrsg : r ∣ P.s / g := (hr.dvd_mul.mp hrs).resolve_left hrg
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrsg _) _) _
        · have hrv : r ∣ P.v := hr.dvd_of_dvd_pow hrv2
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_radv hrv) _) _
      · have hr_p : r ∣ P.p := hr.dvd_of_dvd_pow hrp
        exact dvd_mul_of_dvd_right hr_p _
    have hR_le_M : R ≤ M := Nat.le_of_dvd hM_pos hR_dvd_M
    have h4vsqR_lt : 4 * vsq_lbgd P * R < P.p ^ (P.α + 2) := by
      have hp1_eq : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
      have hsg_eq : g * (P.s / g) = P.s := Nat.mul_div_cancel' hg_dvd_s
      have hKv_eq : radical P.v * (P.v / radical P.v) = P.v := Nat.mul_div_cancel' hradv_dvd
      have hprod_eq : 4 * vsq_lbgd P * M = b * P.p := by
        dsimp only [vsq_lbgd, M, b]
        calc 4 * (P.v * g * (P.v / radical P.v)) * (((P.p - 1) / 2) * (P.s / g) * radical P.v * P.p)
            = 2 * (2 * ((P.p - 1) / 2)) * (g * (P.s / g)) *
                (P.v * (radical P.v * (P.v / radical P.v))) * P.p := by ring
          _ = 2 * (P.p - 1) * P.s * (P.v * P.v) * P.p := by rw [hp1_eq, hsg_eq, hKv_eq]
          _ = 2 * (P.p - 1) * P.s * P.v ^ 2 * P.p := by ring
      have hb_lt : b < P.p ^ (P.α + 1) := by dsimp only [b]; omega
      calc 4 * vsq_lbgd P * R ≤ 4 * vsq_lbgd P * M := Nat.mul_le_mul_left _ hR_le_M
        _ = b * P.p := hprod_eq
        _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hb_lt P.hp_prime.pos
        _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
    have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    obtain ⟨hK_pos, hK_bound⟩ := hABC (1 / (N : ℝ)) hε
    have habc_raw := hK_bound 1 b (P.p ^ (P.α + 1)) Nat.zero_lt_one hb_pos heq_abc hcop_abc
    have habc_N : ((P.p ^ (P.α + 1) : ℕ) : ℝ) ^ N <
        (K (1 / (N : ℝ)) * (R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N :=
      pow_lt_pow_left₀ habc_raw (by positivity) (by omega)
    have hR_pow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ N = (R : ℝ) ^ (N + 1) := by
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_natCast ((R : ℝ) ^ _) N, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, hR_pow, Nat.cast_pow, ← pow_mul] at habc_N
    have h4vsqR_real : ((4 * vsq_lbgd P : ℕ) : ℝ) * (R : ℝ) < (P.p : ℝ) ^ (P.α + 2) := by
      have hcast : ((4 * vsq_lbgd P * R : ℕ) : ℝ) < ((P.p ^ (P.α + 2) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr h4vsqR_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hmul_lt : ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((P.α + 1) * N) <
        (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) * (P.p : ℝ) ^ ((P.α + 1) * N) := by
      calc ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ ((P.α + 1) * N)
          < ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) * (K (1 / (N : ℝ)) ^ N * (R : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left habc_N (by positivity)
        _ = K (1 / (N : ℝ)) ^ N * (((4 * vsq_lbgd P : ℕ) : ℝ) * (R : ℝ)) ^ (N + 1) := by
            rw [mul_pow]; ring
        _ < K (1 / (N : ℝ)) ^ N * ((P.p : ℝ) ^ (P.α + 2)) ^ (N + 1) :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h4vsqR_real (by positivity) (by omega))
              (by positivity)
        _ = (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) * (P.p : ℝ) ^ ((P.α + 1) * N) := by
            rw [← pow_mul, mul_assoc, ← pow_add]
            congr 2; ring
    exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
  exact ⟨hvsq_pos, hW_pos, hKm_dvd_W, hlockb_lt, hvsq_abc⟩

private theorem non_sqfree_s_preimages_pow_lt_vsq6_lbgd
    {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    P.p ^ eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P) <
      (4 * vsq_lbgd P) ^ 6 := by
  obtain ⟨hvsq_pos, hW_pos, hKm_dvd_W, hW_lt_fn⟩ := km_dvd_W_pure_lbgd P
  have hW_lt : W_lbgd P < 2 * vsq_lbgd P := (hW_lt_fn hm_lt).1
  have hm_pos : 0 < P.m := m_pos_lbgd P
  set Srem : Finset ℕ := eulerPreimages P \ eulerPreimagesSqfreeS P
  set T₁ : Finset ℕ := Srem.filter (fun q ↦ 2 ≤ P.m.factorization q ∨ q ∣ P.u)
  set T₂ : Finset ℕ := Srem.filter (fun q ↦ ¬ (2 ≤ P.m.factorization q ∨ q ∣ P.u))
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : T₁ ∪ T₂ = Srem := by
    ext q
    simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter]
    by_cases hq : 2 ≤ P.m.factorization q ∨ q ∣ P.u
    · simp only [hq, not_true_eq_false, and_false, or_false, and_true]
    · simp only [hq, not_false_eq_true, and_false, false_or, and_true]
  have hval_split :
      eulerPreimagesValSum P Srem = eulerPreimagesValSum P T₁ + eulerPreimagesValSum P T₂ := by
    unfold eulerPreimagesValSum
    rw [← hunion, Finset.sum_union hdisj]
  have hSrem_sub : Srem ⊆ P.m.primeFactors :=
    Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)
  have hT₁_sub : T₁ ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) hSrem_sub
  have hT₂_sub : T₂ ⊆ P.m.primeFactors := Finset.Subset.trans (Finset.filter_subset _ _) hSrem_sub
  -- Bound on T₁: P.p ^ A(T₁) < (4 * vsq_lbgd P) ^ 4
  have hT₁_dvd : (∏ q ∈ T₁, q ^ P.m.factorization q) ∣ W_lbgd P ^ 2 := by
    refine prod_pow_dvd_of_prime_pow_dvd_lbgd T₁ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hT₁_sub hq)) fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hT₁_sub hq)
    have hq_cond : 2 ≤ P.m.factorization q ∨ q ∣ P.u := (Finset.mem_filter.mp hq).2
    have hW2_pos : 0 < W_lbgd P ^ 2 := pow_pos hW_pos 2
    rw [hq_pr.pow_dvd_iff_le_factorization hW2_pos.ne', Nat.factorization_pow, smul_apply,
      smul_eq_mul]
    rcases hq_cond with he2 | hqu
    · have hKm_pos : 0 < P.m / radical P.m :=
        Nat.div_pos (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1)
          (radical_dvd_self hm_pos.ne').2
      have hfac_le := (Nat.factorization_le_iff_dvd hKm_pos.ne' hW_pos.ne').mpr hKm_dvd_W q
      rw [factorization_div_radical_lbgd hm_pos q] at hfac_le
      omega
    · by_cases he2 : 2 ≤ P.m.factorization q
      · have hKm_pos : 0 < P.m / radical P.m :=
          Nat.div_pos (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1)
            (radical_dvd_self hm_pos.ne').2
        have hfac_le := (Nat.factorization_le_iff_dvd hKm_pos.ne' hW_pos.ne').mpr hKm_dvd_W q
        rw [factorization_div_radical_lbgd hm_pos q] at hfac_le
        omega
      · have hqu_W : q ∣ W_lbgd P := by
          dsimp only [W_lbgd]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqu _) _
        have hW1 : 1 ≤ (W_lbgd P).factorization q :=
          (hq_pr.dvd_iff_one_le_factorization hW_pos.ne').mp hqu_W
        omega
  have hT₁_bound : P.p ^ eulerPreimagesValSum P T₁ < (4 * vsq_lbgd P) ^ 4 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P T₁ hT₁_sub).2
    have hle : (∏ q ∈ T₁, q ^ P.m.factorization q) ≤ W_lbgd P ^ 2 :=
      Nat.le_of_dvd (pow_pos hW_pos 2) hT₁_dvd
    have hW4_lt : W_lbgd P ^ 4 < (2 * vsq_lbgd P) ^ 4 := Nat.pow_lt_pow_left hW_lt (by decide)
    calc P.p ^ eulerPreimagesValSum P T₁
        < 2 * (∏ q ∈ T₁, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * (W_lbgd P ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
      _ = 2 * W_lbgd P ^ 4 := by ring
      _ < 2 * (2 * vsq_lbgd P) ^ 4 := Nat.mul_lt_mul_of_pos_left hW4_lt (by decide)
      _ = 32 * vsq_lbgd P ^ 4 := by ring
      _ ≤ 256 * vsq_lbgd P ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (4 * vsq_lbgd P) ^ 4 := by ring
  -- Bound on T₂: P.p ^ A(T₂) < (4 * vsq_lbgd P) ^ 2
  have hT₂_dvd : (∏ q ∈ T₂, q ^ P.m.factorization q) ∣ vsq_lbgd P := by
    refine prod_pow_dvd_of_prime_pow_dvd_lbgd T₂ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hT₂_sub hq)) fun q hq ↦ ?_
    have hq_rem : q ∈ Srem := (Finset.mem_filter.mp hq).1
    have hq_neg : ¬ (2 ≤ P.m.factorization q ∨ q ∣ P.u) := (Finset.mem_filter.mp hq).2
    have hq_sp : q ∈ eulerPreimages P := (Finset.mem_sdiff.mp hq_rem).1
    have hq_not_1s : q ∉ eulerPreimagesSqfreeS P := (Finset.mem_sdiff.mp hq_rem).2
    have hqm : q ∈ P.m.primeFactors := hT₂_sub hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1_ge : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have he1 : P.m.factorization q = 1 := by omega
    have hndvd_u : ¬ (q ∣ P.u) := fun h ↦ hq_neg (Or.inr h)
    have hndvd_s : ¬ (q ∣ P.s) := fun h ↦
      hq_not_1s (Finset.mem_filter.mpr ⟨hq_sp, h, he1⟩)
    have hq_dvd_m : q ∣ P.s * P.u * P.v := Nat.dvd_of_mem_primeFactors hqm
    have hq_dvd_v : q ∣ P.v := by
      rcases hq_pr.dvd_mul.mp hq_dvd_m with hsu | hv
      · rcases hq_pr.dvd_mul.mp hsu with hs | hu
        · exact absurd hs hndvd_s
        · exact absurd hu hndvd_u
      · exact hv
    rw [he1, pow_one]
    dsimp only [vsq_lbgd]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_dvd_v _) _
  have hT₂_bound : P.p ^ eulerPreimagesValSum P T₂ < (4 * vsq_lbgd P) ^ 2 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P T₂ hT₂_sub).2
    have hle : (∏ q ∈ T₂, q ^ P.m.factorization q) ≤ vsq_lbgd P :=
      Nat.le_of_dvd hvsq_pos hT₂_dvd
    have hvsq2_pos : 0 < vsq_lbgd P ^ 2 := pow_pos hvsq_pos 2
    calc P.p ^ eulerPreimagesValSum P T₂
        < 2 * (∏ q ∈ T₂, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * vsq_lbgd P ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
      _ < 16 * vsq_lbgd P ^ 2 := by omega
      _ = (4 * vsq_lbgd P) ^ 2 := by ring
  rw [hval_split, pow_add]
  calc P.p ^ eulerPreimagesValSum P T₁ * P.p ^ eulerPreimagesValSum P T₂
      < (4 * vsq_lbgd P) ^ 4 * (4 * vsq_lbgd P) ^ 2 :=
        Nat.mul_lt_mul'' hT₁_bound hT₂_bound
    _ = (4 * vsq_lbgd P) ^ 6 := by ring

private theorem not_dvd_phi3_of_mod_three_eq_two_lbgd {p q : ℕ} (hp : p.Prime)
    (hp32 : p % 3 = 2) : ¬ (p ∣ q ^ 2 + q + 1) := by
  intro hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hp.two_le; omega)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hq3_ge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
  have h3q : p ∣ q ^ 3 - 1 := by
    have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by zify [hq3_ge, hq1]; ring
    rw [hid]; exact dvd_mul_of_dvd_right hdvd _
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hq_div
    have h1 : p ∣ q * (q + 1) := dvd_mul_of_dvd_left hq_div _
    have h2 : p ∣ 1 :=
      (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
    exact absurd (Nat.le_of_dvd (by decide) h2) (by have := hp.two_le; omega)
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
  have hflt : q ^ (p - 1) ≡ 1 [MOD p] := by
    simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
  have hq3 : q ^ 3 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hq3_ge).mpr h3q).symm
  have hp_split : p - 1 = 3 * ((p - 1) / 3) + 1 := by have := hp.two_le; omega
  have hq_mod1 : q ≡ 1 [MOD p] := by
    have hpow : q ^ (p - 1) ≡ q [MOD p] := by
      rw [hp_split, pow_add, pow_mul, pow_one]
      have h1 : (q ^ 3) ^ ((p - 1) / 3) ≡ 1 [MOD p] := by
        simpa only [one_pow] using hq3.pow ((p - 1) / 3)
      simpa only [one_mul] using h1.mul_right q
    exact hpow.symm.trans hflt
  have hphi : q ^ 2 + q + 1 ≡ 3 [MOD p] := by
    have hsq : q ^ 2 ≡ 1 [MOD p] := by simpa only [one_pow] using hq_mod1.pow 2
    exact (hsq.add hq_mod1).add_right 1
  have h3_mod : 3 % p = 0 := by
    have h0 : (q ^ 2 + q + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.ModEq] at hphi; omega
  have hp_eq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    (Nat.dvd_of_mod_eq_zero h3_mod)
  omega

private theorem one_lt_K_ge5_lbgd (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (N : ℕ) (hN : 5 ≤ N) : 1 < K (1 / (N : ℝ)) := by
  have hε : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  obtain ⟨hK_pos, hK⟩ := hABC (1 / (N : ℝ)) hε
  have h9 := hK 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have hrad_le : radical (1 * 8 * 9) ≤ 6 := by
    refine Nat.le_of_dvd (by decide) (radical_dvd_of_prime_dvd_lbgd (by decide : 0 < 6) fun r hr hd ↦ ?_)
    have h72 : 1 * 8 * 9 = 2 ^ 3 * 3 ^ 2 := by decide
    rw [h72] at hd
    rcases hr.dvd_mul.mp hd with h2 | h3
    · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow h2) 3
    · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow h3) 2
  have hpow_le : (radical (1 * 8 * 9) : ℝ) ^ (1 + 1 / (N : ℝ)) ≤ (6 : ℝ) ^ ((6 : ℝ) / 5) := by
    calc (radical (1 * 8 * 9) : ℝ) ^ (1 + 1 / (N : ℝ))
        ≤ (6 : ℝ) ^ (1 + 1 / (N : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by positivity)
      _ ≤ (6 : ℝ) ^ ((6 : ℝ) / 5) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have : 1 / (N : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hN5
          linarith
  have h6lt9 : (6 : ℝ) ^ ((6 : ℝ) / 5) < 9 := by
    have h5 : ((6 : ℝ) ^ ((6 : ℝ) / 5)) ^ (5 : ℕ) < (9 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ _) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) h5
  have hlt : (9 : ℝ) < K (1 / (N : ℝ)) * 9 := by
    calc (9 : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
      _ < K (1 / (N : ℝ)) * (radical (1 * 8 * 9) : ℝ) ^ (1 + 1 / (N : ℝ)) := h9
      _ ≤ K (1 / (N : ℝ)) * (6 : ℝ) ^ ((6 : ℝ) / 5) := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
      _ < K (1 / (N : ℝ)) * 9 := mul_lt_mul_of_pos_left h6lt9 hK_pos
  linarith

private theorem pow3_lt_three_pow_sub3_lbgd {p : ℕ} (hp : 13 ≤ p) :
    p ^ 3 < 3 ^ (p - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => decide
  | succ k ih =>
    have hsub : 13 + (k + 1) - 3 = (13 + k - 3) + 1 := by omega
    rw [hsub, pow_succ]
    have hstep : (13 + (k + 1)) ^ 3 ≤ (13 + k) ^ 3 * 3 := by
      have hexp : (13 + (k + 1)) ^ 3 = (13 + k) ^ 3 + 3 * (13 + k) ^ 2 + 3 * (13 + k) + 1 := by
        ring
      have hsq : 13 * (13 + k) ^ 2 ≤ (13 + k) ^ 3 := by
        calc 13 * (13 + k) ^ 2 ≤ (13 + k) * (13 + k) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = (13 + k) ^ 3 := by ring
      have hlin : 13 * (13 + k) ≤ (13 + k) ^ 2 := by
        calc 13 * (13 + k) ≤ (13 + k) * (13 + k) := Nat.mul_le_mul_right _ (by omega)
          _ = (13 + k) ^ 2 := by ring
      omega
    exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_right ih (by decide))

private theorem two_mul_sigma_le_three_mul_pow_lbgd {q k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    2 * σ 1 (q ^ k) ≤ 3 * q ^ k := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hmul : (q - 1) * (2 * σ 1 (q ^ k)) ≤ (q - 1) * (3 * q ^ k) := by
    have hL : (q - 1) * (2 * σ 1 (q ^ k)) = 2 * (q ^ (k + 1) - 1) := by
      have : (q - 1) * σ 1 (q ^ k) = q ^ (k + 1) - 1 := by omega
      calc (q - 1) * (2 * σ 1 (q ^ k)) = 2 * ((q - 1) * σ 1 (q ^ k)) := by ring
        _ = 2 * (q ^ (k + 1) - 1) := by rw [this]
    rw [hL, pow_succ]
    have h2q : 2 * q ≤ 3 * (q - 1) := by omega
    calc 2 * (q ^ k * q - 1) ≤ 2 * (q ^ k * q) := Nat.mul_le_mul_left 2 (Nat.sub_le _ 1)
      _ = q ^ k * (2 * q) := by ring
      _ ≤ q ^ k * (3 * (q - 1)) := Nat.mul_le_mul_left _ h2q
      _ = (q - 1) * (3 * q ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ### Block 1 — 0-`Poly` General-`α` `hdom` Upgrade (`266/291 → 1 - ε`), Unified `p % 3 = 2` Kill, & Fixed-`α` Surplus Elimination -/

/-- **0-`Poly` Asymptotic `1 - ε` Upgrade of `hdom` (`266/291 → 1 - ε`) under `EffectiveABC` ALONE**:
for every `ε > 0`, there exists `B : ℝ` (depending ONLY on `K` and `ε`, 0 `Poly = 0`!) such that
every Lock B OPN (`5 ≤ P.α ∧ P.m < P.p ^ P.α`) with `B ≤ (n : ℝ)` satisfies:
1. `(eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P) : ℝ) ≤ ε * (P.α : ℝ) + 7`;
2. `(1 - ε) * (P.α : ℝ) - 7 ≤ (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ)`. -/
theorem lock_b_general_alpha_hdom_asymptotic_one_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (n : ℕ) (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → B ≤ (n : ℝ) →
        (eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P) : ℝ) ≤
          ε * (P.α : ℝ) + 7 ∧
        (1 - ε) * (P.α : ℝ) - 7 ≤
          (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ) := by
  set N : ℕ := max 12 (Nat.ceil (12 / ε) + 1)
  have hN12 : 12 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_gt : 12 / ε < (N : ℝ) := by
    have h1 : 12 / ε ≤ (Nat.ceil (12 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (12 / ε) : ℝ) < ((Nat.ceil (12 / ε) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : ((Nat.ceil (12 / ε) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 12 _
    linarith
  have hNε : 12 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
  set M_K : ℝ := max 1 (K (1 / (N : ℝ)))
  have hMK1 : 1 ≤ M_K := le_max_left _ _
  have hK_le : K (1 / (N : ℝ)) ≤ M_K := le_max_right _ _
  set B : ℝ := M_K ^ (3 * N)
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun n P _hα5 hm_lt hBn ↦ ?_⟩
  set Arem : ℕ := eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P)
  set A1s : ℕ := eulerPreimagesValSum P (eulerPreimagesSqfreeS P)
  have hsum_eq : Arem + A1s = P.α := by
    have hsub : eulerPreimagesSqfreeS P ⊆ eulerPreimages P := Finset.filter_subset _ _
    have hsdiff : Arem + A1s = eulerPreimagesValSum P (eulerPreimages P) := by
      dsimp only [Arem, A1s, eulerPreimagesValSum]
      exact Finset.sum_sdiff hsub
    rw [hsdiff]
    exact (eulerPreimages_sum_factorization_and_card_bounds P).1
  have hArem_le : (Arem : ℝ) ≤ ε * (P.α : ℝ) + 7 := by
    by_contra hgt
    push Not at hgt
    have hpow6_nat : P.p ^ Arem < (4 * vsq_lbgd P) ^ 6 :=
      non_sqfree_s_preimages_pow_lt_vsq6_lbgd P hm_lt
    have hpow6_real : (P.p : ℝ) ^ Arem < ((4 * vsq_lbgd P : ℕ) : ℝ) ^ 6 := by
      exact_mod_cast hpow6_nat
    have hvsq_abc := (km_dvd_W_and_vsq_abc_lbgd K hABC P).2.2.2.2 N hN1
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hvsq_MK : ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) <
        M_K ^ N * (P.p : ℝ) ^ (N + P.α + 2) := by
      refine lt_of_lt_of_le hvsq_abc ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hK_le N) (by positivity)
    have hpow_N1 : (P.p : ℝ) ^ ((N + 1) * Arem) <
        M_K ^ (6 * N) * (P.p : ℝ) ^ (6 * (N + P.α + 2)) := by
      calc (P.p : ℝ) ^ ((N + 1) * Arem)
          = ((P.p : ℝ) ^ Arem) ^ (N + 1) := by rw [← pow_mul, mul_comm]
        _ < (((4 * vsq_lbgd P : ℕ) : ℝ) ^ 6) ^ (N + 1) :=
            pow_lt_pow_left₀ hpow6_real (by positivity) (by omega)
        _ = (((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1)) ^ 6 := by
            rw [← pow_mul, ← pow_mul, mul_comm 6 (N + 1)]
        _ < (M_K ^ N * (P.p : ℝ) ^ (N + P.α + 2)) ^ 6 :=
            pow_lt_pow_left₀ hvsq_MK (by positivity) (by decide)
        _ = M_K ^ (6 * N) * (P.p : ℝ) ^ (6 * (N + P.α + 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 6, mul_comm (N + P.α + 2) 6]
    have hexp_lt : 6 * (N + P.α + 2) + 6 * P.α < (N + 1) * Arem := by
      have hreal : ((6 * (N + P.α + 2) + 6 * P.α : ℕ) : ℝ) < (((N + 1) * Arem : ℕ) : ℝ) := by
        have hN12_r : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN12
        have hα_nn : (0 : ℝ) ≤ (P.α : ℝ) := Nat.cast_nonneg _
        have h1 : ((N : ℝ) + 1) * ε * (P.α : ℝ) ≥ 12 * (P.α : ℝ) := by
          have : 12 ≤ ((N : ℝ) + 1) * ε := by nlinarith
          exact mul_le_mul_of_nonneg_right this hα_nn
        have hmul_gt : ((N : ℝ) + 1) * (ε * (P.α : ℝ) + 7) < ((N : ℝ) + 1) * (Arem : ℝ) :=
          mul_lt_mul_of_pos_left hgt (by positivity)
        push_cast
        linarith
      exact Nat.cast_lt.mp hreal
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    have hp6α_lt : (P.p : ℝ) ^ (6 * P.α) < B ^ 2 := by
      have hmul_lt : (P.p : ℝ) ^ (6 * P.α) * (P.p : ℝ) ^ (6 * (N + P.α + 2)) <
          M_K ^ (6 * N) * (P.p : ℝ) ^ (6 * (N + P.α + 2)) := by
        calc (P.p : ℝ) ^ (6 * P.α) * (P.p : ℝ) ^ (6 * (N + P.α + 2))
            = (P.p : ℝ) ^ (6 * (N + P.α + 2) + 6 * P.α) := by rw [← pow_add, add_comm]
          _ ≤ (P.p : ℝ) ^ ((N + 1) * Arem) := pow_le_pow_right₀ hp_ge1 hexp_lt.le
          _ < M_K ^ (6 * N) * (P.p : ℝ) ^ (6 * (N + P.α + 2)) := hpow_N1
      have hlt := lt_of_mul_lt_mul_right hmul_lt (by positivity)
      have hB2 : B ^ 2 = M_K ^ (6 * N) := by
        dsimp only [B]; rw [← pow_mul, show 3 * N * 2 = 6 * N by ring]
      rwa [← hB2] at hlt
    have hn_lt : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
      exact_mod_cast n_lt_p_pow_three_alpha_lbgd P hm_lt
    have hn2_lt : (n : ℝ) ^ 2 < B ^ 2 := by
      calc (n : ℝ) ^ 2 < ((P.p : ℝ) ^ (3 * P.α)) ^ 2 :=
            pow_lt_pow_left₀ hn_lt (by positivity) (by decide)
        _ = (P.p : ℝ) ^ (6 * P.α) := by rw [← pow_mul, show 3 * P.α * 2 = 6 * P.α by ring]
        _ < B ^ 2 := hp6α_lt
    have hB2_le : B ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hB_pos.le hBn 2
    linarith
  have hsum_real : (Arem : ℝ) + (A1s : ℝ) = (P.α : ℝ) := by exact_mod_cast hsum_eq
  exact ⟨hArem_le, by linarith⟩

/-- **Oracle-2 Unified 0-`Poly` Kill of ALL `5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.p % 3 = 2`**:
replaces broken `A(S_{≥2}) ≤ ε * α + 5` with exact uniform `(n : ℝ) < K (1 / 96) ^ 79`! -/
theorem lock_b_all_alpha_mod3_eq2_uniform_kill_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79 := by
  obtain ⟨hvsq_pos, hW_pos, hKm_dvd_W, hlockb_lt, hvsq_abc⟩ := km_dvd_W_and_vsq_abc_lbgd K hABC P
  have hW_lt : W_lbgd P < 2 * vsq_lbgd P := (hlockb_lt hm_lt).1
  have hm_pos : 0 < P.m := m_pos_lbgd P
  have hSp_sub : eulerPreimages P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hSp_dvd : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ∣ W_lbgd P ^ 2 := by
    refine prod_pow_dvd_of_prime_pow_dvd_lbgd (eulerPreimages P) _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (hSp_sub hq)) fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := hSp_sub hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have he2 : 2 ≤ P.m.factorization q := by
      by_contra hlt
      have he_eq1 : P.m.factorization q = 1 := by omega
      have hdiv := (Finset.mem_filter.mp hq).2
      rw [he_eq1, mul_one, sigma_one_prime_pow hq_pr 2] at hdiv
      have hphi : P.p ∣ q ^ 2 + q + 1 := by
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          add_comm, add_left_comm, add_assoc] using hdiv
      exact not_dvd_phi3_of_mod_three_eq_two_lbgd P.hp_prime hp32 hphi
    have hW2_pos : 0 < W_lbgd P ^ 2 := pow_pos hW_pos 2
    rw [hq_pr.pow_dvd_iff_le_factorization hW2_pos.ne', Nat.factorization_pow, smul_apply,
      smul_eq_mul]
    have hKm_pos : 0 < P.m / radical P.m :=
      Nat.div_pos (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1)
        (radical_dvd_self hm_pos.ne').2
    have hfac_le := (Nat.factorization_le_iff_dvd hKm_pos.ne' hW_pos.ne').mpr hKm_dvd_W q
    rw [factorization_div_radical_lbgd hm_pos q] at hfac_le
    omega
  have hpα_lt : P.p ^ P.α < (4 * vsq_lbgd P) ^ 4 := by
    have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P) hSp_sub).2
    have hsum : eulerPreimagesValSum P (eulerPreimages P) = P.α :=
      (eulerPreimages_sum_factorization_and_card_bounds P).1
    rw [hsum] at hmir
    have hle : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ≤ W_lbgd P ^ 2 :=
      Nat.le_of_dvd (pow_pos hW_pos 2) hSp_dvd
    have hW4_lt : W_lbgd P ^ 4 < (2 * vsq_lbgd P) ^ 4 := Nat.pow_lt_pow_left hW_lt (by decide)
    calc P.p ^ P.α
        < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * (W_lbgd P ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
      _ = 2 * W_lbgd P ^ 4 := by ring
      _ < 2 * (2 * vsq_lbgd P) ^ 4 := Nat.mul_lt_mul_of_pos_left hW4_lt (by decide)
      _ = 32 * vsq_lbgd P ^ 4 := by ring
      _ ≤ 256 * vsq_lbgd P ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (4 * vsq_lbgd P) ^ 4 := by ring
  have hpα_real : (P.p : ℝ) ^ P.α < ((4 * vsq_lbgd P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpα_lt
  have hvsq96 := hvsq_abc 96 (by decide)
  rw [show ((96 : ℕ) : ℝ) = 96 by norm_num] at hvsq96
  have hp97 : (P.p : ℝ) ^ (97 * P.α) < K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by
    calc (P.p : ℝ) ^ (97 * P.α)
        = ((P.p : ℝ) ^ P.α) ^ 97 := by rw [← pow_mul, mul_comm]
      _ < (((4 * vsq_lbgd P : ℕ) : ℝ) ^ 4) ^ 97 :=
          pow_lt_pow_left₀ hpα_real (by positivity) (by decide)
      _ = (((4 * vsq_lbgd P : ℕ) : ℝ) ^ (96 + 1)) ^ 4 := by rw [← pow_mul, ← pow_mul]
      _ < (K (1 / 96) ^ 96 * (P.p : ℝ) ^ (96 + P.α + 2)) ^ 4 :=
          pow_lt_pow_left₀ hvsq96 (by positivity) (by decide)
      _ = K (1 / 96) ^ 384 * (P.p : ℝ) ^ (4 * P.α + 392) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 1; congr 1; ring
  have hsplit : (P.p : ℝ) ^ (97 * P.α) =
      (P.p : ℝ) ^ (93 * P.α - 392) * (P.p : ℝ) ^ (4 * P.α + 392) := by
    rw [← pow_add, show 93 * P.α - 392 + (4 * P.α + 392) = 97 * P.α by omega]
  rw [hsplit] at hp97
  have hp_bound : (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 :=
    lt_of_mul_lt_mul_right hp97 (by positivity)
  have hK1 : 1 < K (1 / 96) := by
    simpa only [Nat.cast_ofNat] using one_lt_K_ge5_lbgd K hABC 96 (by decide)
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hn_lt : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    exact_mod_cast n_lt_p_pow_three_alpha_lbgd P hm_lt
  have hexp_le : 219 * P.α ≤ 15 * (93 * P.α - 392) := by omega
  have hn73 : (n : ℝ) ^ 73 < (K (1 / 96) ^ 79) ^ 73 := by
    calc (n : ℝ) ^ 73 < ((P.p : ℝ) ^ (3 * P.α)) ^ 73 :=
          pow_lt_pow_left₀ hn_lt (by positivity) (by decide)
      _ = (P.p : ℝ) ^ (219 * P.α) := by rw [← pow_mul, show 3 * P.α * 73 = 219 * P.α by ring]
      _ ≤ (P.p : ℝ) ^ (15 * (93 * P.α - 392)) := pow_le_pow_right₀ hp_ge1 hexp_le
      _ = ((P.p : ℝ) ^ (93 * P.α - 392)) ^ 15 := by rw [← pow_mul, mul_comm]
      _ < (K (1 / 96) ^ 384) ^ 15 := pow_lt_pow_left₀ hp_bound (by positivity) (by decide)
      _ = K (1 / 96) ^ 5760 := by rw [← pow_mul]
      _ ≤ K (1 / 96) ^ (79 * 73) := pow_le_pow_right₀ hK1.le (by decide)
      _ = (K (1 / 96) ^ 79) ^ 73 := by rw [← pow_mul]
  exact ⟨hp_bound, lt_of_pow_lt_pow_left₀ 73 (by positivity) hn73⟩

/-- **0-`Poly` Fixed-`α` Elimination of ALL Surplus Preimages (`eulerPreimagesSurplus P = ∅`,
Oracle-2 Fixed for `p = 5`!)**:
for every fixed `α₀ ≥ 5`, there exists `B : ℕ` (depending ONLY on `K` and `α₀`) such that every
Lock B OPN with `P.α = α₀` and `B ≤ n` has `eulerPreimagesSurplus P = ∅` (every preimage has
`r_q = 1, b_q = 0, ord_p(q) = 2 * e_q + 1 ∣ p - 1`). -/
theorem lock_b_fixed_alpha_surplus_preimages_empty_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (α₀ : ℕ) (hα₀ : 5 ≤ α₀) :
    ∃ B : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n),
      Odd n → P.α = α₀ → P.m < P.p ^ P.α → B ≤ n →
      eulerPreimagesSurplus P = ∅ := by
  set N : ℕ := 2 * α₀ + 10
  have hN1 : 1 ≤ N := by omega
  set M_K : ℝ := max 1 (K (1 / (N : ℝ)))
  have hMK1 : 1 ≤ M_K := le_max_left _ _
  have hK_le : K (1 / (N : ℝ)) ≤ M_K := le_max_right _ _
  set B : ℕ := max (5 ^ (3 * α₀) + 1) (Nat.ceil ((M_K ^ (2 * N)) ^ (3 * α₀)) + 1)
  refine ⟨B, fun n P hodd hα hm_lt hBn ↦ ?_⟩
  have hn_lt_p3α : n < P.p ^ (3 * α₀) := by
    simpa only [hα] using n_lt_p_pow_three_alpha_lbgd P hm_lt
  have hp13 : 13 ≤ P.p := by
    by_contra hlt
    have hp_eq5 : P.p = 5 := by
      have hp5 : 5 ≤ P.p := p_ge_five_lbgd P
      have hp4 := P.hp4
      have hnot9 : P.p ≠ 9 := by
        intro h9
        have : Nat.Prime 9 := h9 ▸ P.hp_prime
        norm_num at this
      omega
    have h5_le_B : 5 ^ (3 * α₀) + 1 ≤ B := le_max_left _ _
    rw [hp_eq5] at hn_lt_p3α
    omega
  by_contra hne
  obtain ⟨q, hq_surp⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hq_sp : q ∈ eulerPreimages P := (Finset.mem_filter.mp hq_surp).1
  have hr_ge3 : 3 ≤ eulerPreimageOrderQuot P q := (Finset.mem_filter.mp hq_surp).2
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq_sp).1
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq_odd : Odd q := by
    have hq_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
    rcases Nat.even_or_odd q with hev | hod
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq_n))
    · exact hod
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
  obtain ⟨hvsq_pos, hW_pos, hKm_dvd_W, hlockb_lt, hvsq_abc⟩ := km_dvd_W_and_vsq_abc_lbgd K hABC P
  have hW_lt : W_lbgd P < 2 * vsq_lbgd P := (hlockb_lt hm_lt).1
  have hm_pos : 0 < P.m := m_pos_lbgd P
  set e_q : ℕ := P.m.factorization q
  set d_q : ℕ := eulerPreimageOrder P q
  set r_q : ℕ := eulerPreimageOrderQuot P q
  set v_q : ℕ := (σ 1 (q ^ (2 * e_q))).factorization P.p
  set a_q : ℕ := eulerPreimageBaseVal P q
  set b_q : ℕ := eulerPreimageLiftVal P q
  have hlte := eulerPreimage_order_lte_decomposition hodd P hq_sp
  dsimp only at hlte
  obtain ⟨hd1, hd_odd, _, _, _, hdr_eq, _, hv_eq, _, _⟩ := hlte
  change 1 ≤ d_q at hd1
  change Odd d_q at hd_odd
  change d_q * r_q = 2 * e_q + 1 at hdr_eq
  change v_q = a_q + b_q at hv_eq
  have hσ_pos : 0 < σ 1 (q ^ (2 * e_q)) := by
    rw [sigma_one_prime_pow hq_pr]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hv1 : 1 ≤ v_q :=
    (P.hp_prime.dvd_iff_one_le_factorization hσ_pos.ne').mp (Finset.mem_filter.mp hq_sp).2
  have hq_em1_le_W : q ^ (e_q - 1) ≤ W_lbgd P := by
    have hKm_pos : 0 < P.m / radical P.m :=
      Nat.div_pos (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1)
        (radical_dvd_self hm_pos.ne').2
    have hfac_le := (Nat.factorization_le_iff_dvd hKm_pos.ne' hW_pos.ne').mpr hKm_dvd_W q
    rw [factorization_div_radical_lbgd hm_pos q] at hfac_le
    have hdvd : q ^ (e_q - 1) ∣ W_lbgd P :=
      (hq_pr.pow_dvd_iff_le_factorization hW_pos.ne').mpr hfac_le
    exact Nat.le_of_dvd hW_pos hdvd
  have hp3_lt : P.p ^ 3 < (4 * vsq_lbgd P) ^ 2 := by
    by_cases hb1 : 1 ≤ b_q
    · -- Case `b_q ≥ 1`: `P.p ∣ r_q`, so `P.p ≤ 2 * e_q + 1`, giving `P.p - 3 ≤ 2 * (e_q - 1)`
      have hr_pos : 0 < r_q := by omega
      have hp_dvd_r : P.p ∣ r_q :=
        (P.hp_prime.dvd_iff_one_le_factorization hr_pos.ne').mpr hb1
      have hp_le_r : P.p ≤ r_q := Nat.le_of_dvd hr_pos hp_dvd_r
      have hr_le : r_q ≤ d_q * r_q := Nat.le_mul_of_pos_left r_q hd1
      have hexp : P.p - 3 ≤ 2 * (e_q - 1) := by omega
      have hW2_lt : W_lbgd P ^ 2 < (2 * vsq_lbgd P) ^ 2 := Nat.pow_lt_pow_left hW_lt (by decide)
      calc P.p ^ 3 < 3 ^ (P.p - 3) := pow3_lt_three_pow_sub3_lbgd hp13
        _ ≤ 3 ^ (2 * (e_q - 1)) := Nat.pow_le_pow_right (by decide) hexp
        _ ≤ q ^ (2 * (e_q - 1)) := Nat.pow_le_pow_left hq3 _
        _ = (q ^ (e_q - 1)) ^ 2 := by rw [← pow_mul, mul_comm 2 (e_q - 1)]
        _ ≤ W_lbgd P ^ 2 := Nat.pow_le_pow_left hq_em1_le_W 2
        _ < (2 * vsq_lbgd P) ^ 2 := hW2_lt
        _ = 4 * vsq_lbgd P ^ 2 := by ring
        _ ≤ 16 * vsq_lbgd P ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = (4 * vsq_lbgd P) ^ 2 := by ring
    · -- Case `b_q = 0`: `1 ≤ a_q`, `3 ≤ d_q`, `3 ≤ r_q`, `3 * (d_q - 1) ≤ 2 * (e_q - 1)`
      have ha1 : 1 ≤ a_q := by omega
      have hd_ne1 : d_q ≠ 1 := by
        intro hd_eq1
        have ha0 : a_q = 0 := by
          dsimp only [a_q, eulerPreimageBaseVal]
          change (σ 1 (q ^ (d_q - 1))).factorization P.p = 0
          rw [hd_eq1, Nat.sub_self, pow_zero, isMultiplicative_sigma.map_one, Nat.factorization_one]
          rfl
        omega
      have hd3 : 3 ≤ d_q := by rcases hd_odd with ⟨t, ht⟩; omega
      have hσd_pos : 0 < σ 1 (q ^ (d_q - 1)) := by
        rw [sigma_one_prime_pow hq_pr]
        exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hp_dvd_σd : P.p ∣ σ 1 (q ^ (d_q - 1)) :=
        (P.hp_prime.dvd_iff_one_le_factorization hσd_pos.ne').mpr ha1
      have hp_le_σd : P.p ≤ σ 1 (q ^ (d_q - 1)) := Nat.le_of_dvd hσd_pos hp_dvd_σd
      have h2p_le : 2 * P.p ≤ 3 * q ^ (d_q - 1) :=
        le_trans (Nat.mul_le_mul_left 2 hp_le_σd) (two_mul_sigma_le_three_mul_pow_lbgd hq_pr hq3)
      have hexp : 3 * (d_q - 1) ≤ 2 * (e_q - 1) := by
        have h3d : 3 * d_q ≤ d_q * r_q := by
          calc 3 * d_q = d_q * 3 := mul_comm 3 d_q
            _ ≤ d_q * r_q := Nat.mul_le_mul_left d_q hr_ge3
        omega
      have hW2_lt : W_lbgd P ^ 2 < (2 * vsq_lbgd P) ^ 2 := Nat.pow_lt_pow_left hW_lt (by decide)
      have h8lt : 8 * P.p ^ 3 < 8 * (4 * vsq_lbgd P) ^ 2 := by
        calc 8 * P.p ^ 3 = (2 * P.p) ^ 3 := by ring
          _ ≤ (3 * q ^ (d_q - 1)) ^ 3 := Nat.pow_le_pow_left h2p_le 3
          _ = 27 * q ^ (3 * (d_q - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (d_q - 1) 3]; ring
          _ ≤ 27 * q ^ (2 * (e_q - 1)) :=
              Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hq_pr.pos hexp)
          _ = 27 * (q ^ (e_q - 1)) ^ 2 := by rw [← pow_mul, mul_comm 2 (e_q - 1)]
          _ ≤ 27 * W_lbgd P ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hq_em1_le_W 2)
          _ < 27 * (2 * vsq_lbgd P) ^ 2 := Nat.mul_lt_mul_of_pos_left hW2_lt (by decide)
          _ = 108 * vsq_lbgd P ^ 2 := by ring
          _ < 128 * vsq_lbgd P ^ 2 := by
              have : 0 < vsq_lbgd P ^ 2 := pow_pos hvsq_pos 2; omega
          _ = 8 * (4 * vsq_lbgd P) ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_left h8lt
  -- Combine `P.p ^ 3 < (4 * vsq_lbgd P) ^ 2` with `EffectiveABC` at `N = 2 * α₀ + 10`
  have hp3_real : (P.p : ℝ) ^ 3 < ((4 * vsq_lbgd P : ℕ) : ℝ) ^ 2 := by exact_mod_cast hp3_lt
  have hvsq_N := hvsq_abc N hN1
  rw [hα] at hvsq_N
  have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
  have hvsq_MK : ((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1) <
      M_K ^ N * (P.p : ℝ) ^ (N + α₀ + 2) :=
    lt_of_lt_of_le hvsq_N
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_pos.le hK_le N) (by positivity))
  have hp_pow_lt : (P.p : ℝ) ^ (3 * (N + 1)) <
      M_K ^ (2 * N) * (P.p : ℝ) ^ (2 * (N + α₀ + 2)) := by
    calc (P.p : ℝ) ^ (3 * (N + 1))
        = ((P.p : ℝ) ^ 3) ^ (N + 1) := by rw [← pow_mul]
      _ < (((4 * vsq_lbgd P : ℕ) : ℝ) ^ 2) ^ (N + 1) :=
          pow_lt_pow_left₀ hp3_real (by positivity) (by omega)
      _ = (((4 * vsq_lbgd P : ℕ) : ℝ) ^ (N + 1)) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm 2 (N + 1)]
      _ < (M_K ^ N * (P.p : ℝ) ^ (N + α₀ + 2)) ^ 2 :=
          pow_lt_pow_left₀ hvsq_MK (by positivity) (by decide)
      _ = M_K ^ (2 * N) * (P.p : ℝ) ^ (2 * (N + α₀ + 2)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 2, mul_comm (N + α₀ + 2) 2]
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp_lt_MK : (P.p : ℝ) < M_K ^ (2 * N) := by
    have hmul_lt : (P.p : ℝ) * (P.p : ℝ) ^ (2 * (N + α₀ + 2)) <
        M_K ^ (2 * N) * (P.p : ℝ) ^ (2 * (N + α₀ + 2)) := by
      calc (P.p : ℝ) * (P.p : ℝ) ^ (2 * (N + α₀ + 2))
          = (P.p : ℝ) ^ (1 + 2 * (N + α₀ + 2)) := by rw [pow_add, pow_one]
        _ ≤ (P.p : ℝ) ^ (3 * (N + 1)) := pow_le_pow_right₀ hp_ge1 (by omega)
        _ < M_K ^ (2 * N) * (P.p : ℝ) ^ (2 * (N + α₀ + 2)) := hp_pow_lt
    exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
  have hn_lt_B : (n : ℝ) < (B : ℝ) := by
    have h1 : (n : ℝ) < (P.p : ℝ) ^ (3 * α₀) := by exact_mod_cast hn_lt_p3α
    have h2 : (P.p : ℝ) ^ (3 * α₀) < (M_K ^ (2 * N)) ^ (3 * α₀) :=
      pow_lt_pow_left₀ hp_lt_MK (by positivity) (by omega)
    have h3 : (M_K ^ (2 * N)) ^ (3 * α₀) ≤ (Nat.ceil ((M_K ^ (2 * N)) ^ (3 * α₀)) : ℝ) :=
      Nat.le_ceil _
    have h4 : (Nat.ceil ((M_K ^ (2 * N)) ^ (3 * α₀)) : ℝ) <
        ((Nat.ceil ((M_K ^ (2 * N)) ^ (3 * α₀)) + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h5 : ((Nat.ceil ((M_K ^ (2 * N)) ^ (3 * α₀)) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast le_max_right (5 ^ (3 * α₀) + 1) _
    linarith
  have hB_le_n : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
  linarith

/-! ### Block 2 — Uniform-in-`p` Dris Escape under `JointRadicalBound` + `EffectiveABC` -/

private theorem pow_five_gt_lbgd (k : ℕ) : k < 5 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem unify_three_poly_families_lbgd
    (R₁ : ℕ) (P₁ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₁ : ∀ r, 1 ≤ r → r ≤ R₁ → P₁ r ≠ 0)
    (R₂ : ℕ) (P₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₂ : ∀ r, 1 ≤ r → r ≤ R₂ → P₂ r ≠ 0)
    (P₅ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (hP₅ : ∀ r, P₅ r ≠ 0) :
    let Rmax : ℕ := max (max R₁ R₂) 5
    let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
      fun r ↦
        (if r ≤ R₁ then P₁ r else 1) * (if r ≤ R₂ then P₂ r else 1) *
          (if r ≤ 5 then P₅ r else 1)
    (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
    (∀ (r : ℕ) (x : Fin (r + 1) → ℚ),
      MvPolynomial.aeval x (Poly r) ≠ 0 →
      (r ≤ R₁ → MvPolynomial.aeval x (P₁ r) ≠ 0) ∧
      (r ≤ R₂ → MvPolynomial.aeval x (P₂ r) ≠ 0) ∧
      (r ≤ 5 → MvPolynomial.aeval x (P₅ r) ≠ 0)) := by
  intro Rmax Poly
  refine ⟨fun r hr1 _ ↦ ?_, fun r x hne ↦ ?_⟩
  · dsimp only [Poly]
    have h1 : (if r ≤ R₁ then P₁ r else (1 : MvPolynomial (Fin (r + 1)) ℚ)) ≠ 0 := by
      split_ifs with h
      · exact hP₁ r hr1 h
      · exact one_ne_zero
    have h2 : (if r ≤ R₂ then P₂ r else (1 : MvPolynomial (Fin (r + 1)) ℚ)) ≠ 0 := by
      split_ifs with h
      · exact hP₂ r hr1 h
      · exact one_ne_zero
    have h3 : (if r ≤ 5 then P₅ r else (1 : MvPolynomial (Fin (r + 1)) ℚ)) ≠ 0 := by
      split_ifs with h
      · exact hP₅ r
      · exact one_ne_zero
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  · dsimp only [Poly] at hne
    rw [map_mul, map_mul] at hne
    have h12 : MvPolynomial.aeval x (if r ≤ R₁ then P₁ r else 1) *
        MvPolynomial.aeval x (if r ≤ R₂ then P₂ r else 1) ≠ 0 := left_ne_zero_of_mul hne
    have h1 : MvPolynomial.aeval x (if r ≤ R₁ then P₁ r else 1) ≠ 0 := left_ne_zero_of_mul h12
    have h2 : MvPolynomial.aeval x (if r ≤ R₂ then P₂ r else 1) ≠ 0 := right_ne_zero_of_mul h12
    have h3 : MvPolynomial.aeval x (if r ≤ 5 then P₅ r else 1) ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
    · simpa only [hr, ↓reduceIte] using h1
    · simpa only [hr, ↓reduceIte] using h2
    · simpa only [hr, ↓reduceIte] using h3

/-- **Flagship Front 3B Theorem — Uniform-in-`p` Dris Escape under `JointRadicalBound` + `EffectiveABC`
(Oracle-2 Hypersurface-Union Fixed)**:
for EVERY `K₀ : ℕ`, there exist `Rmax`, fixed nonzero polynomials `Poly r` (`1 ≤ r ≤ Rmax`,
unifying the fixed hypersurfaces for `δ`, `δ'`, and `α = 5`, 100% independent of `ω(n), α, p`),
and a threshold `B : ℕ` such that every Lock B OPN (`5 ≤ P.α ∧ P.m < P.p ^ P.α`) with `B ≤ n`
off `Poly r = 0` satisfies simultaneously:
1. `K₀ < P.α`;
2. `K₀ < (eulerPreimagesSqfreeS P).card`;
3. `K₀ < omega P.s`;
4. `∀ q ∈ eulerPreimagesSqfreeS P, ((σ 1 (q ^ 2)).factorization P.p : ℝ) < (P.α : ℝ) / (max (2 * K₀) 200 : ℝ)`. -/
theorem lock_b_dris_uniform_escape_of_joint_radical
    (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (K₀ : ℕ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → B ≤ n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α →
        (K₀ < P.α ∧
          K₀ < (eulerPreimagesSqfreeS P).card ∧
          K₀ < omega P.s ∧
          ∀ q ∈ eulerPreimagesSqfreeS P,
            ((σ 1 (q ^ 2)).factorization P.p : ℝ) <
              (P.α : ℝ) / ((max (2 * K₀) 200 : ℕ) : ℝ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  set M : ℕ := max (2 * K₀) 200
  have hM200 : 200 ≤ M := le_max_right _ _
  have hM_2K : 2 * K₀ ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by omega
  set δ : ℝ := 1 / (12 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨R₁, P₁, A₁, hP₁_ne, _hA₁_pos, hB4_1⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ δ hδ_pos
  set C₁ : ℝ := max 1 A₁
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hA₁_le : A₁ ≤ C₁ := le_max_right _ _
  set K₁ : ℕ := Nat.ceil (2 * C₁ ^ 2) + 1
  set α₀ : ℕ := max M (2 * M * K₁)
  have hM_le_α₀ : M ≤ α₀ := le_max_left _ _
  have hα₀_pos : 0 < α₀ := by omega
  set δ' : ℝ := 1 / (12 * (α₀ : ℝ))
  have hδ'_pos : 0 < δ' := by positivity
  obtain ⟨R₂, P₂, A₂, hP₂_ne, _hA₂_pos, hB4_2⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ δ' hδ'_pos
  set C₂ : ℝ := max 1 A₂
  have hC₂_ge1 : 1 ≤ C₂ := le_max_left _ _
  have hA₂_le : A₂ ≤ C₂ := le_max_right _ _
  obtain ⟨P₅, B₅, _B_C1, hP₅_ne, hα5_close⟩ := lock_b_alpha_five_joint_radical_complete hJ
  set Rmax : ℕ := max (max R₁ R₂) 5
  let Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
    fun r ↦
      (if r ≤ R₁ then P₁ r else 1) * (if r ≤ R₂ then P₂ r else 1) *
        (if r ≤ 5 then P₅ r else 1)
  obtain ⟨hPoly_ne, hPoly_split⟩ :=
    unify_three_poly_families_lbgd R₁ P₁ hP₁_ne R₂ P₂ hP₂_ne P₅ hP₅_ne
  set B : ℕ :=
    max (max B₅ (Nat.ceil (K (1 / 96) ^ 6912) + 1)) (Nat.ceil ((4 * C₂ ^ 4) ^ (3 * α₀)) + 1)
  refine ⟨Rmax, Poly, B, hPoly_ne, fun n hodd hperf hBn P hα5 hm_lt ↦ ?_⟩
  refine or_iff_not_imp_right.mpr fun hno_poly_all ↦ ?_
  have hno_poly : ∀ (r : ℕ), 1 ≤ r → r ≤ Rmax →
      ∀ (q : Fin r → ℕ), Function.Injective q → (∀ i, q i ∈ P.m.primeFactors) →
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) →
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly r) ≠ 0 := by
    intro r hr1 hr_le q hq_inj hq_mem hq_ex hzero
    exact hno_poly_all ⟨r, hr1, hr_le, q, hq_inj, hq_mem, hq_ex, hzero⟩
  -- Step 1: Eliminate `P.α = 5` via `lock_b_alpha_five_joint_radical_complete`
  have hα_ne5 : P.α ≠ 5 := by
    intro hα_eq5
    set r : ℕ := (eulerPreimages P).card
    obtain ⟨_, hr1, hr_le_α, _⟩ := eulerPreimages_sum_factorization_and_card_bounds P
    have hr_le5 : r ≤ 5 := by omega
    have hr_le_Rmax : r ≤ Rmax := le_trans hr_le5 (le_max_right _ _)
    let emb := (eulerPreimages P).orderEmbOfFin rfl
    have hemb_mem_S : ∀ i : Fin r, emb i ∈ eulerPreimages P :=
      fun i ↦ Finset.orderEmbOfFin_mem (eulerPreimages P) rfl i
    have hemb_mem_pf : ∀ i : Fin r, emb i ∈ P.m.primeFactors :=
      fun i ↦ (Finset.mem_filter.mp (hemb_mem_S i)).1
    have hemb_ex : ∃ i₀ : Fin r, P.p ∣ σ 1 ((emb i₀) ^ (2 * P.m.factorization (emb i₀))) :=
      ⟨⟨0, by omega⟩, (Finset.mem_filter.mp (hemb_mem_S ⟨0, by omega⟩)).2⟩
    have hPoly_ne0 : MvPolynomial.aeval (eulerPreimagesPoint P) (Poly r) ≠ 0 :=
      hno_poly r hr1 hr_le_Rmax emb emb.injective hemb_mem_pf hemb_ex
    have hP₅_ne0 : MvPolynomial.aeval (eulerPreimagesPoint P) (P₅ r) ≠ 0 :=
      (hPoly_split r (eulerPreimagesPoint P) hPoly_ne0).2.2 hr_le5
    have hn_lt_B₅ : n < B₅ :=
      (hα5_close n hodd hperf P hα_eq5 hP₅_ne0).1 (by rwa [hα_eq5] at hm_lt)
    have hB₅_le_B : B₅ ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hα9 : 9 ≤ P.α := by have := P.hα4; omega
  -- Step 2: Apply `lock_b_sqfree_s_preimage_dominance_abc` (`N = 96`)
  have hdom_all := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2
  have hnot_small : ¬ ((n : ℝ) < K (1 / 96) ^ 6912) := by
    have h1 : K (1 / 96) ^ 6912 ≤ (Nat.ceil (K (1 / 96) ^ 6912) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (K (1 / 96) ^ 6912) + 1 ≤ B :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : ((Nat.ceil (K (1 / 96) ^ 6912) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans h2 hBn
    push_cast at h3
    linarith
  obtain ⟨_, h266, h9_imp, _, _⟩ := hdom_all.resolve_left hnot_small
  obtain ⟨_, hcard_pos, _⟩ := h9_imp hα9
  -- Step 3: Extract Block 4 bounds at `δ` and `δ'`
  have hB4_1_bound : ∀ r : ℕ, r.Prime → r ∣ σ 1 (P.m ^ 2) / P.p ^ P.α →
      (r : ℝ) ≤ C₁ * (n : ℝ) ^ δ := by
    have hdisj := hB4_1 n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq
    have hleft := hdisj.resolve_right fun ⟨r, hr1, hr_R1, q, hq_inj, hq_mem, hq_ex, hzero⟩ ↦ by
      have hr_Rmax : r ≤ Rmax := le_trans hr_R1 (le_trans (le_max_left _ _) (le_max_left _ _))
      have hne := hno_poly r hr1 hr_Rmax q hq_inj hq_mem hq_ex
      exact (hPoly_split r _ hne).1 hr_R1 hzero
    intro r hr hdiv
    exact le_trans (hleft.1 r hr hdiv) (mul_le_mul_of_nonneg_right hA₁_le (by positivity))
  have hB4_2_bound : ∀ r : ℕ, r.Prime → r ∣ σ 1 (P.m ^ 2) / P.p ^ P.α →
      (r : ℝ) ≤ C₂ * (n : ℝ) ^ δ' := by
    have hdisj := hB4_2 n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq
    have hleft := hdisj.resolve_right fun ⟨r, hr1, hr_R2, q, hq_inj, hq_mem, hq_ex, hzero⟩ ↦ by
      have hr_Rmax : r ≤ Rmax := le_trans hr_R2 (le_trans (le_max_right _ _) (le_max_left _ _))
      have hne := hno_poly r hr1 hr_Rmax q hq_inj hq_mem hq_ex
      exact (hPoly_split r _ hne).2.1 hr_R2 hzero
    intro r hr hdiv
    exact le_trans (hleft.1 r hr hdiv) (mul_le_mul_of_nonneg_right hA₂_le (by positivity))
  have hdiv_index : ∀ q ∈ eulerPreimagesSqfreeS P,
      q.Prime ∧ q ∣ σ 1 (P.m ^ 2) / P.p ^ P.α ∧ 3 ≤ q ∧
      P.m.factorization q = 1 ∧ P.p ∣ σ 1 (q ^ 2) ∧ σ 1 (q ^ 2) < 2 * q ^ 2 := by
    intro q hq
    obtain ⟨hq_sp, hqs, he1⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqm, hdiv⟩ := Finset.mem_filter.mp hq_sp
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hq_idx : q ∣ σ 1 (P.m ^ 2) / P.p ^ P.α := by
      have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * (P.s * P.u ^ 2) := by
        dsimp only [OddPerfectParams.m]; rw [P.hsigma_m]; ring
      rw [hσm, Nat.mul_div_right _ (pow_pos P.hp_prime.pos _)]
      exact dvd_mul_of_dvd_left hqs _
    have hq_odd : Odd q := by
      have hq_n : q ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hqm) (by decide)) _
      rcases Nat.even_or_odd q with hev | hod
      · exfalso
        exact (Nat.not_even_iff_odd.mpr hodd)
          (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hq_n))
      · exact hod
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨t, ht⟩; omega
    have hdiv2 : P.p ∣ σ 1 (q ^ 2) := by rwa [he1, mul_one] at hdiv
    have hσ2_eq : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
      rw [sigma_one_prime_pow hq_pr 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hσ2_lt : σ 1 (q ^ 2) < 2 * q ^ 2 := by
      rw [hσ2_eq]
      have hsq : 3 * q ≤ q ^ 2 := by
        calc 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
          _ = q ^ 2 := (sq q).symm
      omega
    exact ⟨hq_pr, hq_idx, hq3, he1, hdiv2, hσ2_lt⟩
  have hn_lt_p3α : (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    exact_mod_cast n_lt_p_pow_three_alpha_lbgd P hm_lt
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  -- Step 4: Eliminate Regime 1 (`P.α ≤ α₀`) via Block 4 at `δ'`
  have hα_gt_α₀ : α₀ < P.α := by
    by_contra hle_not
    have hα_le : P.α ≤ α₀ := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hq_pr, hq_idx, _hq3, _he1, hdiv2, hσ2_lt⟩ := hdiv_index q hq
    have hσ2_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_pr]
      exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (by decide)⟩
    have hp_lt_2q2_nat : P.p < 2 * q ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσ2_pos hdiv2) hσ2_lt
    have hp_lt_2q2 : (P.p : ℝ) < 2 * (q : ℝ) ^ 2 := by exact_mod_cast hp_lt_2q2_nat
    have hq_le : (q : ℝ) ≤ C₂ * (n : ℝ) ^ δ' := hB4_2_bound q hq_pr hq_idx
    have hn_rpow : ((n : ℝ) ^ δ') ^ (12 * α₀) = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ δ') (12 * α₀), ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : δ' * ((12 * α₀ : ℕ) : ℝ) = 1 := by
        dsimp only [δ']; push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have hq12_lt : (q : ℝ) ^ (12 * α₀) < C₂ ^ (12 * α₀) * (P.p : ℝ) ^ (3 * α₀) := by
      calc (q : ℝ) ^ (12 * α₀)
          ≤ (C₂ * (n : ℝ) ^ δ') ^ (12 * α₀) := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le _
        _ = C₂ ^ (12 * α₀) * ((n : ℝ) ^ δ') ^ (12 * α₀) := by rw [mul_pow]
        _ = C₂ ^ (12 * α₀) * (n : ℝ) := by rw [hn_rpow]
        _ < C₂ ^ (12 * α₀) * (P.p : ℝ) ^ (3 * P.α) :=
            mul_lt_mul_of_pos_left hn_lt_p3α (by positivity)
        _ ≤ C₂ ^ (12 * α₀) * (P.p : ℝ) ^ (3 * α₀) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp_ge1 (by omega)) (by positivity)
    have hp3_lt : (P.p : ℝ) ^ (3 * α₀) < (4 * C₂ ^ 4) ^ (3 * α₀) := by
      have hmul_lt : (P.p : ℝ) ^ (3 * α₀) * (P.p : ℝ) ^ (3 * α₀) <
          (4 * C₂ ^ 4) ^ (3 * α₀) * (P.p : ℝ) ^ (3 * α₀) := by
        calc (P.p : ℝ) ^ (3 * α₀) * (P.p : ℝ) ^ (3 * α₀)
            = (P.p : ℝ) ^ (6 * α₀) := by rw [← pow_add, show 3 * α₀ + 3 * α₀ = 6 * α₀ by ring]
          _ < (2 * (q : ℝ) ^ 2) ^ (6 * α₀) :=
              pow_lt_pow_left₀ hp_lt_2q2 (by positivity) (by omega)
          _ = 2 ^ (6 * α₀) * (q : ℝ) ^ (12 * α₀) := by
              rw [mul_pow, ← pow_mul, show 2 * (6 * α₀) = 12 * α₀ by ring]
          _ < 2 ^ (6 * α₀) * (C₂ ^ (12 * α₀) * (P.p : ℝ) ^ (3 * α₀)) :=
              mul_lt_mul_of_pos_left hq12_lt (by positivity)
          _ = (4 * C₂ ^ 4) ^ (3 * α₀) * (P.p : ℝ) ^ (3 * α₀) := by
              have hcoef : (4 * C₂ ^ 4) ^ (3 * α₀) = 2 ^ (6 * α₀) * C₂ ^ (12 * α₀) := by
                rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
                  show 2 * (3 * α₀) = 6 * α₀ by ring, show 4 * (3 * α₀) = 12 * α₀ by ring]
              rw [hcoef]; ring
      exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
    have hn_lt_B : (n : ℝ) < (B : ℝ) := by
      have h1 : (n : ℝ) < (P.p : ℝ) ^ (3 * α₀) :=
        lt_of_lt_of_le hn_lt_p3α (pow_le_pow_right₀ hp_ge1 (by omega))
      have h2 : (4 * C₂ ^ 4) ^ (3 * α₀) ≤ (Nat.ceil ((4 * C₂ ^ 4) ^ (3 * α₀)) : ℝ) :=
        Nat.le_ceil _
      have h3 : ((Nat.ceil ((4 * C₂ ^ 4) ^ (3 * α₀)) + 1 : ℕ) : ℝ) ≤ (B : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      push_cast at h3
      linarith
    have hBn_r : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hBn
    linarith
  -- Step 5: Regime 2 (`α₀ < P.α`): pure-power bound `M * v_q < P.α` on every `q ∈ S_1^s`
  have hK₀_lt_α : K₀ < P.α := by omega
  have hC1_pow_lt : (2 * C₁ ^ 2) ^ (2 * M) < (P.p : ℝ) ^ P.α := by
    have h2C1_lt : 2 * C₁ ^ 2 < (K₁ : ℝ) := by
      have h1 : 2 * C₁ ^ 2 ≤ (Nat.ceil (2 * C₁ ^ 2) : ℝ) := Nat.le_ceil _
      dsimp only [K₁]; push_cast; linarith
    have hK1_pow : K₁ ^ (2 * M) < P.p ^ P.α := by
      have h5_le_p : 5 ≤ P.p := p_ge_five_lbgd P
      have h2MK1_le : 2 * M * K₁ ≤ P.α := le_trans (le_max_right M (2 * M * K₁)) hα_gt_α₀.le
      calc K₁ ^ (2 * M) < (5 ^ K₁) ^ (2 * M) :=
            Nat.pow_lt_pow_left (pow_five_gt_lbgd K₁) (by omega)
        _ = 5 ^ (2 * M * K₁) := by rw [← pow_mul, mul_comm]
        _ ≤ 5 ^ P.α := Nat.pow_le_pow_right (by decide) h2MK1_le
        _ ≤ P.p ^ P.α := Nat.pow_le_pow_left h5_le_p P.α
    have hK1_pow_r : (K₁ : ℝ) ^ (2 * M) < (P.p : ℝ) ^ P.α := by exact_mod_cast hK1_pow
    exact lt_trans (pow_lt_pow_left₀ h2C1_lt (by positivity) (by omega)) hK1_pow_r
  have hMvq_lt : ∀ q ∈ eulerPreimagesSqfreeS P,
      M * (σ 1 (q ^ 2)).factorization P.p < P.α := by
    intro q hq
    obtain ⟨hq_pr, hq_idx, _hq3, _he1, _hdiv2, hσ2_lt⟩ := hdiv_index q hq
    set v_q : ℕ := (σ 1 (q ^ 2)).factorization P.p
    have hσ2_pos : 0 < σ 1 (q ^ 2) := by
      rw [sigma_one_prime_pow hq_pr]
      exact Finset.sum_pos (fun j _ ↦ pow_pos hq_pr.pos j) ⟨0, Finset.mem_range.mpr (by decide)⟩
    have hpvq_lt_nat : P.p ^ v_q < 2 * q ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd hσ2_pos (Nat.ordProj_dvd _ P.p)) hσ2_lt
    have hpvq_lt : (P.p : ℝ) ^ v_q < 2 * (q : ℝ) ^ 2 := by exact_mod_cast hpvq_lt_nat
    have hq_le : (q : ℝ) ≤ C₁ * (n : ℝ) ^ δ := hB4_1_bound q hq_pr hq_idx
    have hn_rpow : ((n : ℝ) ^ δ) ^ (12 * M) = (n : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ δ) (12 * M), ← Real.rpow_mul (Nat.cast_nonneg n)]
      have hexp : δ * ((12 * M : ℕ) : ℝ) = 1 := by
        dsimp only [δ]; push_cast; field_simp
      rw [hexp, Real.rpow_one]
    have hq12_lt : (q : ℝ) ^ (12 * M) < C₁ ^ (12 * M) * (P.p : ℝ) ^ (3 * P.α) := by
      calc (q : ℝ) ^ (12 * M)
          ≤ (C₁ * (n : ℝ) ^ δ) ^ (12 * M) := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le _
        _ = C₁ ^ (12 * M) * ((n : ℝ) ^ δ) ^ (12 * M) := by rw [mul_pow]
        _ = C₁ ^ (12 * M) * (n : ℝ) := by rw [hn_rpow]
        _ < C₁ ^ (12 * M) * (P.p : ℝ) ^ (3 * P.α) :=
            mul_lt_mul_of_pos_left hn_lt_p3α (by positivity)
    have hp_pow_lt : (P.p : ℝ) ^ (6 * M * v_q) < (P.p : ℝ) ^ (6 * P.α) := by
      calc (P.p : ℝ) ^ (6 * M * v_q)
          = ((P.p : ℝ) ^ v_q) ^ (6 * M) := by rw [← pow_mul, mul_comm]
        _ < (2 * (q : ℝ) ^ 2) ^ (6 * M) := pow_lt_pow_left₀ hpvq_lt (by positivity) (by omega)
        _ = 2 ^ (6 * M) * (q : ℝ) ^ (12 * M) := by
            rw [mul_pow, ← pow_mul, show 2 * (6 * M) = 12 * M by ring]
        _ < 2 ^ (6 * M) * (C₁ ^ (12 * M) * (P.p : ℝ) ^ (3 * P.α)) :=
            mul_lt_mul_of_pos_left hq12_lt (by positivity)
        _ = ((2 * C₁ ^ 2) ^ (2 * M)) ^ 3 * (P.p : ℝ) ^ (3 * P.α) := by
            have hcoef : ((2 * C₁ ^ 2) ^ (2 * M)) ^ 3 = 2 ^ (6 * M) * C₁ ^ (12 * M) := by
              rw [← pow_mul, mul_pow, ← pow_mul,
                show 2 * M * 3 = 6 * M by ring, show 2 * (6 * M) = 12 * M by ring]
            rw [hcoef]; ring
        _ < ((P.p : ℝ) ^ P.α) ^ 3 * (P.p : ℝ) ^ (3 * P.α) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hC1_pow_lt (by positivity) (by decide))
              (by positivity)
        _ = (P.p : ℝ) ^ (6 * P.α) := by
            rw [← pow_mul, ← pow_add, show P.α * 3 + 3 * P.α = 6 * P.α by ring]
    have hp_pow_nat : P.p ^ (6 * M * v_q) < P.p ^ (6 * P.α) := by exact_mod_cast hp_pow_lt
    have h6lt : 6 * M * v_q < 6 * P.α := (Nat.pow_lt_pow_iff_right P.hp_prime.one_lt).mp hp_pow_nat
    exact Nat.lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using h6lt)
  have hvq_div : ∀ q ∈ eulerPreimagesSqfreeS P,
      ((σ 1 (q ^ 2)).factorization P.p : ℝ) < (P.α : ℝ) / ((M : ℕ) : ℝ) := by
    intro q hq
    refine (lt_div_iff₀ (by positivity)).mpr ?_
    have hlt_r : ((M * (σ 1 (q ^ 2)).factorization P.p : ℕ) : ℝ) < (P.α : ℝ) :=
      Nat.cast_lt.mpr (hMvq_lt q hq)
    simpa only [Nat.cast_mul, mul_comm] using hlt_r
  -- Step 6: Deduce `K₀ < |S_1^s|` and `K₀ < omega P.s`
  have hsum_le : M * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ≤
      (eulerPreimagesSqfreeS P).card * P.α := by
    unfold eulerPreimagesValSum
    rw [Finset.mul_sum]
    calc ∑ q ∈ eulerPreimagesSqfreeS P, M * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
        ≤ ∑ _q ∈ eulerPreimagesSqfreeS P, P.α := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have he1 : P.m.factorization q = 1 := (Finset.mem_filter.mp hq).2.2
          rw [he1, mul_one]
          exact (hMvq_lt q hq).le
      _ = (eulerPreimagesSqfreeS P).card * P.α := by simp only [Finset.sum_const, smul_eq_mul]
  have h250_lt : 250 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) := by omega
  have h250M_lt : 250 * M < 291 * (eulerPreimagesSqfreeS P).card := by
    have hmul : (250 * M) * P.α < (291 * (eulerPreimagesSqfreeS P).card) * P.α := by
      calc (250 * M) * P.α = M * (250 * P.α) := by ring
        _ < M * (291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) :=
            Nat.mul_lt_mul_of_pos_left h250_lt hM_pos
        _ = 291 * (M * eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) := by ring
        _ ≤ 291 * ((eulerPreimagesSqfreeS P).card * P.α) := Nat.mul_le_mul_left 291 hsum_le
        _ = (291 * (eulerPreimagesSqfreeS P).card) * P.α := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hK₀_lt_card : K₀ < (eulerPreimagesSqfreeS P).card := by omega
  have hsub_s : eulerPreimagesSqfreeS P ⊆ P.s.primeFactors := by
    intro q hq
    obtain ⟨hq_sp, hqs, _⟩ := Finset.mem_filter.mp hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_sp).1
    exact Nat.mem_primeFactors.mpr ⟨hq_pr, hqs, P.hs_pos.ne'⟩
  have hK₀_lt_omega_s : K₀ < omega P.s := by
    unfold omega
    exact lt_of_lt_of_le hK₀_lt_card (Finset.card_le_card hsub_s)
  exact ⟨hK₀_lt_α, hK₀_lt_card, hK₀_lt_omega_s, hvq_div⟩

/-! ### Block 3 — Mandatory Anti-Spoof Filter & Oracle-2 Boundary Witnesses -/

/-- Anti-spoof filter & Oracle-2 boundary witnesses for `LockBGeneralDrisJointRadical`:
1. Descartes' spoof `198585576189` (`22021` composite, `α_spoof = 1 < 5`);
2. Oracle-2 `p = 5` catch witness: `3 ^ (5 - 3) = 9 < 125 = 5 ^ 3`, while
   `3 ^ (13 - 3) = 59049 > 2197 = 13 ^ 3`;
3. Exact Regime 2 margins (`266 * 201 - 2352 > 250 * 201` and `291 < 500`). -/
theorem descartesSpoof_lockB_general_dris_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    (3 ^ (5 - 3) < 5 ^ 3 ∧ 13 ^ 3 < 3 ^ (13 - 3)) ∧
    (250 * 201 < 266 * 201 - 2352 ∧ 291 < 250 * 2) := by
  refine ⟨descartesSpoof_isSpoofPerfect, ?_, ?_, by decide, by decide⟩
  · unfold descartesSpoof spoofValue; norm_num
  · intro hpr
    have h := hpr.eq_one_or_self_of_dvd 19 ⟨1159, by norm_num⟩
    omega

end Strategy.Proofs
