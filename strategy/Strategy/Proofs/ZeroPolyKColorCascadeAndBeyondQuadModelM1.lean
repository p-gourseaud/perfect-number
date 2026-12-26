module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Assumptions.Proofs.Euler
import Strategy.Proofs.AsymmetricScaleBipartiteJRBKill
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicInDegreeBarrier
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche
import Strategy.Proofs.IsoScalarDirectedExcessAndJRBKill
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.LeakingCascadeAndTopShellKColorKill
import Strategy.Proofs.ModLConservationAndSublinearH2Wall
import Strategy.Proofs.MonochromaticCoreABCKill
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.TwoZoneSelbergStretchedExpSuperNorton
import Strategy.Proofs.UniformAndBoundedExpFiniteness
import Strategy.Proofs.Voie5BakerSharpBridge

/-!
# Zero-`Poly` `K`-Color Cascades, Unconditional Roughness Super-Norton, & Breaking Model M1 Beyond `D = 2`

Self-contained Lean `v4.37.0` module (pure Mathlib kernel proofs, zero external postulates,
zero new global typeclass instances, and zero `Poly = 0` exceptions in ANY public theorem):

1. **Block 1 (`prime_pow_inv_inj`, `iso_scalar_mixed_exp_shared_square_card_le_zero_poly`,
   `subscale_sigma_valuation_le_one_of_abc`)**: eliminates ALL rank-2 `Poly = 0` exceptions via
   injective Alon/Schwartz–Zippel non-vanishing, and proves a strict sub-scale (`b < a`)
   squarefree-`σ₁` cap from `ABCConjectureStmt` alone.
2. **Block 2 (`opn_global_top_shell_high_exp_cap_zero_poly`,
   `opn_multicolor_leaking_cascade_kill_and_abundancy_zero_poly`,
   `opn_subscale_kcolor_and_tripartite_6_10_12_rigidity_of_abc`)**: zero-`Poly` global top-shell
   `k`-color high-exponent cap, zero-`Poly` multi-color leaking cascade peeling + abundancy
   vanishing, and zero-`JRB` sharp sub-scale `(6, 10, 12)` rigidity for arbitrary `P.α`.
3. **Block 3 (`unconditional_roughness_bounded_stretched_exp_and_quasipoly_finite`)**: 100%
   unconditional roughness-bounded stretched-exponential Super-Norton and quasi-polynomial
   finiteness (zero GRH, zero `abc`, unbounded `v_q`, unbounded `P.α`).
4. **Block 4 (`opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc`,
   `opn_model_m1_beyond_D2_dual_forcing_and_finite_of_abc`,
   `opn_quad_spread_c0_p1_rough_crush_of_jointRadical`)**: breaks Model M1 beyond `D = 2`
   (`2 ≤ D < 4` & `D < 8/3`) from `EffectiveABCConjectureStmt` alone, plus shrinking-window
   `c₀ p₁`-rough crush at `D = 2` under `JointRadicalBoundStmt`.
5. **Block 5 (`descartes_and_subscale_kcolor_m1_antispoof_filter`)**: pure-`ℕ` anti-spoof and
   sharpness certification (`198585576189`, `313² + 313 + 1 = 3 · 181²`, `σ₁(3⁴) = 11²`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_zp`) -/

private theorem prod_primes_dvd_of_dvd_zp {S : Finset ℕ} {M : ℕ}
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

private theorem radical_dvd_of_prime_dvd_zp {a M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ a → p ∣ M) : radical a ∣ M := by
  have hself : radical M ∣ M := prod_primes_dvd_of_dvd_zp
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (fun _ hp ↦ Nat.dvd_of_mem_primeFactors hp)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), hM.ne'⟩).trans hself

private theorem le_pow_two_mul_of_rpow_half_le_zp {x C : ℝ} {Δ m : ℕ}
    (hx1 : 1 ≤ x) (hΔ : 1 ≤ Δ) (hle : x ^ ((Δ : ℝ) / 2) ≤ C ^ m) : x ≤ C ^ (2 * m) := by
  have hx0 : 0 ≤ x := by linarith
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) hle 2
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx0,
    show ((Δ : ℝ) / 2) * ((2 : ℕ) : ℝ) = (Δ : ℝ) by push_cast; ring,
    Real.rpow_natCast, ← pow_mul, show m * 2 = 2 * m by ring] at hsq
  exact (le_self_pow₀ hx1 (Nat.one_le_iff_ne_zero.mp hΔ)).trans hsq

private theorem odd_of_odd_mem_primeFactors_zp {n q : ℕ} (hodd : Odd n)
    (hq : q ∈ n.primeFactors) : Odd q := by
  rcases (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd with rfl | hm
  · exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
      (Nat.not_even_iff_odd.mpr hodd)
  · exact Nat.odd_iff.mpr hm

private theorem params_factorization_eq_two_mul_zp {n : ℕ} (P : OddPerfectParams n)
    {r : ℕ} (hr : r ∈ P.m.primeFactors) :
    r ≠ P.p ∧ n.factorization r = 2 * P.m.factorization r := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hrp : r ≠ P.p := fun h ↦
    P.hp_prime.not_dvd_one (by
      rw [← P.hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hr))
  have h1 : n.factorization r = (P.p ^ P.α * P.m ^ 2).factorization r :=
    congrArg (fun x ↦ x.factorization r) P.hn_eq
  rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
    add_apply, P.hp_prime.factorization_pow, Nat.factorization_pow, smul_apply, smul_eq_mul,
    Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrp, zero_add]
  exact ⟨hrp, rfl⟩

private theorem small_in_deg_le_two_exp_zp {r e_A : ℕ} {S : Finset ℕ}
    (hr : r.Prime) (hr_odd : Odd r) (hndvd : ¬ r ∣ 2 * e_A + 1)
    (hS : ∀ q ∈ S, q.Prime ∧ Odd q ∧ r ∣ σ 1 (q ^ (2 * e_A))) :
    (S.filter fun q ↦ q < 2 * r).card ≤ 2 * e_A := by
  have h1 := cyclotomic_in_degree_small_card_le (S := S) hr hr_odd (by omega : 1 ≤ 2 * e_A + 1)
    hndvd (fun q hq ↦ ⟨(hS q hq).1, (hS q hq).2.1, by simpa only [Nat.add_sub_cancel] using (hS q hq).2.2⟩)
  have h2 := Nat.gcd_le_right (r - 1) (by omega : 0 < 2 * e_A + 1)
  omega

private theorem finite_exp_abc_cubic_cap_zp (hABC : ABCConjectureStmt) (E_set : Finset ℕ)
    (hE : ∀ e ∈ E_set, 1 ≤ e) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b < 2 * a) :
    ∃ M : ℝ, 0 < M ∧ ∀ e ∈ E_set, ∀ q r : ℕ, q.Prime → r.Prime →
      q ^ a ≤ r ^ b → r ^ 3 ∣ σ 1 (q ^ (2 * e)) → (r : ℝ) ≤ M := by
  classical
  induction E_set using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ he ↦ absurd he (Finset.notMem_empty _)⟩
  | insert e s _ ih =>
    obtain ⟨M_s, hMs_pos, hMs⟩ := ih fun x hx ↦ hE x (Finset.mem_insert_of_mem hx)
    obtain ⟨M_e, hMe_pos, hMe⟩ := iso_scalar_sigma_valuation_le_two_of_abc hABC e a b
      (hE e (Finset.mem_insert_self e s)) ha hb hba
    refine ⟨max M_e M_s, lt_of_lt_of_le hMe_pos (le_max_left _ _), fun x hx q r hq hr hsc hd ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact (hMe q r hq hr hsc hd).trans (le_max_left _ _)
    · exact (hMs x hxs q r hq hr hsc hd).trans (le_max_right _ _)

private theorem mod_eq_one_of_dvd_pred_zp {r m : ℕ} (hr : 1 ≤ r) (hm : 1 < m) (hd : m ∣ r - 1) :
    r % m = 1 := by
  rcases hd with ⟨t, ht⟩
  have hreq : r = m * t + 1 := by omega
  rw [hreq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

/-! ### Block 1 — Zero-`Poly` Mixed-Exponent Shared-Square Cap (`JRB`) & Strict Sub-Scale Cap (`ABC`) -/

/-- **Injectivity of prime-power reciprocals**: distinct primes raised to arbitrary positive
exponents yield distinct rational reciprocals `1 / q₁ ^ k₁ ≠ 1 / q₂ ^ k₂`. -/
theorem prime_pow_inv_inj {q₁ q₂ k₁ k₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hk₁ : 1 ≤ k₁) (_hk₂ : 1 ≤ k₂) :
    (1 : ℚ) / ((q₁ : ℚ) ^ k₁) ≠ (1 : ℚ) / ((q₂ : ℚ) ^ k₂) := by
  intro heq
  rw [one_div, one_div, inv_inj] at heq
  have hpow : q₁ ^ k₁ = q₂ ^ k₂ := by exact_mod_cast heq
  have hdvd₁ : q₁ ∣ q₂ ^ k₂ := hpow ▸ dvd_pow_self q₁ (by omega)
  have hdvd₂ : q₁ ∣ q₂ := hq₁.dvd_of_dvd_pow hdvd₁
  exact hne ((Nat.prime_dvd_prime_iff_eq hq₁ hq₂).mp hdvd₂)

/-- **Zero-`Poly` Mixed-Exponent Shared-Square Cap (`JointRadicalBoundStmt`)**:
for any exponent cap `E ≥ 1` and `1 ≤ a, b` with `2 * b < 3 * a`, there exist `D₀ : ℕ` and
`M > 0` (with ZERO `Poly = 0` exception!) such that for every prime `r > M` and every finite set
`S` of primes with exponents `1 ≤ e q ≤ E`, `q ^ a ≤ r ^ b`, and `r ^ 2 ∣ σ 1 (q ^ (2 * e q))`,
we have `S.card ≤ D₀`. -/
theorem iso_scalar_mixed_exp_shared_square_card_le_zero_poly (hJ : JointRadicalBoundStmt)
    (E a b : ℕ) (hE : 1 ≤ E) (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    ∃ (D₀ : ℕ) (M : ℝ), 0 < M ∧
      ∀ (S : Finset ℕ) (e : ℕ → ℕ) (r : ℕ), r.Prime → M < (r : ℝ) →
        (∀ q ∈ S, q.Prime ∧ 1 ≤ e q ∧ e q ≤ E ∧ q ^ a ≤ r ^ b ∧ r ^ 2 ∣ σ 1 (q ^ (2 * e q))) →
        S.card ≤ D₀ := by
  classical
  obtain ⟨P₂, C, hP₂_ne, hC_pos, hkill⟩ :=
    iso_scalar_mixed_exp_shared_square_kill_of_jrb_rank2 hJ E a b hE ha hb hba
  refine ⟨P₂.totalDegree + 1, C ^ (2 * a), pow_pos hC_pos _, fun S e r hr hMlt hS ↦ ?_⟩
  by_contra hgt
  let φ : ℕ → ℚ := fun q ↦ (1 : ℚ) / ((q : ℚ) ^ (2 * e q + 1))
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    exact prime_pow_inv_inj (hS q₁ hq₁).1 (hS q₂ hq₂).1 hne (by omega) (by omega) heq
  have himg_card : P₂.totalDegree + 2 ≤ (S.image φ).card := by
    rw [Finset.card_image_of_injOn hφ_inj]; omega
  obtain ⟨x, hx_inj, hx_mem, hx_ne0⟩ :=
    exists_inj_mvPolynomial_aeval_ne_zero 2 P₂ hP₂_ne (S.image φ) himg_card
  obtain ⟨q₁, hq₁S, hq₁_eq⟩ := Finset.mem_image.mp (hx_mem 0)
  obtain ⟨q₂, hq₂S, hq₂_eq⟩ := Finset.mem_image.mp (hx_mem 1)
  have hne : q₁ ≠ q₂ := by
    intro h
    have h01 : x 0 = x 1 := by rw [← hq₁_eq, ← hq₂_eq, h]
    have := hx_inj h01
    exact (by decide : (0 : Fin 2) ≠ 1) this
  have hfun : (fun i : Fin 2 ↦
      (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * (if i = 0 then e q₁ else e q₂) + 1))) = x := by
    funext i
    by_cases hi : i = 0
    · subst hi; simpa only [↓reduceIte] using hq₁_eq
    · have hi1 : i = 1 := by omega
      subst hi1; simpa only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] using hq₂_eq
  rcases hkill q₁ q₂ (e q₁) (e q₂) r (hS q₁ hq₁S).1 (hS q₂ hq₂S).1 hr hne
      (hS q₁ hq₁S).2.1 (hS q₁ hq₁S).2.2.1 (hS q₂ hq₂S).2.1 (hS q₂ hq₂S).2.2.1
      (hS q₁ hq₁S).2.2.2.1 (hS q₂ hq₂S).2.2.2.1 (hS q₁ hq₁S).2.2.2.2 (hS q₂ hq₂S).2.2.2.2 with
    h0 | hle
  · rw [hfun] at h0; exact hx_ne0 h0
  · linarith

/-- **Strict Sub-Scale Squarefree-`σ₁` Cap (`ABCConjectureStmt` Alone)**:
for any `E ≥ 1` and `1 ≤ b < a`, there exists `M > 0` such that whenever `q, r` are primes with
`e ≤ E`, `q ^ a ≤ r ^ b`, and `r ^ 2 ∣ σ 1 (q ^ (2 * e))`, we have `(r : ℝ) ≤ M`. -/
theorem subscale_sigma_valuation_le_one_of_abc (hABC : ABCConjectureStmt)
    (E a b : ℕ) (_hE : 1 ≤ E) (hb : 1 ≤ b) (hba : b < a) :
    ∃ M : ℝ, 0 < M ∧
      ∀ q e r : ℕ, q.Prime → r.Prime → e ≤ E → q ^ a ≤ r ^ b →
        r ^ 2 ∣ σ 1 (q ^ (2 * e)) → (r : ℝ) ≤ M := by
  let Δ := a - b; have hΔ : 1 ≤ Δ := by omega
  let ε : ℝ := (Δ : ℝ) / (2 * (b : ℝ) * ((2 * E + 2 : ℕ) : ℝ))
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr hΔ) (by positivity)
  obtain ⟨K, hK_pos, hK⟩ := hABC ε hε_pos
  let K₁ : ℝ := max 1 K
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 K
  have hK₁_pos : 0 < K₁ := by linarith
  refine ⟨K₁ ^ (2 * a), pow_pos hK₁_pos _, fun q e r hq hr heE hscale hdvd ↦ ?_⟩
  let y := (q - 1) * σ 1 (q ^ (2 * e)); let z := q ^ (2 * e + 1)
  have hval := sigma_triple_valid hq e
  have habc : (z : ℝ) ≤ K₁ * (radical (1 * y * z) : ℝ) ^ (1 + ε) :=
    (hK 1 y z hval.1 hval.2.1 hval.2.2.1 hval.2.2.2).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hr2_dvd_y : r ^ 2 ∣ y := dvd_mul_of_dvd_right hdvd (q - 1)
  obtain ⟨T, hT⟩ := hr2_dvd_y
  have hT_pos : 0 < T := Nat.pos_of_mul_pos_left (by rw [← hT]; exact hval.2.1)
  have hM_pos : 0 < q * r * T := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hT_pos
  have hrad_dvd : radical (1 * y * z) ∣ q * r * T := by
    refine radical_dvd_of_prime_dvd_zp hM_pos fun p hp hpM ↦ ?_
    rw [one_mul] at hpM
    rcases hp.dvd_mul.mp hpM with hpy | hpz
    · rw [hT] at hpy
      rcases hp.dvd_mul.mp hpy with hpr2 | hpT
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr2) q) T
      · exact dvd_mul_of_dvd_right hpT (q * r)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpz) r) T
  have hcomp_nat : radical (1 * y * z) * r < q ^ (2 * e + 2) := by
    have hy_lt_z : y < z := by have := hval.2.2.1; omega
    calc
      radical (1 * y * z) * r ≤ (q * r * T) * r := Nat.mul_le_mul_right r (Nat.le_of_dvd hM_pos hrad_dvd)
      _ = q * (r ^ 2 * T) := by ring
      _ = q * y := by rw [← hT]
      _ < q * z := Nat.mul_lt_mul_of_pos_left hy_lt_z hq.pos
      _ = q ^ (2 * e + 2) := by dsimp only [z]; rw [← pow_succ']
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_le
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.one_le
  have hcomp_r : (radical (1 * y * z) : ℝ) * (r : ℝ) ≤ (q : ℝ) ^ (2 * e + 2) := by
    exact_mod_cast hcomp_nat.le
  have hstep1 : (r : ℝ) * (q : ℝ) ^ (2 * e + 1) ≤
      K₁ * (q : ℝ) ^ (((2 * e + 2 : ℕ) : ℝ) * (1 + ε)) := by
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    calc
      (r : ℝ) * (q : ℝ) ^ (2 * e + 1)
          ≤ (r : ℝ) ^ (1 + ε) * (z : ℝ) := by
            simpa only [z, Nat.cast_pow] using
              mul_le_mul_of_nonneg_right hr_le (pow_nonneg hq_rpos.le _)
      _ ≤ (r : ℝ) ^ (1 + ε) * (K₁ * (radical (1 * y * z) : ℝ) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left habc (Real.rpow_nonneg hr_rpos.le _)
      _ = K₁ * ((radical (1 * y * z) : ℝ) * (r : ℝ)) ^ (1 + ε) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) hr_rpos.le]; ring
      _ ≤ K₁ * ((q : ℝ) ^ (2 * e + 2)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcomp_r (by linarith)) hK₁_pos.le
      _ = K₁ * (q : ℝ) ^ (((2 * e + 2 : ℕ) : ℝ) * (1 + ε)) := by
            rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_rpos.le]
  have hstep2 : (r : ℝ) ≤ K₁ * (q : ℝ) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε) := by
    have hsplit : (q : ℝ) ^ (((2 * e + 2 : ℕ) : ℝ) * (1 + ε)) =
        (q : ℝ) ^ (2 * e + 1) * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_natCast (q : ℝ), ← Real.rpow_add hq_rpos]; congr 1; push_cast; ring
    rw [hsplit] at hstep1
    have hle1 : (r : ℝ) ≤ K₁ * (q : ℝ) ^ (1 + ((2 * e + 2 : ℕ) : ℝ) * ε) :=
      le_of_mul_le_mul_right (by linarith) (pow_pos hq_rpos (2 * e + 1))
    have hexp_le : 1 + ((2 * e + 2 : ℕ) : ℝ) * ε ≤ 1 + ((2 * E + 2 : ℕ) : ℝ) * ε := by
      have : ((2 * e + 2 : ℕ) : ℝ) ≤ ((2 * E + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 * e + 2 ≤ 2 * E + 2 by omega)
      nlinarith
    exact hle1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le) hK₁_pos.le)
  have hqa_le : (q : ℝ) ^ a ≤ (r : ℝ) ^ b := by exact_mod_cast hscale
  have hexp_half : (b : ℝ) * (((2 * E + 2 : ℕ) : ℝ) * ε) = (Δ : ℝ) / 2 := by
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hE0 : ((2 * E + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [ε]; field_simp [hb0, hE0]
  have hpow_a : (r : ℝ) ^ a ≤ K₁ ^ a * (r : ℝ) ^ b * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ hr_rpos.le hstep2 a
    have hq_exp : ((q : ℝ) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε)) ^ a =
        ((q : ℝ) ^ a) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_rpos.le,
        ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_rpos.le, mul_comm]
    calc
      (r : ℝ) ^ a ≤ K₁ ^ a * ((q : ℝ) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε)) ^ a := by
            simpa only [mul_pow] using h1
      _ = K₁ ^ a * ((q : ℝ) ^ a) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε) := by rw [hq_exp]
      _ ≤ K₁ ^ a * ((r : ℝ) ^ b) ^ (1 + ((2 * E + 2 : ℕ) : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (pow_nonneg hq_rpos.le a) hqa_le (by positivity))
              (pow_nonneg hK₁_pos.le a)
      _ = K₁ ^ a * (r : ℝ) ^ ((b : ℝ) + (Δ : ℝ) / 2) := by
            rw [← Real.rpow_natCast (r : ℝ) b, ← Real.rpow_mul hr_rpos.le]
            congr 2; rw [mul_add, mul_one, hexp_half]
      _ = K₁ ^ a * (r : ℝ) ^ b * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
            rw [Real.rpow_add hr_rpos, Real.rpow_natCast]; ring
  have hhalf : (r : ℝ) ^ ((Δ : ℝ) / 2) ≤ K₁ ^ a := by
    have hsplit : (r : ℝ) ^ a =
        ((r : ℝ) ^ b * (r : ℝ) ^ ((Δ : ℝ) / 2)) * (r : ℝ) ^ ((Δ : ℝ) / 2) := by
      rw [show a = b + Δ by omega, pow_add, mul_assoc, ← Real.rpow_add hr_rpos,
        add_halves, Real.rpow_natCast]
    exact le_of_mul_le_mul_left (by rw [← hsplit]; linarith) (by positivity)
  exact le_pow_two_mul_of_rpow_half_le_zp hr1 hΔ hhalf

/-! ### Block 2 — Zero-`Poly` Global Top-Shell Cap, Multi-Color Leaking Cascade, & Zero-`JRB` Sub-Scale Rigidity -/

/-- **Zero-`Poly` Global Top-Shell `k`-Color High-Exponent Cap (`ABC` + Rank-2 `JRB`)**:
for any finite prime-exponent color set `E_A` (`∀ e ∈ E_A, 1 ≤ e ∧ (2 * e + 1).Prime`),
there exist `D₀ : ℕ` and `M > 0` (ZERO `Poly = 0`!) such that for every OPN `n` with `P.α = 1`,
`∀ e ∈ E_A, ¬ (2 * e + 1) ∣ n`, and every `r ∈ P.m.primeFactors` in the top dyadic shell
`(nthLargestPrimeFactor n 1 + 1) / 2 < r` with `M < (r : ℝ)` whose `P.m`-in-neighbors all have
exponents in `E_A`:
`2 * P.m.factorization r ≤ D₀ + ∑ e ∈ E_A.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e`. -/
theorem opn_global_top_shell_high_exp_cap_zero_poly
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (E_A : Finset ℕ) (hE : ∀ e ∈ E_A, 1 ≤ e ∧ (2 * e + 1).Prime) :
    ∃ (D₀ : ℕ) (M : ℝ), 0 < M ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 →
        (∀ e ∈ E_A, ¬ (2 * e + 1) ∣ n) →
        ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → (nthLargestPrimeFactor n 1 + 1) / 2 < r →
          (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
            P.m.factorization q ∈ E_A) →
          2 * P.m.factorization r ≤
            D₀ + ∑ e ∈ E_A.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e := by
  classical
  let E_cap : ℕ := max 1 (E_A.sup id)
  obtain ⟨M₁, hM₁_pos, hABC_cap⟩ :=
    finite_exp_abc_cubic_cap_zp hABC E_A (fun e he ↦ (hE e he).1) 3 4 (by decide) (by decide) (by decide)
  obtain ⟨D₀, M₂, hM₂_pos, hJRB_cap⟩ :=
    iso_scalar_mixed_exp_shared_square_card_le_zero_poly hJ E_cap 3 4 (le_max_left _ _)
      (by decide) (by decide) (by decide)
  let M : ℝ := max 8 (max M₁ M₂)
  refine ⟨D₀, M, by positivity, fun n hodd hperf P hα1 hndvd r hrM hr_gtM hr_shell hr_in_EA ↦ ?_⟩
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm_sub_n : P.m.primeFactors ⊆ n.primeFactors := fun x hx ↦ by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, ?_, hn0⟩
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hx) (by decide)) _
  have hrn : r ∈ n.primeFactors := hm_sub_n hrM
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrn
  have hr_odd : Odd r := odd_of_odd_mem_primeFactors_zp hodd hrn
  have hr_gt8 : 8 < r := by
    have h8 : (8 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left 8 _) hr_gtM
    exact_mod_cast h8
  set P₁ := nthLargestPrimeFactor n 1
  have hq_lt_2r : ∀ q ∈ P.m.primeFactors, q < 2 * r := fun q hq ↦ by
    have hq_le : q ≤ P₁ := le_nthLargestPrimeFactor_one_of_mem (hm_sub_n hq)
    omega
  have hq_scale : ∀ q ∈ P.m.primeFactors, q ^ 3 ≤ r ^ 4 := fun q hq ↦ by
    have h1 : q ≤ 2 * r := (hq_lt_2r q hq).le
    calc q ^ 3 ≤ (2 * r) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 8 * r ^ 3 := by ring
      _ ≤ r * r ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = r ^ 4 := by ring
  have hr_ndvd_σp : ¬ r ∣ σ 1 (P.p ^ P.α) := by
    rw [hα1, pow_one, show (P.p : ℕ) = P.p ^ 1 from (pow_one P.p).symm,
      sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    intro hdvd
    have hp_mem : P.p ∈ n.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn0⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
    have hp_le : P.p ≤ P₁ := le_nthLargestPrimeFactor_one_of_mem hp_mem
    have h2_dvd : 2 ∣ 1 + P.p := by have := P.hp4; omega
    have hcop2 : Nat.Coprime r 2 := (Nat.coprime_primes hrp Nat.prime_two).mpr (by omega)
    have hdvd_half : r ∣ (1 + P.p) / 2 :=
      hcop2.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' h2_dvd).symm ▸ hdvd)
    have hle : r ≤ (1 + P.p) / 2 := Nat.le_of_dvd (by have := P.hp_prime.pos; omega) hdvd_half
    omega
  have hσ_mul : σ 1 (P.p ^ P.α) * ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) = 2 * n := by
    have hσm : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [← hσm, P.hsigma_p, P.hsigma_m]
    conv_rhs => rw [P.hn_eq]
    ring
  have hσ_ne0 : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 := fun q hq ↦
    (Nat.pos_of_mul_pos_left (sigma_triple_valid (Nat.prime_of_mem_primeFactors hq) _).2.1).ne'
  have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 := by
    rw [hα1, pow_one, show (P.p : ℕ) = P.p ^ 1 from (pow_one P.p).symm, sigma_one_prime_pow P.hp_prime]
    exact (Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr (by decide)⟩).ne'
  have hval_eq : 2 * P.m.factorization r =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := by
    have h2r0 : (2 : ℕ).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    have hfact := congrArg (fun x ↦ x.factorization r) hσ_mul
    rw [Nat.factorization_mul hσp_ne0 (Finset.prod_ne_zero_iff.mpr hσ_ne0),
      add_apply, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_σp, zero_add,
      Nat.factorization_prod_apply hσ_ne0, Nat.factorization_mul (by decide) hn0,
      add_apply, h2r0, zero_add, (params_factorization_eq_two_mul_zp P hrM).2] at hfact
    exact hfact.symm
  set S := P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))
  let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization r
  have hval_S : 2 * P.m.factorization r = ∑ q ∈ S, v q := by
    rw [hval_eq]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqnS ↦
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqnS (Finset.mem_filter.mpr ⟨hq, hd⟩)
  have hv_le2 : ∀ q ∈ S, v q ≤ 2 := by
    intro q hq
    by_contra h3
    rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
    have hd3 : r ^ 3 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
      (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqM)).mpr (by dsimp only [v] at h3; omega)
    have hleM : (r : ℝ) ≤ M := (hABC_cap (P.m.factorization q) (hr_in_EA q hqM hqr) q r
      (Nat.prime_of_mem_primeFactors hqM) hrp (hq_scale q hqM) hd3).trans
      ((le_max_left M₁ M₂).trans (le_max_right 8 _))
    linarith
  set S₂ := S.filter fun q ↦ 2 ≤ v q
  have hS₂_le : S₂.card ≤ D₀ := by
    refine hJRB_cap S₂ (fun q ↦ P.m.factorization q) r hrp
      (lt_of_le_of_lt ((le_max_right M₁ M₂).trans (le_max_right 8 _)) hr_gtM) fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqS, hv2⟩
    rcases Finset.mem_filter.mp hqS with ⟨hqM, hqr⟩
    have heEA : P.m.factorization q ∈ E_A := hr_in_EA q hqM hqr
    exact ⟨Nat.prime_of_mem_primeFactors hqM, (hE _ heEA).1,
      (Finset.le_sup (f := id) heEA).trans (le_max_right 1 _), hq_scale q hqM,
      (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqM)).mpr hv2⟩
  have hval_le_S : 2 * P.m.factorization r ≤ D₀ + S.card := by
    rw [hval_S]
    have hsum_le : ∑ q ∈ S, v q ≤ S.card + S₂.card := calc
      ∑ q ∈ S, v q ≤ ∑ q ∈ S, (1 + if 2 ≤ v q then 1 else 0) := Finset.sum_le_sum fun q hq ↦ by
        have := hv_le2 q hq; split_ifs <;> omega
      _ = S.card + S₂.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    omega
  set E_act := E_A.filter fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)
  have hS_sub : S ⊆ E_act.biUnion fun e ↦ S.filter fun q ↦ P.m.factorization q = e := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
    set e_q := P.m.factorization q
    have heq_mem : e_q ∈ E_A := hr_in_EA q hqM hqr
    have hLp : (2 * e_q + 1).Prime := (hE e_q heq_mem).2
    have hne_er : e_q ≠ P.m.factorization r := by
      intro heq
      have hno := opn_no_monochromatic_edge_of_not_prime_dvd_succ hodd hperf P (hE e_q heq_mem).1
        (fun ℓ hℓ ↦ by
          have hℓeq : ℓ = 2 * e_q + 1 :=
            (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hℓ) hLp).mp
              (Nat.dvd_of_mem_primeFactors hℓ)
          rw [hℓeq]; exact hndvd e_q heq_mem)
      exact hno q hqM r hrM (params_factorization_eq_two_mul_zp P hqM).2
        (by rw [(params_factorization_eq_two_mul_zp P hrM).2, heq]) hqr
    have hr_ndvd_L : ¬ r ∣ 2 * e_q + 1 := fun hd ↦
      hndvd e_q heq_mem ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
    have hgcd_ne1 : Nat.gcd (r - 1) (2 * e_q + 1) ≠ 1 := fun h1 ↦
      no_dvd_sigma_prime_pow_of_gcd_eq_one hrp (Nat.prime_of_mem_primeFactors hqM)
        (by omega : 1 ≤ 2 * e_q + 1) hr_ndvd_L h1
        (by simpa only [Nat.add_sub_cancel] using hqr)
    have hL_dvd : (2 * e_q + 1) ∣ (r - 1) := by
      rcases (Nat.dvd_prime hLp).mp (Nat.gcd_dvd_right (r - 1) (2 * e_q + 1)) with h1 | hEq
      · exact absurd h1 hgcd_ne1
      · exact hEq ▸ Nat.gcd_dvd_left (r - 1) (2 * e_q + 1)
    exact Finset.mem_biUnion.mpr ⟨e_q, Finset.mem_filter.mpr ⟨heq_mem, hne_er, hL_dvd⟩,
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  have hS_card : S.card ≤ ∑ e ∈ E_act, 2 * e := by
    refine (Finset.card_le_card hS_sub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun e he ↦ ?_))
    have heE := (Finset.mem_filter.mp he).1
    have hLp := (hE e heE).2
    have hr_ndvd_L : ¬ r ∣ 2 * e + 1 := fun hd ↦
      hndvd e heE ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
    set Se := S.filter fun q ↦ P.m.factorization q = e
    have hfeq : Se.filter (fun q ↦ q < 2 * r) = Se :=
      Finset.filter_true_of_mem fun q hq ↦ hq_lt_2r q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    rw [← hfeq]
    exact small_in_deg_le_two_exp_zp hrp hr_odd hr_ndvd_L fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS, hqe⟩
      rcases Finset.mem_filter.mp hqS with ⟨hqM, hqr⟩
      exact ⟨Nat.prime_of_mem_primeFactors hqM, odd_of_odd_mem_primeFactors_zp hodd (hm_sub_n hqM),
        hqe ▸ hqr⟩
  omega

private theorem clean_A_card_multicolor_le_zp {A A_leak B E_A : Finset ℕ} {eA : ℕ → ℕ}
    (hE : ∀ e ∈ E_A, 1 ≤ e) (hBne : B.Nonempty)
    (hA : ∀ q ∈ A, q.Prime ∧ Odd q ∧ eA q ∈ E_A ∧
      2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1))
    (hB : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1)
    (hclean : ∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) :
    A.card ≤ (∑ e ∈ E_A, 2 * e) * B.card + A_leak.card := by
  classical
  have hsub : A \ A_leak ⊆ B.biUnion fun r ↦
      (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).filter fun q ↦ q < 2 * r := by
    intro q hq
    have hqA := (Finset.mem_sdiff.mp hq).1
    have hqp := (hA q hqA).1
    have heq : 1 ≤ eA q := hE _ (hA q hqA).2.2.1
    have hσ_gt1 : 1 < σ 1 (q ^ (2 * eA q)) := by
      rw [sigma_one_prime_pow hqp]
      have hsub01 : ({0, 1} : Finset ℕ) ⊆ Finset.range (2 * eA q + 1) := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]; omega
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub01
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
      have := hqp.two_le; omega
    set Pq := (σ 1 (q ^ (2 * eA q))).primeFactors
    have hPq_ne : Pq.Nonempty := Nat.nonempty_primeFactors.mpr hσ_gt1
    have hsc : 2 * q ^ (2 * eA q) ≤ (Pq.min' hPq_ne) ^ (2 * eA q + 1) :=
      (hA q hqA).2.2.2.trans
        (Nat.pow_le_pow_left (Finset.min'_le B _ (hclean q hq (Finset.min'_mem Pq hPq_ne))) _)
    have hlt := (iso_scalar_omega_le_and_lt_two_max hqp heq hPq_ne
      Finset.Subset.rfl (one_mul _) (Nat.one_le_pow _ _ (by decide)) hsc).2.2 rfl
    exact Finset.mem_biUnion.mpr ⟨Pq.max' hPq_ne, hclean q hq (Finset.max'_mem Pq hPq_ne),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hqA, Nat.dvd_of_mem_primeFactors (Finset.max'_mem Pq hPq_ne)⟩, by omega⟩⟩
  have hcl_le : (A \ A_leak).card ≤ (∑ e ∈ E_A, 2 * e) * B.card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hsum : (∑ r ∈ B, ((A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).filter
        fun q ↦ q < 2 * r).card) ≤ ∑ _r ∈ B, (∑ e ∈ E_A, 2 * e) :=
      Finset.sum_le_sum fun r hr ↦ by
        set Sf := (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).filter fun q ↦ q < 2 * r
        have hcol : Sf ⊆ E_A.biUnion fun e ↦
            ((A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).filter fun q ↦ eA q = e).filter
              fun q ↦ q < 2 * r := fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqF, hqlt⟩
          have hqA := (Finset.mem_filter.mp hqF).1
          exact Finset.mem_biUnion.mpr ⟨eA q, (hA q hqA).2.2.1,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqF, rfl⟩, hqlt⟩⟩
        refine (Finset.card_le_card hcol).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun e he ↦ ?_))
        exact small_in_deg_le_two_exp_zp (hB r hr).1 (hB r hr).2.1 ((hB r hr).2.2 e he)
          fun q hq ↦ by
            rcases Finset.mem_filter.mp hq with ⟨hqF, hqe⟩
            rcases Finset.mem_filter.mp hqF with ⟨hqA, hqr⟩
            exact ⟨(hA q hqA).1, (hA q hqA).2.1, hqe ▸ hqr⟩
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using hsum
  have hcov : A ⊆ (A \ A_leak) ∪ A_leak := fun q hq ↦ by
    by_cases hl : q ∈ A_leak
    · exact Finset.mem_union_right _ hl
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hl⟩)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right hcl_le _))

/-- **Zero-`Poly` `k`-Color Leaking Cascade Kill & Polynomial-Band Abundancy Vanishing (`ABC` + Rank-2 `JRB`)**:
for any nonempty finite exponent set `E_A` (`∀ e ∈ E_A, 1 ≤ e`) and `1 ≤ a, b` with `2 * b < 3 * a`,
there exist `D₀ : ℕ` and `M > 0` (ZERO `Poly = 0`!) such that for every `V_B ≥ S_E + D₀ + 1`,
setting `Δ := V_B - D₀ - S_E`, `ρ := 1 + S_E (2 e_max - 1) / Δ`, and `γ := log ρ / log 2`:
1. `(B.card : ℝ) ≤ (ρ / (2 * e_max - 1)) * (B_max / B_min) ^ γ * (A_leak.card : ℝ)` and
   `(A.card : ℝ) ≤ S_E * (B.card : ℝ) + (A_leak.card : ℝ)`;
2. Under polynomial band `B_max ≤ B_min ^ (1 + δ)` and leakage `|A_leak| ≤ C₀ * B_min ^ β` with
   `β + δ * γ < 1`, `∑_{q ∈ A ∪ B} 1 / q ≤ C₂ * B_min ^ (-(1 - β - δ * γ))`. -/
theorem opn_multicolor_leaking_cascade_kill_and_abundancy_zero_poly
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (E_A : Finset ℕ) (hEne : E_A.Nonempty) (hE : ∀ e ∈ E_A, 1 ≤ e)
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : 2 * b < 3 * a) :
    let S_E := ∑ e ∈ E_A, 2 * e
    let e_max := E_A.sup id
    ∃ (D₀ : ℕ) (M : ℝ), 0 < M ∧
      ∀ (V_B : ℕ), S_E + D₀ + 1 ≤ V_B →
        let Δ := V_B - D₀ - S_E
        let ρ : ℝ := 1 + ((S_E * (2 * e_max - 1) : ℕ) : ℝ) / (Δ : ℝ)
        let γ : ℝ := Real.log ρ / Real.log 2
        (∀ (n : ℕ), Odd n → Nat.Perfect n →
          ∀ (A A_leak B : Finset ℕ) (eA : ℕ → ℕ) (hBne : B.Nonempty),
            A ⊆ n.primeFactors → B ⊆ n.primeFactors →
            M < (B.min' hBne : ℝ) →
            (∀ r ∈ B, ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1) →
            (∀ q ∈ A, eA q ∈ E_A ∧ n.factorization q = 2 * eA q ∧
              2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1) ∧
              q ^ a ≤ (B.min' hBne) ^ b) →
            (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) →
            (∀ r ∈ B, V_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
            (B.card : ℝ) ≤
              (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) *
                ((B.max' hBne : ℝ) / (B.min' hBne : ℝ)) ^ γ * (A_leak.card : ℝ) ∧
            (A.card : ℝ) ≤ (S_E : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ)) ∧
        (∀ {δ β C₀ : ℝ}, 0 ≤ δ → 0 ≤ β → 0 < C₀ → β + δ * γ < 1 →
          ∃ C₂ : ℝ, 0 < C₂ ∧
            ∀ (n : ℕ), Odd n → Nat.Perfect n →
              ∀ (A A_leak B : Finset ℕ) (eA : ℕ → ℕ) (hBne : B.Nonempty),
                A ⊆ n.primeFactors → B ⊆ n.primeFactors →
                M < (B.min' hBne : ℝ) →
                (∀ r ∈ B, ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1) →
                (∀ q ∈ A, eA q ∈ E_A ∧ n.factorization q = 2 * eA q ∧
                  B.min' hBne ≤ q ∧
                  2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1) ∧
                  q ^ a ≤ (B.min' hBne) ^ b) →
                (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) →
                (∀ r ∈ B, V_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
                (B.max' hBne : ℝ) ≤ (B.min' hBne : ℝ) ^ (1 + δ) →
                (A_leak.card : ℝ) ≤ C₀ * (B.min' hBne : ℝ) ^ β →
                ∑ q ∈ A ∪ B, (1 : ℝ) / (q : ℝ) ≤
                  C₂ * (B.min' hBne : ℝ) ^ (-(1 - β - δ * γ))) := by
  classical
  dsimp only
  set S_E := ∑ e ∈ E_A, 2 * e
  set e_max := E_A.sup id
  obtain ⟨e₀, he₀_mem, he₀_eq⟩ := Finset.exists_mem_eq_sup E_A hEne id
  have he_max_ge1 : 1 ≤ e_max := by rw [show e_max = e₀ from he₀_eq]; exact hE e₀ he₀_mem
  have hSE_ge2 : 2 ≤ S_E := by
    have h1 := Finset.single_le_sum (f := fun e ↦ 2 * e) (fun _ _ ↦ Nat.zero_le _) he₀_mem
    have := hE e₀ he₀_mem; omega
  obtain ⟨M₁, hM₁_pos, hABC_cap⟩ :=
    finite_exp_abc_cubic_cap_zp hABC E_A hE a b ha hb (by omega)
  obtain ⟨D₀, M₂, hM₂_pos, hJRB_cap⟩ :=
    iso_scalar_mixed_exp_shared_square_card_le_zero_poly hJ e_max a b he_max_ge1 ha hb hba
  refine ⟨D₀, max M₁ M₂, lt_of_lt_of_le hM₁_pos (le_max_left _ _), fun V_B hVB ↦ ?_⟩
  set Δ := V_B - D₀ - S_E
  have hΔ : 1 ≤ Δ := by omega
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have h2e1_pos : (0 : ℝ) < ((2 * e_max - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set ρ : ℝ := 1 + ((S_E * (2 * e_max - 1) : ℕ) : ℝ) / (Δ : ℝ)
  set γ : ℝ := Real.log ρ / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ_gt1 : 1 < ρ := by
    dsimp only [ρ]
    have hnum : (0 : ℝ) < ((S_E * (2 * e_max - 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    linarith [div_pos hnum hΔ_pos]
  have hρ_pos : 0 < ρ := by linarith
  have hγ_pos : 0 < γ := div_pos (Real.log_pos hρ_gt1) hlog2_pos
  have hρ_eq_div : ρ = ((Δ + S_E * (2 * e_max - 1) : ℕ) : ℝ) / (Δ : ℝ) := by
    dsimp only [ρ]; push_cast; field_simp [hΔ_pos.ne']
  have hpeel_core : ∀ (n : ℕ), Odd n → Nat.Perfect n →
      ∀ (A A_leak B : Finset ℕ) (eA : ℕ → ℕ) (hBne : B.Nonempty),
        A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        max M₁ M₂ < (B.min' hBne : ℝ) →
        (∀ r ∈ B, ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1) →
        (∀ q ∈ A, eA q ∈ E_A ∧ n.factorization q = 2 * eA q ∧
          2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1) ∧
          q ^ a ≤ (B.min' hBne) ^ b) →
        (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * eA q))).primeFactors ⊆ B) →
        (∀ r ∈ B, V_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r) →
        (B.card : ℝ) ≤
          (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) *
            ((B.max' hBne : ℝ) / (B.min' hBne : ℝ)) ^ γ * (A_leak.card : ℝ) ∧
        (A.card : ℝ) ≤ (S_E : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ) := by
    intro n hodd _hperf A A_leak B eA hBne hAsub hBsub hMlt hndvd hAinfo hclean hval
    have hA_p : ∀ q ∈ A, q.Prime ∧ Odd q ∧ eA q ∈ E_A ∧
        2 * q ^ (2 * eA q) ≤ (B.min' hBne) ^ (2 * eA q + 1) :=
      fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors (hAsub hq),
        odd_of_odd_mem_primeFactors_zp hodd (hAsub hq), (hAinfo q hq).1, (hAinfo q hq).2.2.1⟩
    have hB_p : ∀ r ∈ B, r.Prime ∧ Odd r ∧ ∀ e ∈ E_A, ¬ r ∣ 2 * e + 1 :=
      fun r hr ↦ ⟨Nat.prime_of_mem_primeFactors (hBsub hr),
        odd_of_odd_mem_primeFactors_zp hodd (hBsub hr), hndvd r hr⟩
    have hdeg : ∀ r ∈ B, V_B - D₀ ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))).card := by
      intro r hr
      have hrp := (hB_p r hr).1
      have hr_gt_M : max M₁ M₂ < (r : ℝ) :=
        lt_of_lt_of_le hMlt (by exact_mod_cast Finset.min'_le B r hr)
      have hsc_r : ∀ q ∈ A, q ^ a ≤ r ^ b := fun q hq ↦
        (hAinfo q hq).2.2.2.trans (Nat.pow_le_pow_left (Finset.min'_le B r hr) b)
      have hσ_ne0 : ∀ q ∈ A, σ 1 (q ^ (2 * eA q)) ≠ 0 := fun q hq ↦
        (Nat.pos_of_mul_pos_left (sigma_triple_valid (hA_p q hq).1 (eA q)).2.1).ne'
      set Sr := A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * eA q))
      let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * eA q))).factorization r
      have hv_le2 : ∀ q ∈ Sr, v q ≤ 2 := by
        intro q hq
        by_contra h3
        have hqA := (Finset.mem_filter.mp hq).1
        have hd3 : r ^ 3 ∣ σ 1 (q ^ (2 * eA q)) :=
          (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqA)).mpr (by dsimp only [v] at h3; omega)
        have hleM : (r : ℝ) ≤ max M₁ M₂ :=
          (hABC_cap (eA q) (hAinfo q hqA).1 q r (hA_p q hqA).1 hrp (hsc_r q hqA) hd3).trans
            (le_max_left M₁ M₂)
        linarith
      set S₂ := Sr.filter fun q ↦ 2 ≤ v q
      have hS₂_le : S₂.card ≤ D₀ := by
        refine hJRB_cap S₂ eA r hrp (lt_of_le_of_lt (le_max_right M₁ M₂) hr_gt_M) fun q hq ↦ ?_
        rcases Finset.mem_filter.mp hq with ⟨hqSr, hv2⟩
        have hqA := (Finset.mem_filter.mp hqSr).1
        exact ⟨(hA_p q hqA).1, hE _ (hAinfo q hqA).1, Finset.le_sup (f := id) (hAinfo q hqA).1,
          hsc_r q hqA, (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqA)).mpr hv2⟩
      have hsum_eq : ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r = ∑ q ∈ Sr, v q := by
        rw [Finset.sum_congr rfl fun q hq ↦ by rw [(hAinfo q hq).2.1]]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqA hqnS ↦
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqnS (Finset.mem_filter.mpr ⟨hqA, hd⟩)
      have hsum_le : ∑ q ∈ Sr, v q ≤ Sr.card + S₂.card := calc
        ∑ q ∈ Sr, v q ≤ ∑ q ∈ Sr, (1 + if 2 ≤ v q then 1 else 0) := Finset.sum_le_sum fun q hq ↦ by
          have := hv_le2 q hq; split_ifs <;> omega
        _ = Sr.card + S₂.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      have hvalr := hval r hr
      omega
    set bMin := B.min' hBne; set bMax := B.max' hBne
    have hbMin_pos : 0 < bMin := (hB_p bMin (Finset.min'_mem B hBne)).1.pos
    have hbMin_le_max : bMin ≤ bMax := Finset.min'_le B bMax (Finset.max'_mem B hBne)
    set L : ℕ := Nat.log 2 (bMax / bMin) + 1
    have hband : bMax < 2 ^ L * bMin := by
      have h1 : bMax / bMin < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (bMax / bMin)
      have h2 : bMax < bMin * (bMax / bMin + 1) := Nat.lt_mul_div_succ bMax hbMin_pos
      have h3 : (bMax / bMin + 1) * bMin ≤ 2 ^ L * bMin := Nat.mul_le_mul_right bMin (by omega)
      linarith
    have hpeel := iso_scalar_multicolor_dyadic_peeling_sharp (K := V_B - D₀) (L := L)
      hE hBne (by omega) hA_p hB_p hdeg hclean hband
    dsimp only at hpeel
    have hpeel_le : (2 * e_max - 1) * Δ ^ L * B.card ≤
        (Δ + S_E * (2 * e_max - 1)) ^ L * A_leak.card :=
      hpeel.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have hpeel_R : ((2 * e_max - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L * (B.card : ℝ) ≤
        ((Δ + S_E * (2 * e_max - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ) := by
      exact_mod_cast hpeel_le
    have hB_le_rhoL : (B.card : ℝ) ≤ (1 / ((2 * e_max - 1 : ℕ) : ℝ)) * ρ ^ L * (A_leak.card : ℝ) := by
      rw [hρ_eq_div, div_pow]
      have hden_pos : (0 : ℝ) < ((2 * e_max - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L :=
        mul_pos h2e1_pos (pow_pos hΔ_pos L)
      have h1 := (le_div_iff₀ hden_pos).mpr (by
        linarith : (B.card : ℝ) * (((2 * e_max - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L) ≤
          ((Δ + S_E * (2 * e_max - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ))
      calc (B.card : ℝ) ≤ (((Δ + S_E * (2 * e_max - 1) : ℕ) : ℝ) ^ L * (A_leak.card : ℝ)) /
            (((2 * e_max - 1 : ℕ) : ℝ) * (Δ : ℝ) ^ L) := h1
        _ = (1 / ((2 * e_max - 1 : ℕ) : ℝ)) *
            (((Δ + S_E * (2 * e_max - 1) : ℕ) : ℝ) ^ L / (Δ : ℝ) ^ L) * (A_leak.card : ℝ) := by
              field_simp [h2e1_pos.ne', (pow_pos hΔ_pos L).ne']
    have h2_rpow_γ : (2 : ℝ) ^ γ = ρ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [γ]
      rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hρ_pos]
    have h2L_le : ((2 ^ L : ℕ) : ℝ) ≤ 2 * ((bMax : ℝ) / (bMin : ℝ)) := by
      have hdiv_ne0 : bMax / bMin ≠ 0 := (Nat.div_pos hbMin_le_max hbMin_pos).ne'
      have hR : ((2 ^ Nat.log 2 (bMax / bMin) : ℕ) : ℝ) ≤ (bMax : ℝ) / (bMin : ℝ) :=
        le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hdiv_ne0) Nat.cast_div_le
      have hL_cast : ((2 ^ L : ℕ) : ℝ) = 2 * ((2 ^ Nat.log 2 (bMax / bMin) : ℕ) : ℝ) := by
        dsimp only [L]; rw [pow_succ']; push_cast; ring
      linarith
    have hrhoL_le : ρ ^ L ≤ ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := by
      have hratio_nn : 0 ≤ (bMax : ℝ) / (bMin : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        ρ ^ L = ((2 : ℝ) ^ γ) ^ L := by rw [h2_rpow_γ]
        _ = ((2 : ℝ) ^ L) ^ γ := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ γ), ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm]
        _ ≤ (2 * ((bMax : ℝ) / (bMin : ℝ))) ^ γ := by
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using
                Real.rpow_le_rpow (by positivity) h2L_le hγ_pos.le
        _ = (2 : ℝ) ^ γ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := Real.mul_rpow (by norm_num) hratio_nn
        _ = ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ := by rw [h2_rpow_γ]
    have hB_final : (B.card : ℝ) ≤
        (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * ((bMax : ℝ) / (bMin : ℝ)) ^ γ * (A_leak.card : ℝ) := calc
      (B.card : ℝ) ≤ (1 / ((2 * e_max - 1 : ℕ) : ℝ)) * ρ ^ L * (A_leak.card : ℝ) := hB_le_rhoL
      _ ≤ (1 / ((2 * e_max - 1 : ℕ) : ℝ)) * (ρ * ((bMax : ℝ) / (bMin : ℝ)) ^ γ) * (A_leak.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrhoL_le (one_div_nonneg.mpr h2e1_pos.le))
              (Nat.cast_nonneg _)
      _ = (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * ((bMax : ℝ) / (bMin : ℝ)) ^ γ * (A_leak.card : ℝ) := by ring
    have hA_final : (A.card : ℝ) ≤ (S_E : ℝ) * (B.card : ℝ) + (A_leak.card : ℝ) := by
      exact_mod_cast clean_A_card_multicolor_le_zp hE hBne hA_p hB_p hclean
    exact ⟨hB_final, hA_final⟩
  refine ⟨hpeel_core, fun {δ β C₀} hδ _hβ hC₀ _hsub1 ↦ ?_⟩
  let C₂ : ℝ := (((S_E : ℝ) + 1) * (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) + 1) * C₀
  refine ⟨C₂, by positivity, fun n hodd hperf A A_leak B eA hBne hAsub hBsub hMlt hndvd
      hAinfo hclean hval hband hleak ↦ ?_⟩
  obtain ⟨hB_bd, hA_bd⟩ := hpeel_core n hodd hperf A A_leak B eA hBne hAsub hBsub hMlt hndvd
    (fun q hq ↦ ⟨(hAinfo q hq).1, (hAinfo q hq).2.1, (hAinfo q hq).2.2.2.1, (hAinfo q hq).2.2.2.2⟩)
    hclean hval
  set X : ℝ := (B.min' hBne : ℝ)
  have hX_ge1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hBsub (Finset.min'_mem B hBne))).one_le
  have hX_pos : 0 < X := by linarith
  have hratio : ((B.max' hBne : ℝ) / X) ^ γ ≤ X ^ (δ * γ) := by
    have h1 : (B.max' hBne : ℝ) / X ≤ X ^ δ := by
      rw [div_le_iff₀ hX_pos]
      calc (B.max' hBne : ℝ) ≤ X ^ (1 + δ) := hband
        _ = X ^ (1 : ℝ) * X ^ δ := Real.rpow_add hX_pos 1 δ
        _ = X ^ δ * X := by rw [Real.rpow_one]; ring
    calc ((B.max' hBne : ℝ) / X) ^ γ ≤ (X ^ δ) ^ γ :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hX_pos.le) h1 hγ_pos.le
      _ = X ^ (δ * γ) := (Real.rpow_mul hX_pos.le δ γ).symm
  have hB_pow : (B.card : ℝ) ≤ (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * C₀ * X ^ (β + δ * γ) := calc
    (B.card : ℝ) ≤ (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * ((B.max' hBne : ℝ) / X) ^ γ * (A_leak.card : ℝ) := hB_bd
    _ ≤ (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * X ^ (δ * γ) * (C₀ * X ^ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hleak
            (Nat.cast_nonneg _) (by positivity)
    _ = (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * C₀ * (X ^ β * X ^ (δ * γ)) := by ring
    _ = (ρ / ((2 * e_max - 1 : ℕ) : ℝ)) * C₀ * X ^ (β + δ * γ) := by rw [← Real.rpow_add hX_pos]
  have hleak_pow : (A_leak.card : ℝ) ≤ C₀ * X ^ (β + δ * γ) :=
    hleak.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith [mul_nonneg hδ hγ_pos.le])) hC₀.le)
  have hunion_card : ((A ∪ B).card : ℝ) ≤ C₂ * X ^ (β + δ * γ) := by
    have hcu : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast Finset.card_union_le A B
    have h2 := mul_le_mul_of_nonneg_left hB_pow (by positivity : (0 : ℝ) ≤ (S_E : ℝ) + 1)
    dsimp only [C₂]; linarith
  have hmem_ge : ∀ q ∈ A ∪ B, X ≤ (q : ℝ) := fun q hq ↦ by
    dsimp only [X]
    rcases Finset.mem_union.mp hq with hqA | hqB
    · exact_mod_cast (hAinfo q hqA).2.2.1
    · exact_mod_cast Finset.min'_le B q hqB
  calc
    ∑ q ∈ A ∪ B, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ A ∪ B, (1 : ℝ) / X :=
          Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le hX_pos (hmem_ge q hq)
    _ = ((A ∪ B).card : ℝ) / X := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (C₂ * X ^ (β + δ * γ)) / X := div_le_div_of_nonneg_right hunion_card hX_pos.le
    _ = C₂ * (X ^ (β + δ * γ) / X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = C₂ * X ^ (-(1 - β - δ * γ)) := by rw [← Real.rpow_sub hX_pos]; congr 2; ring

/-- **Zero-`JRB` Sharp Sub-Scale `k`-Color Rigidity & Tripartite `(6, 10, 12)` Specialization (`ABC` Alone, Arbitrary `P.α`)**:
for any finite prime-exponent color set `E_set` (`∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime`) and
strict sub-scale `1 ≤ b < a`, under `ABCConjectureStmt` ALONE (ZERO `JRB`, ZERO `Poly`, arbitrary
`P.α`):
1. Every `r ∈ P.m.primeFactors` above `M` with `¬ r ∣ σ 1 (P.p ^ P.α)` whose `P.m`-in-neighbors
   lie in `E_set` with `q ^ a ≤ r ^ b` satisfies the SHARP (zero `+1` slack!) inequality
   `2 * P.m.factorization r ≤ ∑ e ∈ E_set.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e`;
2. Specializing to `E_set = {3, 5, 6}` forces `(e_r = 5 → r % 13 = 1) ∧ (e_r = 6 → r % 77 = 1) ∧
   (e_r = 3 → r % 11 = 1 ∨ r % 13 = 1)`. -/
theorem opn_subscale_kcolor_and_tripartite_6_10_12_rigidity_of_abc
    (hABC : ABCConjectureStmt) (E_set : Finset ℕ) (hE : ∀ e ∈ E_set, 1 ≤ e ∧ (2 * e + 1).Prime)
    (a b : ℕ) (hb : 1 ≤ b) (hba : b < a) :
    (∃ M : ℝ, 0 < M ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        (∀ e ∈ E_set, ¬ (2 * e + 1) ∣ n) →
        ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → ¬ r ∣ σ 1 (P.p ^ P.α) →
          (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
            q ^ a ≤ r ^ b ∧ P.m.factorization q ∈ E_set) →
          2 * P.m.factorization r ≤
            ∑ e ∈ E_set.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e) ∧
    (∃ M₆ : ℝ, 0 < M₆ ∧
      ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        (¬ 7 ∣ n ∧ ¬ 11 ∣ n ∧ ¬ 13 ∣ n) →
        ∀ r ∈ P.m.primeFactors, M₆ < (r : ℝ) → ¬ r ∣ σ 1 (P.p ^ P.α) →
          (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
            q ^ a ≤ r ^ b ∧ P.m.factorization q ∈ ({3, 5, 6} : Finset ℕ)) →
          (P.m.factorization r = 5 → r % 13 = 1) ∧
          (P.m.factorization r = 6 → r % 77 = 1) ∧
          (P.m.factorization r = 3 → r % 11 = 1 ∨ r % 13 = 1)) := by
  classical
  have hgen : ∀ (Es : Finset ℕ), (∀ e ∈ Es, 1 ≤ e ∧ (2 * e + 1).Prime) →
      ∃ M : ℝ, 0 < M ∧
        ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          (∀ e ∈ Es, ¬ (2 * e + 1) ∣ n) →
          ∀ r ∈ P.m.primeFactors, M < (r : ℝ) → ¬ r ∣ σ 1 (P.p ^ P.α) →
            (∀ q ∈ P.m.primeFactors, r ∣ σ 1 (q ^ (2 * P.m.factorization q)) →
              q ^ a ≤ r ^ b ∧ P.m.factorization q ∈ Es) →
            2 * P.m.factorization r ≤
              ∑ e ∈ Es.filter (fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)), 2 * e := by
    intro Es hEs
    let E_cap : ℕ := max 1 (Es.sup id)
    obtain ⟨M, hM_pos, hsub_cap⟩ :=
      subscale_sigma_valuation_le_one_of_abc hABC E_cap a b (le_max_left _ _) hb hba
    refine ⟨M, hM_pos, fun n hodd hperf P hndvd r hrM hr_gtM hr_ndvd_σp hr_in_Es ↦ ?_⟩
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hn0 : n ≠ 0 := hperf.2.ne'
    have hm_sub_n : P.m.primeFactors ⊆ n.primeFactors := fun x hx ↦ by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hx, ?_, hn0⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hx) (by decide)) _
    have hrn : r ∈ n.primeFactors := hm_sub_n hrM
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrn
    have hr_odd : Odd r := odd_of_odd_mem_primeFactors_zp hodd hrn
    have hσ_mul : σ 1 (P.p ^ P.α) * ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) = 2 * n := by
      have hσm : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      rw [← hσm, P.hsigma_p, P.hsigma_m]
      conv_rhs => rw [P.hn_eq]
      ring
    have hσ_ne0 : ∀ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) ≠ 0 := fun q hq ↦
      (Nat.pos_of_mul_pos_left (sigma_triple_valid (Nat.prime_of_mem_primeFactors hq) _).2.1).ne'
    have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 := by
      rw [sigma_one_prime_pow P.hp_prime]
      exact (Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).ne'
    have hval_eq : 2 * P.m.factorization r =
        ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * P.m.factorization q))).factorization r := by
      have h2r0 : (2 : ℕ).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ by
          have := Nat.le_of_dvd (by decide) hd
          have := hrp.two_le; have := Nat.odd_iff.mp hr_odd; omega
      have hfact := congrArg (fun x ↦ x.factorization r) hσ_mul
      rw [Nat.factorization_mul hσp_ne0 (Finset.prod_ne_zero_iff.mpr hσ_ne0),
        add_apply, Nat.factorization_eq_zero_of_not_dvd hr_ndvd_σp, zero_add,
        Nat.factorization_prod_apply hσ_ne0, Nat.factorization_mul (by decide) hn0,
        add_apply, h2r0, zero_add, (params_factorization_eq_two_mul_zp P hrM).2] at hfact
      exact hfact.symm
    set S := P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))
    let v : ℕ → ℕ := fun q ↦ (σ 1 (q ^ (2 * P.m.factorization q))).factorization r
    have hval_S : 2 * P.m.factorization r = ∑ q ∈ S, v q := by
      rw [hval_eq]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqnS ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hqnS (Finset.mem_filter.mpr ⟨hq, hd⟩)
    have hv_le1 : ∀ q ∈ S, v q ≤ 1 := by
      intro q hq
      by_contra h2
      rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
      obtain ⟨hqa, heEs⟩ := hr_in_Es q hqM hqr
      have hd2 : r ^ 2 ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
        (hrp.pow_dvd_iff_le_factorization (hσ_ne0 q hqM)).mpr (by dsimp only [v] at h2; omega)
      have hleM := hsub_cap q (P.m.factorization q) r (Nat.prime_of_mem_primeFactors hqM) hrp
        ((Finset.le_sup (f := id) heEs).trans (le_max_right 1 _)) hqa hd2
      linarith
    have hval_le_S : 2 * P.m.factorization r ≤ S.card := by
      rw [hval_S]
      calc ∑ q ∈ S, v q ≤ ∑ _q ∈ S, 1 := Finset.sum_le_sum hv_le1
        _ = S.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hq_lt_2r : ∀ q ∈ S, q < 2 * r := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
      have hqa : q ^ a ≤ r ^ b := (hr_in_Es q hqM hqr).1
      have hlt_pow : q ^ a < r ^ a := lt_of_le_of_lt hqa (Nat.pow_lt_pow_right hrp.one_lt hba)
      have hqr_lt : q < r := by
        by_contra hge
        have : r ^ a ≤ q ^ a := Nat.pow_le_pow_left (by omega) a
        omega
      omega
    set E_act := Es.filter fun e ↦ e ≠ P.m.factorization r ∧ (2 * e + 1) ∣ (r - 1)
    have hS_sub : S ⊆ E_act.biUnion fun e ↦ S.filter fun q ↦ P.m.factorization q = e := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqM, hqr⟩
      set e_q := P.m.factorization q
      have heq_mem : e_q ∈ Es := (hr_in_Es q hqM hqr).2
      have hLp : (2 * e_q + 1).Prime := (hEs e_q heq_mem).2
      have hne_er : e_q ≠ P.m.factorization r := by
        intro heq
        have hno := opn_no_monochromatic_edge_of_not_prime_dvd_succ hodd hperf P (hEs e_q heq_mem).1
          (fun ℓ hℓ ↦ by
            have hℓeq : ℓ = 2 * e_q + 1 :=
              (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hℓ) hLp).mp
                (Nat.dvd_of_mem_primeFactors hℓ)
            rw [hℓeq]; exact hndvd e_q heq_mem)
        exact hno q hqM r hrM (params_factorization_eq_two_mul_zp P hqM).2
          (by rw [(params_factorization_eq_two_mul_zp P hrM).2, heq]) hqr
      have hr_ndvd_L : ¬ r ∣ 2 * e_q + 1 := fun hd ↦
        hndvd e_q heq_mem ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
      have hgcd_ne1 : Nat.gcd (r - 1) (2 * e_q + 1) ≠ 1 := fun h1 ↦
        no_dvd_sigma_prime_pow_of_gcd_eq_one hrp (Nat.prime_of_mem_primeFactors hqM)
          (by omega : 1 ≤ 2 * e_q + 1) hr_ndvd_L h1
          (by simpa only [Nat.add_sub_cancel] using hqr)
      have hL_dvd : (2 * e_q + 1) ∣ (r - 1) := by
        rcases (Nat.dvd_prime hLp).mp (Nat.gcd_dvd_right (r - 1) (2 * e_q + 1)) with h1 | hEq
        · exact absurd h1 hgcd_ne1
        · exact hEq ▸ Nat.gcd_dvd_left (r - 1) (2 * e_q + 1)
      exact Finset.mem_biUnion.mpr ⟨e_q, Finset.mem_filter.mpr ⟨heq_mem, hne_er, hL_dvd⟩,
        Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
    have hS_card : S.card ≤ ∑ e ∈ E_act, 2 * e := by
      refine (Finset.card_le_card hS_sub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun e he ↦ ?_))
      have heE := (Finset.mem_filter.mp he).1
      have hLp := (hEs e heE).2
      have hr_ndvd_L : ¬ r ∣ 2 * e + 1 := fun hd ↦
        hndvd e heE ((Nat.prime_dvd_prime_iff_eq hrp hLp).mp hd ▸ Nat.dvd_of_mem_primeFactors hrn)
      set Se := S.filter fun q ↦ P.m.factorization q = e
      have hfeq : Se.filter (fun q ↦ q < 2 * r) = Se :=
        Finset.filter_true_of_mem fun q hq ↦ hq_lt_2r q (Finset.mem_filter.mp hq).1
      rw [← hfeq]
      exact small_in_deg_le_two_exp_zp hrp hr_odd hr_ndvd_L fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqS, hqe⟩
        rcases Finset.mem_filter.mp hqS with ⟨hqM, hqr⟩
        exact ⟨Nat.prime_of_mem_primeFactors hqM, odd_of_odd_mem_primeFactors_zp hodd (hm_sub_n hqM),
          hqe ▸ hqr⟩
    exact hval_le_S.trans hS_card
  refine ⟨hgen E_set hE, ?_⟩
  have hE6 : ∀ e ∈ ({3, 5, 6} : Finset ℕ), 1 ≤ e ∧ (2 * e + 1).Prime := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, by norm_num⟩
  obtain ⟨M₆, hM₆_pos, hrig⟩ := hgen ({3, 5, 6} : Finset ℕ) hE6
  refine ⟨M₆, hM₆_pos, fun n hodd hperf P ⟨hn7, hn11, hn13⟩ r hrM hr_gtM hr_ndvd hr_in ↦ ?_⟩
  have hndvd : ∀ e ∈ ({3, 5, 6} : Finset ℕ), ¬ (2 * e + 1) ∣ n := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hr1 : 1 ≤ r := (Nat.prime_of_mem_primeFactors hrM).one_le
  have h1 := hrig n hodd hperf P hndvd r hrM hr_gtM hr_ndvd hr_in
  have hsum_expand : ∀ p : ℕ → Prop, [DecidablePred p] →
      ∑ e ∈ ({3, 5, 6} : Finset ℕ).filter p, 2 * e =
        (if p 3 then 6 else 0) + (if p 5 then 10 else 0) + (if p 6 then 12 else 0) := by
    intro p _
    rw [Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  refine ⟨fun h5 ↦ ?_, fun h6 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [h5, hsum_expand] at h1
    change 2 * 5 ≤ (if (3 : ℕ) ≠ 5 ∧ 7 ∣ r - 1 then 6 else 0) +
      (if (5 : ℕ) ≠ 5 ∧ 11 ∣ r - 1 then 10 else 0) +
      (if (6 : ℕ) ≠ 5 ∧ 13 ∣ r - 1 then 12 else 0) at h1
    have hd13 : 13 ∣ r - 1 := by
      by_contra hnd
      have hle : (if (3 : ℕ) ≠ 5 ∧ 7 ∣ r - 1 then 6 else 0) +
          (if (5 : ℕ) ≠ 5 ∧ 11 ∣ r - 1 then 10 else 0) +
          (if (6 : ℕ) ≠ 5 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 6 := by split_ifs <;> omega
      omega
    exact mod_eq_one_of_dvd_pred_zp hr1 (by decide) hd13
  · rw [h6, hsum_expand] at h1
    change 2 * 6 ≤ (if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
      (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
      (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0) at h1
    have hd7 : 7 ∣ r - 1 := by
      by_contra hnd
      have hle : (if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
          (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
          (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 10 := by split_ifs <;> omega
      omega
    have hd11 : 11 ∣ r - 1 := by
      by_contra hnd
      have hle : (if (3 : ℕ) ≠ 6 ∧ 7 ∣ r - 1 then 6 else 0) +
          (if (5 : ℕ) ≠ 6 ∧ 11 ∣ r - 1 then 10 else 0) +
          (if (6 : ℕ) ≠ 6 ∧ 13 ∣ r - 1 then 12 else 0) ≤ 6 := by split_ifs <;> omega
      omega
    have hd77 : 77 ∣ r - 1 := (by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd hd7 hd11
    exact mod_eq_one_of_dvd_pred_zp hr1 (by decide) hd77
  · rw [h3, hsum_expand] at h1
    change 2 * 3 ≤ (if (3 : ℕ) ≠ 3 ∧ 7 ∣ r - 1 then 6 else 0) +
      (if (5 : ℕ) ≠ 3 ∧ 11 ∣ r - 1 then 10 else 0) +
      (if (6 : ℕ) ≠ 3 ∧ 13 ∣ r - 1 then 12 else 0) at h1
    by_cases hd11 : 11 ∣ r - 1
    · exact Or.inl (mod_eq_one_of_dvd_pred_zp hr1 (by decide) hd11)
    · right
      have hd13 : 13 ∣ r - 1 := by
        by_contra hnd
        have hle : (if (3 : ℕ) ≠ 3 ∧ 7 ∣ r - 1 then 6 else 0) +
            (if (5 : ℕ) ≠ 3 ∧ 11 ∣ r - 1 then 10 else 0) +
            (if (6 : ℕ) ≠ 3 ∧ 13 ∣ r - 1 then 12 else 0) = 0 := by split_ifs <;> omega
        omega
      exact mod_eq_one_of_dvd_pred_zp hr1 (by decide) hd13

/-! ### Shared Analytic & Smoothness Private Helpers for Blocks 3 & 4 (`_zp`) -/

private theorem one_lt_log_three_zp : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by
    have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    rw [Real.exp_neg] at h6
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) h6 6
    have heq : (Real.exp (1 / 6 : ℝ))⁻¹ ^ 6 = (Real.exp 1)⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]; norm_num
    rw [heq] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
    norm_num at hmul; linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at hlog

private theorem log_le_inv_mul_rpow_zp {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem opn_smooth_props_zp {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let Y := nthLargestPrimeFactor n 1
    3 ≤ n ∧ 3 ≤ n.minFac ∧ 3 ≤ Y ∧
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
  have hodd_ge3 : ∀ q : ℕ, q.Prime → q ∣ n → 3 ≤ q := fun q hq hqd ↦ by
    have hq_ne2 : q ≠ 2 := fun h2 ↦ by
      rw [h2] at hqd; rcases hodd with ⟨k, hk⟩; rcases hqd with ⟨m, hm⟩; omega
    have := hq.two_le; omega
  have hmf3 : 3 ≤ n.minFac := hodd_ge3 n.minFac hmf_pr hmf_dvd
  have hn3 : 3 ≤ n := le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd)
  have hY3 : 3 ≤ Y := le_trans hmf3 (le_nthLargestPrimeFactor_one_of_mem hmf_mem)
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  refine ⟨hn3, hmf3, hY3, fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne0]
    exact Finset.dvd_prod_of_mem _ hq
  refine ⟨hq_pr, hodd_ge3 q hq_pr hq_dvd, Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd,
    (hq_pr.dvd_iff_one_le_factorization hn_ne0).mp hq_dvd,
    le_nthLargestPrimeFactor_one_of_mem hq, fun r hr ↦ ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  rcases hr_pr.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ_dvd) with h2 | hn
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
  · exact le_nthLargestPrimeFactor_one_of_mem
      ((Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hr_pr, hn⟩)

private theorem mul_log_rpow_lt_rpow_zp {C A c₀ x : ℝ} (hC : 0 < C) (hA : 0 < A) (hc₀ : 0 < c₀)
    (hx : 0 < x) (hlog : C / (c₀ / (A + 1)) ^ (A + 1) < Real.log x) :
    C * (Real.log x) ^ A < x ^ c₀ := by
  set u : ℝ := Real.log x
  set D : ℝ := (c₀ / (A + 1)) ^ (A + 1)
  have hA1_pos : 0 < A + 1 := by linarith
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (div_pos hc₀ hA1_pos) (A + 1)
  have hu_pos : 0 < u := lt_trans (div_pos hC hD_pos) hlog
  have hC_lt : C < D * u := by linarith [(div_lt_iff₀ hD_pos).mp hlog]
  have hstep1 : C * u ^ A < ((c₀ / (A + 1)) * u) ^ (A + 1) := calc
    C * u ^ A < (D * u) * u ^ A := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hu_pos A)
    _ = D * (u ^ A * u ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = D * u ^ (A + 1) := by rw [← Real.rpow_add hu_pos]
    _ = ((c₀ / (A + 1)) * u) ^ (A + 1) := by
          dsimp only [D]; rw [Real.mul_rpow (div_pos hc₀ hA1_pos).le hu_pos.le]
  have hstep2 : ((c₀ / (A + 1)) * u) ^ (A + 1) ≤ Real.exp (c₀ * u) := by
    set t : ℝ := (c₀ / (A + 1)) * u
    have hpow := Real.rpow_le_rpow (by dsimp only [t]; positivity)
      (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t) hA1_pos.le
    have hexp_eq : (Real.exp t) ^ (A + 1) = Real.exp (c₀ * u) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
      congr 1; dsimp only [t]; field_simp [hA1_pos.ne']
    rwa [hexp_eq] at hpow
  have hxc0 : x ^ c₀ = Real.exp (c₀ * u) := by rw [Real.rpow_def_of_pos hx, mul_comm]
  linarith

/-! ### Block 3 — Unconditional Roughness-Bounded Stretched-Exp Super-Norton & Quasi-Poly Finiteness -/

open Classical in
/-- **100% Unconditional Roughness-Bounded Stretched-Exponential Super-Norton & Quasi-Polynomial
Finiteness (ZERO GRH, ZERO `abc`, UNBOUNDED `v_q`, UNBOUNDED `P.α`)**:
for every `B ≥ 3`, `β < 2`, and `C₀ > 0`, letting
`H_B(n) := {q ∈ n.primeFactors : ∀ r.Prime, 3 ≤ r → r ≤ B → ¬ (r ∣ v_q(n) + 1)}`:
1. There exist unconditional `P₀ : ℕ` and `c₀ > 0` such that every OPN `n` with `P₀ ≤ n.minFac`
   and `|H_B(n)| ≤ C₀ * n.minFac ^ β` satisfies `exp(p₁^{c₀}) < P₁(n)`, `exp(p₁^{c₀}) < ω(n)`,
   and `p₁^{c₀} < log (log n)`;
2. For ALL `C > 0` and `A > 0`, the sets of OPNs with `|H_B(n)| ≤ C₀ * n.minFac ^ β` and
   either `P₁(n) ≤ exp(C (log p₁)^A)` or `ω(n) ≤ exp(C (log p₁)^A)` are FINITE. -/
theorem unconditional_roughness_bounded_stretched_exp_and_quasipoly_finite
    (B : ℕ) (_hB : 3 ≤ B) {β C₀ : ℝ} (hβ : β < 2) (_hC₀ : 0 < C₀) :
    (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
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
        (omega n : ℝ) ≤ Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite) := by
  let PS : Finset ℕ := (Finset.Icc 3 B).filter Nat.Prime
  have hPS : ∀ r ∈ PS, r.Prime ∧ Odd r := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hIcc, hrp⟩
    have h3 : 3 ≤ r := (Finset.mem_Icc.mp hIcc).1
    refine ⟨hrp, ?_⟩
    rcases hrp.eq_two_or_odd with rfl | hm
    · omega
    · exact Nat.odd_iff.mpr hm
  let β' : ℝ := (max 0 β + 2) / 2
  have hβ'_lt2 : β' < 2 := by
    have : max 0 β < 2 := max_lt (by norm_num) hβ
    dsimp only [β']; linarith
  have hβ_lt_β' : β < β' := by
    have h1 : β ≤ max 0 β := le_max_right 0 β
    have h2 : max 0 β < 2 := max_lt (by norm_num) hβ
    dsimp only [β']; linarith
  set δ : ℝ := β' - β
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨P₁, c₀, hc₀_pos, hSN⟩ := unconditional_smooth_super_norton_stretched_exp PS hPS hβ'_lt2
  let P_C : ℕ := Nat.ceil ((max 1 C₀) ^ (1 / δ)) + 1
  let P₀ : ℕ := max (max 3 P₁) P_C
  have hmain : ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        C₀ * (n.minFac : ℝ) ^ β →
      Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
      Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
      (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ)) := by
    intro n hodd hperf hP₀ hcard
    have hP1_le : P₁ ≤ n.minFac := le_trans (le_trans (le_max_right 3 P₁) (le_max_left _ _)) hP₀
    have hPC_le : P_C ≤ n.minFac := le_trans (le_max_right _ _) hP₀
    have h3_le : 3 ≤ n.minFac := le_trans (le_trans (le_max_left 3 P₁) (le_max_left _ _)) hP₀
    have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfilt_eq : n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1)) =
        n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1)) := by
      refine Finset.filter_congr fun q _ ↦ ?_
      constructor
      · intro h r hrp h3 hle
        exact h r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hle⟩, hrp⟩)
      · intro h r hrPS
        rcases Finset.mem_filter.mp hrPS with ⟨hIcc, hrp⟩
        exact h r hrp (Finset.mem_Icc.mp hIcc).1 (Finset.mem_Icc.mp hIcc).2
    have hC₀_le : C₀ ≤ (n.minFac : ℝ) ^ δ := by
      have h1 : (max 1 C₀) ^ (1 / δ) ≤ (n.minFac : ℝ) := by
        have hceil := Nat.le_ceil ((max 1 C₀) ^ (1 / δ))
        have hcast : (P_C : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hPC_le
        dsimp only [P_C] at hcast; push_cast at hcast; linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hδ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hpow
      exact (le_max_right 1 C₀).trans hpow
    have hcard' : ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β' := by
      rw [hfilt_eq]
      calc
        ((n.primeFactors.filter (fun q ↦
            ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ)
            ≤ C₀ * (n.minFac : ℝ) ^ β := hcard
        _ ≤ (n.minFac : ℝ) ^ δ * (n.minFac : ℝ) ^ β :=
              mul_le_mul_of_nonneg_right hC₀_le (Real.rpow_nonneg hmf_pos.le _)
        _ = (n.minFac : ℝ) ^ β' := by
              rw [← Real.rpow_add hmf_pos]; congr 1; dsimp only [δ]; ring
    exact hSN n hodd hperf hP1_le hcard'
  refine ⟨⟨P₀, c₀, hc₀_pos, hmain⟩, fun {C A} hC hA ↦ ?_⟩
  set L_thr : ℝ := C / (c₀ / (A + 1)) ^ (A + 1)
  set B_thr : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L_thr))
  set M : ℕ := Nat.floor (Real.exp (C * (Real.log (B_thr : ℝ)) ^ A))
  have hB3 : 3 ≤ B_thr := le_trans (le_max_left 3 P₀) (le_max_left _ _)
  have hmf_bound : ∀ n : ℕ, Odd n → Nat.Perfect n →
      ((n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ B → ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        C₀ * (n.minFac : ℝ) ^ β →
      B_thr < n.minFac →
      Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A) < (nthLargestPrimeFactor n 1 : ℝ) ∧
      Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A) < (omega n : ℝ) := by
    intro n hodd hperf hcard hgt
    have hP₀_le : P₀ ≤ n.minFac := le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
    have hB_ge : ((Nat.ceil (Real.exp L_thr) : ℕ) : ℝ) ≤ (B_thr : ℝ) := by
      exact_mod_cast le_max_right (max 3 P₀) (Nat.ceil (Real.exp L_thr))
    have hexp_lt : Real.exp L_thr < (n.minFac : ℝ) :=
      lt_of_le_of_lt (le_trans (Nat.le_ceil _) hB_ge) (by exact_mod_cast hgt)
    have hlog_gt : L_thr < Real.log (n.minFac : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos L_thr) hexp_lt
      rwa [Real.log_exp] at h
    have hexp_cmp := Real.exp_lt_exp.mpr
      (mul_log_rpow_lt_rpow_zp hC hA hc₀_pos (Nat.cast_pos.mpr (by omega)) hlog_gt)
    obtain ⟨hP1, hω, _⟩ := hmain n hodd hperf hP₀_le hcard
    exact ⟨lt_trans hexp_cmp hP1, lt_trans hexp_cmp hω⟩
  constructor
  · refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hcard, hP1_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨_, hmf3, _, hq_all⟩ := opn_smooth_props_zp hodd hperf
    have hmf_le : n.minFac ≤ B_thr := by
      by_contra hgt; push Not at hgt
      linarith [(hmf_bound n hodd hperf hcard hgt).1]
    have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (B_thr : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmf_le)
    have hlog_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega))
    have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M :=
      Nat.le_floor (le_trans hP1_ub (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_nn hlog_le hA.le) hC.le)))
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2.2.1 hP1_le_M⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard_le
    exact hcard_le
  · refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, hcard, hω_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨_, hmf3, _, _⟩ := opn_smooth_props_zp hodd hperf
    have hmf_le : n.minFac ≤ B_thr := by
      by_contra hgt; push Not at hgt
      linarith [(hmf_bound n hodd hperf hcard hgt).2]
    have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (B_thr : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmf_le)
    have hlog_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega))
    exact Nat.le_floor (le_trans hω_ub (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_nn hlog_le hA.le) hC.le)))

/-! ### Block 4 — Breaking Model M1 Beyond `D = 2` (`EffectiveABC` Alone) & Shrinking-Window `D = 2` Crush (`JRB`) -/

private theorem component_abc_rad_le_zp {q e : ℕ} (hq : q.Prime) :
    let b := (q - 1) * σ 1 (q ^ e)
    let c := q ^ (e + 1)
    0 < b ∧ 1 + b = c ∧ radical (b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
  intro b c
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
  have hb_pos : 0 < b := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + b = c := one_add_pred_mul_sigma_one_prime_pow hq e
  have hrad_le : radical (b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    have h1 : radical (b * c) ≤ radical b * radical c :=
      radical_mul_le hb_pos.ne' (pow_ne_zero (e + 1) hq.ne_zero)
    have h2 : radical b ≤ radical (q - 1) * radical (σ 1 (q ^ e)) :=
      radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q :=
      (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le q 1)
    have h4 : radical c = q := by
      unfold radical
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hq, Finset.prod_singleton]
    calc
      radical (b * c) ≤ radical b * radical c := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ e))) * q := by
            rw [h4]; exact Nat.mul_le_mul_right q h2
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ h3)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  exact ⟨hb_pos, hadd, hrad_le⟩

private theorem opn_baseline_exp_bound_of_abc_one_zp {K₀ : ℝ} (hK₀_pos : 0 < K₀)
    (habc1 : ∀ b c : ℕ, 0 < b → 1 + b = c → (c : ℝ) ≤ K₀ * (radical (b * c) : ℝ) ^ ((3 : ℝ) / 2)) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
          A₁ * Real.log (q : ℝ) +
            3 * ((n.factorization q + 1).divisors.card : ℝ) *
              Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
                Real.log (nthLargestPrimeFactor n 1 : ℝ) * Real.log (q : ℝ)) ∧
        ((n.factorization q + 1 : ℕ) : ℝ) ≤
          A₁ + 3 * ((n.factorization q + 1).divisors.card : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
              Real.log (nthLargestPrimeFactor n 1 : ℝ)) := by
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_zp
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]; linarith
  refine ⟨A₁, hA₁_pos, fun n hodd hperf q hq ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, hY3, hq_props⟩ := opn_smooth_props_zp hodd hperf
  obtain ⟨hq_pr, hq3, _, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
  set e : ℕ := n.factorization q
  set L : ℕ := e + 1
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
  have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_zp (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
  have hY_pos : 0 < Y := by dsimp only [Y]; exact Nat.cast_pos.mpr (by omega)
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
      (Real.log_le_log (by norm_num) (by dsimp only [Y]; exact_mod_cast hY3)))
  obtain ⟨hb_pos, hadd, hrad_le⟩ := component_abc_rad_le_zp (e := e) hq_pr
  have habc := habc1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) hb_pos hadd
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have : L - 1 = e := by omega
    rw [this]; exact_mod_cast hrad_le
  have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
      K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)) hK₀_pos.le)
  have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
      Real.log K₀ + 3 * Real.log (q : ℝ) +
        (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
    rw [Nat.cast_pow, Real.log_pow,
      Real.log_mul hK₀_pos.ne'
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
      Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
      Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
      Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    have : L - 1 = e := by omega
    rwa [this]
  have hsplit := log_radical_sigma_prime_pow_le_order_split hq_pr hq3 hL2 hq_le_Y hSmooth'
  have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith
  have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
    (le_max_right 0 (Real.log K₀)).trans
      (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
  have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
      ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
    hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
  have hpart1 : (L : ℝ) * Real.log (q : ℝ) ≤
      A₁ * Real.log (q : ℝ) +
        3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) := by
    dsimp only [A₁, Y] at hsplit ⊢; linarith
  have hsqrt_q_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
      Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
    have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
      (Real.sqrt_le_left hlogq_pos.le).mpr
        (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hpart2 : (L : ℝ) ≤ A₁ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
    have hmul : (L : ℝ) * Real.log (q : ℝ) ≤
        (A₁ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
      have h3 := mul_le_mul_of_nonneg_left hsqrt_q_le
        (show (0 : ℝ) ≤ 3 * (L.divisors.card : ℝ) by positivity)
      linarith
    exact le_of_mul_le_mul_right hmul hlogq_pos
  exact ⟨hpart1, hpart2⟩

private theorem const_mul_rpow_le_exp_rpow_zp {C D c₀ : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hc₀ : 0 < c₀) :
    ∃ P : ℕ, ∀ x : ℝ, (P : ℝ) ≤ x → C * x ^ D ≤ Real.exp (x ^ c₀) := by
  let P₁ : ℕ := Nat.ceil ((2 * max 1 (Real.log C)) ^ (1 / c₀))
  let P₂ : ℕ := Nat.ceil ((max 1 (4 * D / c₀)) ^ (2 / c₀))
  refine ⟨max 3 (max P₁ P₂), fun x hx ↦ ?_⟩
  have hx3 : (3 : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left 3 (max P₁ P₂)) hx
  have hx_pos : 0 < x := by linarith
  have hhalf1 : Real.log C ≤ (1 / 2) * x ^ c₀ := by
    have h1 : (2 * max 1 (Real.log C)) ^ (1 / c₀) ≤ x :=
      le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast le_trans (le_max_left P₁ P₂) (le_max_right 3 _)) hx)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hc₀.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc₀.ne', Real.rpow_one] at h2
    linarith [le_max_right 1 (Real.log C)]
  have hhalf2 : D * Real.log x ≤ (1 / 2) * x ^ c₀ := by
    have hlog := log_le_inv_mul_rpow_zp hx_pos (by positivity : 0 < c₀ / 2)
    have h1 : (max 1 (4 * D / c₀)) ^ (2 / c₀) ≤ x :=
      le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast le_trans (le_max_right P₁ P₂) (le_max_right 3 _)) hx)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by positivity : 0 ≤ c₀ / 2)
    rw [← Real.rpow_mul (by positivity),
      show (2 / c₀) * (c₀ / 2) = 1 by field_simp [hc₀.ne'], Real.rpow_one] at h2
    have h4D : 4 * D / c₀ ≤ x ^ (c₀ / 2) := (le_max_right 1 _).trans h2
    have hsplit : x ^ c₀ = x ^ (c₀ / 2) * x ^ (c₀ / 2) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hDlog : D * Real.log x ≤ (2 * D / c₀) * x ^ (c₀ / 2) := by
      have hm := mul_le_mul_of_nonneg_left hlog hD.le
      have heq : D * (1 / (c₀ / 2) * x ^ (c₀ / 2)) = (2 * D / c₀) * x ^ (c₀ / 2) := by
        field_simp [hc₀.ne']
      linarith
    have hprod := mul_le_mul_of_nonneg_right h4D (Real.rpow_nonneg hx_pos.le (c₀ / 2))
    rw [← hsplit] at hprod
    have heq2 : (2 * D / c₀) * x ^ (c₀ / 2) = (1 / 2) * ((4 * D / c₀) * x ^ (c₀ / 2)) := by ring
    linarith
  have hsum : Real.log C + D * Real.log x ≤ x ^ c₀ := by linarith
  have hexp := Real.exp_le_exp.mpr hsum
  rwa [Real.exp_add, Real.exp_log hC, mul_comm D, ← Real.rpow_def_of_pos hx_pos] at hexp

/-- **Sub-Quartic Spread (`2 ≤ D < 4`) Exact `p₁`-Rough Prime-Exponent Cap (ZERO `+δ`!) &
Mod-`ℓ` Fiber Cap (`EffectiveABC` Alone)**:
for every `2 ≤ D < 4`, `C > 0`, and `δ > 0`, there exist `P₀, B₁ : ℕ` (`1 ≤ B₁`) and `C_δ > 0`
such that every OPN `n` with `P₀ ≤ n.minFac` and `P₁(n) ≤ C * n.minFac ^ D` satisfies:
1. Every `p₁`-rough exponent `L := v_q(n) + 1` is prime with `p₁ ≤ L ≤ B₁ * p₁ ^ (D / 2)`
   (ZERO `+δ` slack!);
2. Every prime `ℓ ≥ p₁` satisfies
   `#{q ∣ n : v_q(n) + 1 = ℓ} ≤ C_δ * (p₁ ^ (D / 2 + D * δ) + p₁ ^ (3 * D / 2 + D * δ) / ℓ ^ 2)`. -/
theorem opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {D C δ : ℝ} (hD2 : 2 ≤ D) (hD4 : D < 4) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ (P₀ B₁ : ℕ) (C_δ : ℝ), 1 ≤ B₁ ∧ 0 < C_δ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        P₀ ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
        (∀ q ∈ n.primeFactors,
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1)) →
          (n.factorization q + 1).Prime ∧
          n.minFac ≤ n.factorization q + 1 ∧
          ((n.factorization q + 1 : ℕ) : ℝ) ≤ (B₁ : ℝ) * (n.minFac : ℝ) ^ (D / 2)) ∧
        (∀ ℓ : ℕ, ℓ.Prime → n.minFac ≤ ℓ →
          ((n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ) ≤
            C_δ * ((n.minFac : ℝ) ^ (D / 2 + D * δ) +
              (n.minFac : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2)) := by
  classical
  have hD_pos : 0 < D := by linarith
  obtain ⟨hKhalf_pos, hKhalf⟩ := hABC ((1 : ℝ) / 2) (by norm_num)
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_of_abc_one_zp hKhalf_pos
    (fun b c hb hadd ↦ by
      have h := hKhalf 1 b c Nat.one_pos hb hadd (Nat.coprime_one_left b)
      rw [one_mul, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
      exact h.le)
  let δ₀ : ℝ := (4 - D) / (4 * D)
  have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by positivity)
  obtain ⟨C_exp, hCexp_pos, hexp0⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ₀_pos
  obtain ⟨C_abc, hCabc_pos, habcδ⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ
  let γ_gap : ℝ := (4 - D) / 4
  have hγ_pos : 0 < γ_gap := by dsimp only [γ_gap]; linarith
  let B₁ : ℕ := Nat.ceil (A₁ + 6 * Real.sqrt (C * (D + 1))) + 1
  let P_gap : ℕ := Nat.ceil ((max 1 (C_exp * C ^ ((1 : ℝ) / 2 + δ₀))) ^ (1 / γ_gap)) + 1
  let P_C : ℕ := Nat.ceil C + 1
  let P₀ : ℕ := max 3 (max P_gap P_C)
  let M_C : ℝ := max (C ^ ((1 : ℝ) / 2 + δ)) (C ^ ((3 : ℝ) / 2 + δ))
  have hMC_pos : 0 < M_C := lt_of_lt_of_le (Real.rpow_pos_of_pos hC _) (le_max_left _ _)
  let C_δ : ℝ := (C_abc + 1 + 2 * C_abc * (D + 1)) * M_C
  refine ⟨P₀, B₁, C_δ, Nat.le_add_left 1 _, by positivity, fun n hodd hperf hP₀ hspread ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hp₁3, hY3, hq_props⟩ := opn_smooth_props_zp hodd hperf
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 1 ≤ p₁ by omega)
  have hY_pos : 0 < Y := by dsimp only [Y]; exact Nat.cast_pos.mpr (by omega)
  have hY_ge1 : 1 ≤ Y := by dsimp only [Y]; exact_mod_cast (show 1 ≤ Y_nat by omega)
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3)))
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
      (Real.log_le_log (by norm_num) (by dsimp only [Y]; exact_mod_cast hY3)))
  have hp₁_gt_C : C < (p₁ : ℝ) := by
    have h1 : (P_C : ℝ) ≤ (p₁ : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right P_gap P_C) (le_max_right 3 _)) hP₀
    have h2 := Nat.le_ceil C
    dsimp only [P_C] at h1; push_cast at h1; linarith
  have hlogY_le_D1 : Real.log Y ≤ (D + 1) * Real.log (p₁ : ℝ) := by
    have hY_le : Y ≤ (p₁ : ℝ) ^ (D + 1) := calc
      Y ≤ C * (p₁ : ℝ) ^ D := hspread
      _ ≤ (p₁ : ℝ) * (p₁ : ℝ) ^ D := mul_le_mul_of_nonneg_right hp₁_gt_C.le (by positivity)
      _ = (p₁ : ℝ) ^ (1 : ℝ) * (p₁ : ℝ) ^ D := by rw [Real.rpow_one]
      _ = (p₁ : ℝ) ^ (D + 1) := by rw [← Real.rpow_add hp₁_pos]; congr 1; ring
    have h := Real.log_le_log hY_pos hY_le
    rwa [Real.log_rpow hp₁_pos] at h
  constructor
  · -- Part 1: exact `p₁`-rough prime exponent with ZERO `+δ` slack
    intro q hqm hrough
    set L : ℕ := n.factorization q + 1
    have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.2.1; omega
    have hL_lt_sq : L < p₁ ^ 2 := by
      have hcoeff_lt : C_exp * C ^ ((1 : ℝ) / 2 + δ₀) < (p₁ : ℝ) ^ γ_gap := by
        have h1 : (max 1 (C_exp * C ^ ((1 : ℝ) / 2 + δ₀))) ^ (1 / γ_gap) < (p₁ : ℝ) := by
          have h2 : (P_gap : ℝ) ≤ (p₁ : ℝ) := by
            exact_mod_cast le_trans (le_trans (le_max_left P_gap P_C) (le_max_right 3 _)) hP₀
          have h3 := Nat.le_ceil ((max 1 (C_exp * C ^ ((1 : ℝ) / 2 + δ₀))) ^ (1 / γ_gap))
          dsimp only [P_gap] at h2; push_cast at h2; linarith
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1 hγ_pos
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hpow
        exact lt_of_le_of_lt (le_max_right 1 _) hpow
      have hhexp : D * ((1 : ℝ) / 2 + δ₀) = 2 - γ_gap := by
        dsimp only [δ₀, γ_gap]; field_simp [hD_pos.ne']; ring
      have hL_le : (L : ℝ) ≤ (C_exp * C ^ ((1 : ℝ) / 2 + δ₀)) * (p₁ : ℝ) ^ (2 - γ_gap) := calc
        (L : ℝ) ≤ C_exp * Y ^ ((1 : ℝ) / 2 + δ₀) := ((hexp0 n hodd hperf).1 q hqm).1
        _ ≤ C_exp * (C * (p₁ : ℝ) ^ D) ^ ((1 : ℝ) / 2 + δ₀) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY_pos.le hspread (by positivity)) hCexp_pos.le
        _ = (C_exp * C ^ ((1 : ℝ) / 2 + δ₀)) * (p₁ : ℝ) ^ (2 - γ_gap) := by
              rw [Real.mul_rpow hC.le (Real.rpow_nonneg hp₁_pos.le _),
                ← Real.rpow_mul hp₁_pos.le, hhexp]; ring
      have hL_ltR : (L : ℝ) < ((p₁ ^ 2 : ℕ) : ℝ) := calc
        (L : ℝ) ≤ (C_exp * C ^ ((1 : ℝ) / 2 + δ₀)) * (p₁ : ℝ) ^ (2 - γ_gap) := hL_le
        _ < (p₁ : ℝ) ^ γ_gap * (p₁ : ℝ) ^ (2 - γ_gap) :=
              mul_lt_mul_of_pos_right hcoeff_lt (Real.rpow_pos_of_pos hp₁_pos _)
        _ = ((p₁ ^ 2 : ℕ) : ℝ) := by
              rw [← Real.rpow_add hp₁_pos, add_sub_cancel, Real.rpow_two, Nat.cast_pow]
      exact_mod_cast hL_ltR
    have hL_mf_pr : L.minFac.Prime := Nat.minFac_prime (by omega)
    have hL_mf_dvd : L.minFac ∣ L := Nat.minFac_dvd L
    have hp₁_le_mf : p₁ ≤ L.minFac := by
      by_contra hlt; push Not at hlt
      exact hrough L.minFac hL_mf_pr hlt hL_mf_dvd
    have hp₁_le_L : p₁ ≤ L := hp₁_le_mf.trans (Nat.le_of_dvd (by omega) hL_mf_dvd)
    have hL_pr : L.Prime := by
      by_contra hnot
      have hsq : L.minFac ^ 2 ≤ L := Nat.minFac_sq_le_self (by omega) hnot
      have h1 : p₁ ^ 2 ≤ L.minFac ^ 2 := Nat.pow_le_pow_left hp₁_le_mf 2
      omega
    have htau2 : L.divisors.card = 2 := by
      rw [hL_pr.divisors, Finset.card_pair hL_pr.ne_one.symm]
    have hlogq_pos : 0 < Real.log (q : ℝ) :=
      lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
        (Real.log_le_log (by norm_num) (by exact_mod_cast (hq_props q hqm).2.1)))
    have hlogY_le_q : Real.log Y ≤ (D + 1) * Real.log (q : ℝ) :=
      hlogY_le_D1.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hqm).2.2.1)) (by linarith))
    have hsqrt_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
        Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2) * Real.log (q : ℝ) := by
      have hinner : Y * Real.log Y * Real.log (q : ℝ) ≤
          (C * (D + 1) * ((p₁ : ℝ) ^ (D / 2)) ^ 2) * (Real.log (q : ℝ)) ^ 2 := by
        have hpD : ((p₁ : ℝ) ^ (D / 2)) ^ 2 = (p₁ : ℝ) ^ D := by
          rw [← Real.rpow_natCast ((p₁ : ℝ) ^ _), ← Real.rpow_mul hp₁_pos.le]
          congr 1; norm_num
        rw [hpD]
        have ha : Y * Real.log Y ≤ (C * (p₁ : ℝ) ^ D) * ((D + 1) * Real.log (q : ℝ)) :=
          mul_le_mul hspread hlogY_le_q hlogY_pos.le (by positivity)
        have hb := mul_le_mul_of_nonneg_right ha hlogq_pos.le
        nlinarith
      calc
        Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
            ≤ Real.sqrt ((C * (D + 1) * ((p₁ : ℝ) ^ (D / 2)) ^ 2) * (Real.log (q : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (C * (D + 1) * ((p₁ : ℝ) ^ (D / 2)) ^ 2) * Real.sqrt ((Real.log (q : ℝ)) ^ 2) :=
              Real.sqrt_mul (by positivity) _
        _ = (Real.sqrt (C * (D + 1)) * Real.sqrt (((p₁ : ℝ) ^ (D / 2)) ^ 2)) * Real.log (q : ℝ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlogq_pos.le]
        _ = Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2) * Real.log (q : ℝ) := by
              rw [Real.sqrt_sq (Real.rpow_nonneg hp₁_pos.le _)]
    have hL_lin : (L : ℝ) ≤ A₁ + 6 * Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2) := by
      have h1 := (hbase n hodd hperf q hqm).1
      rw [show n.factorization q + 1 = L from rfl, htau2] at h1
      have h6 : 3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
          6 * (Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2) * Real.log (q : ℝ)) := by
        calc
          3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
              = 6 * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) := by push_cast; ring
          _ ≤ 6 * (Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2) * Real.log (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have hmul : (L : ℝ) * Real.log (q : ℝ) ≤
          (A₁ + 6 * Real.sqrt (C * (D + 1)) * (p₁ : ℝ) ^ (D / 2)) * Real.log (q : ℝ) := by
        dsimp only [Y, Y_nat] at h6
        exact (h1.trans (add_le_add le_rfl h6)).trans_eq (by ring)
      exact le_of_mul_le_mul_right hmul hlogq_pos
    have hL_cap : (L : ℝ) ≤ (B₁ : ℝ) * (p₁ : ℝ) ^ (D / 2) := by
      have hp1_D2 : (1 : ℝ) ≤ (p₁ : ℝ) ^ (D / 2) :=
        Real.one_le_rpow hp₁_ge1 (by linarith)
      have hA_mul : A₁ ≤ A₁ * (p₁ : ℝ) ^ (D / 2) := le_mul_of_one_le_right hA₁_pos.le hp1_D2
      have hB1_ge : A₁ + 6 * Real.sqrt (C * (D + 1)) ≤ (B₁ : ℝ) := by
        have := Nat.le_ceil (A₁ + 6 * Real.sqrt (C * (D + 1)))
        dsimp only [B₁]; push_cast; linarith
      calc
        (L : ℝ) ≤ (A₁ + 6 * Real.sqrt (C * (D + 1))) * (p₁ : ℝ) ^ (D / 2) := by linarith
        _ ≤ (B₁ : ℝ) * (p₁ : ℝ) ^ (D / 2) :=
              mul_le_mul_of_nonneg_right hB1_ge (Real.rpow_nonneg hp₁_pos.le _)
    exact ⟨hL_pr, hp₁_le_L, hL_cap⟩
  · -- Part 2: mod-`ℓ` fiber cap via `opn_mod_ell_card_and_prod_conservation`
    intro ℓ hℓ hℓ_ge
    have hℓ3 : 3 ≤ ℓ := le_trans hp₁3 hℓ_ge
    have hℓ_odd : Odd ℓ := by
      rcases hℓ.eq_two_or_odd with rfl | hm
      · omega
      · exact Nat.odd_iff.mpr hm
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
    set B := n.primeFactors.filter (fun q ↦ n.factorization q = ℓ - 1)
    have hB_eq : n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ) = B :=
      Finset.filter_congr fun _ _ ↦ by omega
    rw [hB_eq]
    set B₁_set := B.filter (fun q ↦ q % ℓ = 1)
    set B_eq := B.filter (fun q ↦ q = ℓ)
    set B_ne1 := B.filter (fun q ↦ q ≠ ℓ ∧ q % ℓ ≠ 1)
    have hB_cov : B ⊆ B₁_set ∪ (B_eq ∪ B_ne1) := fun q hq ↦ by
      by_cases h1 : q % ℓ = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩)
      · by_cases h2 : q = ℓ
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2, h1⟩))
    have hBeq_le1 : B_eq.card ≤ 1 := by
      have hsub : B_eq ⊆ {ℓ} := fun q hq ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    have hB_card_split : B.card ≤ B₁_set.card + 1 + B_ne1.card := by
      have h1 := (Finset.card_le_card hB_cov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le B_eq B_ne1
      omega
    have hval_ℓ_le : (n.factorization ℓ : ℝ) ≤ C_abc * Y ^ ((1 : ℝ) / 2 + δ) := by
      by_cases hℓm : ℓ ∈ n.primeFactors
      · have h1 := ((habcδ n hodd hperf).1 ℓ hℓm).1
        have h2 : (n.factorization ℓ : ℝ) ≤ ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact h2.trans h1
      · have h0 : n.factorization ℓ = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦
            hℓm (Nat.mem_primeFactors.mpr ⟨hℓ, hd, hperf.2.ne'⟩)
        rw [h0, Nat.cast_zero]; positivity
    have hB1_card_le : (B₁_set.card : ℝ) ≤ C_abc * Y ^ ((1 : ℝ) / 2 + δ) := by
      have hsub : B₁_set ⊆ n.primeFactors.filter (fun q ↦ q % ℓ = 1 ∧ ℓ ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqB, hqmod⟩
        rcases Finset.mem_filter.mp hqB with ⟨hqn, hqv⟩
        exact Finset.mem_filter.mpr ⟨hqn, hqmod, by rw [hqv, Nat.sub_add_cancel hℓ.one_le]⟩
      have hnat : B₁_set.card ≤ n.factorization ℓ :=
        (Finset.card_le_card hsub).trans (opn_mod_ell_one_card_le_val hodd hperf hℓ hℓ_odd)
      exact (by exact_mod_cast hnat : (B₁_set.card : ℝ) ≤ (n.factorization ℓ : ℝ)).trans hval_ℓ_le
    have hBne1_le : (B_ne1.card : ℝ) ≤
        2 * C_abc * (D + 1) * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ) ^ 2) := by
      set R_other := n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1)
      have hprod_le : ∏ q ∈ B_ne1, q ^ (ℓ - 1) ≤
          ℓ ^ n.factorization ℓ * ∏ r ∈ R_other, r ^ n.factorization r :=
        (opn_mod_ell_card_and_prod_conservation hodd hperf hℓ hℓ_odd).2.1
      by_cases hℓY : Y_nat < ℓ
      · have hR_empty : R_other = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨hrn, hrmod, _⟩
          have hrle : r ≤ Y_nat := (hq_props r hrn).2.2.2.2.1
          have hr2 : 2 ≤ r := (hq_props r hrn).1.two_le
          have : r % ℓ = r := Nat.mod_eq_of_lt (by omega)
          omega
        have hℓ_not : ℓ ∉ n.primeFactors := fun hℓm ↦ by
          have := (hq_props ℓ hℓm).2.2.2.2.1; omega
        have hv0 : n.factorization ℓ = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd ↦
            hℓ_not (Nat.mem_primeFactors.mpr ⟨hℓ, hd, hperf.2.ne'⟩)
        rw [hR_empty, Finset.prod_empty, mul_one, hv0, pow_zero] at hprod_le
        have hBne1_empty : B_ne1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
          have hq3 : 3 ≤ q := (hq_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1
          have hqpow : 2 ≤ q ^ (ℓ - 1) := by
            have h1 : 3 ^ 2 ≤ q ^ (ℓ - 1) :=
              (Nat.pow_le_pow_left hq3 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
            omega
          have hdvd : q ^ (ℓ - 1) ∣ ∏ x ∈ B_ne1, x ^ (ℓ - 1) := Finset.dvd_prod_of_mem _ hq
          have hpos : 0 < ∏ x ∈ B_ne1, x ^ (ℓ - 1) := Finset.prod_pos fun x hx ↦
            pow_pos (hq_props x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1.pos _
          have := Nat.le_of_dvd hpos hdvd
          omega
        rw [hBne1_empty, Finset.card_empty, Nat.cast_zero]; positivity
      · have hR_card_nat : R_other.card ≤ Y_nat / ℓ := by
          have hinj : Set.InjOn (fun r ↦ r / ℓ) (R_other : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ hdiv
            have hm1 := (Finset.mem_filter.mp hr₁).2.1
            have hm2 := (Finset.mem_filter.mp hr₂).2.1
            have h1 := Nat.div_add_mod r₁ ℓ
            have h2 := Nat.div_add_mod r₂ ℓ
            dsimp only at hdiv
            rw [hm1] at h1; rw [hm2, ← hdiv] at h2; omega
          have hsub : R_other.image (fun r ↦ r / ℓ) ⊆ Finset.Icc 1 (Y_nat / ℓ) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
            rcases Finset.mem_filter.mp hr with ⟨hrn, hrmod, _⟩
            have hr2 : 2 ≤ r := (hq_props r hrn).1.two_le
            have hrle : r ≤ Y_nat := (hq_props r hrn).2.2.2.2.1
            have hdiv1 : 1 ≤ r / ℓ := by
              have h := Nat.div_add_mod r ℓ
              by_contra h0
              have h0' : r / ℓ = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
              rw [h0', mul_zero, zero_add, hrmod] at h; omega
            exact Finset.mem_Icc.mpr ⟨hdiv1, Nat.div_le_div_right hrle⟩
          calc
            R_other.card = (R_other.image (fun r ↦ r / ℓ)).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (Y_nat / ℓ)).card := Finset.card_le_card hsub
            _ = Y_nat / ℓ := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have hR_card : (R_other.card : ℝ) ≤ Y / (ℓ : ℝ) :=
          (show (R_other.card : ℝ) ≤ ((Y_nat / ℓ : ℕ) : ℝ) by exact_mod_cast hR_card_nat).trans
            Nat.cast_div_le
        have hLHS_pos : 0 < ∏ q ∈ B_ne1, q ^ (ℓ - 1) := Finset.prod_pos fun q hq ↦
          pow_pos (hq_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.pos _
        have hprod_leR : ((∏ q ∈ B_ne1, q ^ (ℓ - 1) : ℕ) : ℝ) ≤
            ((ℓ ^ n.factorization ℓ * ∏ r ∈ R_other, r ^ n.factorization r : ℕ) : ℝ) := by
          exact_mod_cast hprod_le
        have hlog_prod := Real.log_le_log (Nat.cast_pos.mpr hLHS_pos) hprod_leR
        have hLHS_log : Real.log ((∏ q ∈ B_ne1, q ^ (ℓ - 1) : ℕ) : ℝ) =
            ∑ q ∈ B_ne1, ((ℓ - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod fun q hq ↦ by
            have hqp := (hq_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
            exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hqp.ne_zero)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Nat.cast_pow, Real.log_pow]
        have hRHS_log : Real.log ((ℓ ^ n.factorization ℓ *
              ∏ r ∈ R_other, r ^ n.factorization r : ℕ) : ℝ) =
            (n.factorization ℓ : ℝ) * Real.log (ℓ : ℝ) +
              ∑ r ∈ R_other, (n.factorization r : ℝ) * Real.log (r : ℝ) := by
          have hRp_ne : ((∏ r ∈ R_other, r ^ n.factorization r : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r hr ↦
              pow_ne_zero _ (hq_props r (Finset.mem_filter.mp hr).1).1.ne_zero)
          rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (pow_ne_zero _ hℓ.ne_zero)) hRp_ne,
            Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod fun r hr ↦
              Nat.cast_ne_zero.mpr (pow_ne_zero _ (hq_props r (Finset.mem_filter.mp hr).1).1.ne_zero)]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Nat.cast_pow, Real.log_pow]
        rw [hLHS_log, hRHS_log] at hlog_prod
        have hLHS_ge : (B_ne1.card : ℝ) * (((ℓ : ℝ) / 2) * Real.log (p₁ : ℝ)) ≤
            ∑ q ∈ B_ne1, ((ℓ - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
          have hℓ_half : (ℓ : ℝ) / 2 ≤ ((ℓ - 1 : ℕ) : ℝ) := by
            have h1 : ℓ ≤ 2 * (ℓ - 1) := by omega
            have h2 : (ℓ : ℝ) ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast h1
            linarith
          calc
            (B_ne1.card : ℝ) * (((ℓ : ℝ) / 2) * Real.log (p₁ : ℝ))
                = ∑ _q ∈ B_ne1, (((ℓ : ℝ) / 2) * Real.log (p₁ : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ q ∈ B_ne1, ((ℓ - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := Finset.sum_le_sum fun q hq ↦
                  mul_le_mul hℓ_half
                    (Real.log_le_log hp₁_pos (by exact_mod_cast
                      (hq_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.1))
                    hlogp₁_pos.le (by positivity)
        have hterm_ℓ : (n.factorization ℓ : ℝ) * Real.log (ℓ : ℝ) ≤
            C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
          by_cases hℓm : ℓ ∈ n.primeFactors
          · have h1 := ((habcδ n hodd hperf).1 ℓ hℓm).2
            have h2 : (n.factorization ℓ : ℝ) ≤ ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ _
            exact (mul_le_mul_of_nonneg_right h2
              (Real.log_nonneg (by exact_mod_cast hℓ.one_le))).trans h1
          · have h0 : n.factorization ℓ = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd ↦
                hℓm (Nat.mem_primeFactors.mpr ⟨hℓ, hd, hperf.2.ne'⟩)
            rw [h0, Nat.cast_zero, zero_mul]; positivity
        have hsum_R : ∑ r ∈ R_other, (n.factorization r : ℝ) * Real.log (r : ℝ) ≤
            C_abc * (Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * Real.log Y := calc
          ∑ r ∈ R_other, (n.factorization r : ℝ) * Real.log (r : ℝ)
              ≤ ∑ _r ∈ R_other, (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hrn := (Finset.mem_filter.mp hr).1
                have h1 := ((habcδ n hodd hperf).1 r hrn).2
                have h2 : (n.factorization r : ℝ) ≤ ((n.factorization r + 1 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_succ _
                exact (mul_le_mul_of_nonneg_right h2
                  (Real.log_nonneg (by exact_mod_cast (hq_props r hrn).1.one_le))).trans h1
          _ = (R_other.card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Y / (ℓ : ℝ)) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
                mul_le_mul_of_nonneg_right hR_card (by positivity)
          _ = C_abc * (Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * Real.log Y := by
                have hY32 : Y * Y ^ ((1 : ℝ) / 2 + δ) = Y ^ ((3 : ℝ) / 2 + δ) := calc
                  Y * Y ^ ((1 : ℝ) / 2 + δ) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) := by rw [Real.rpow_one]
                  _ = Y ^ ((3 : ℝ) / 2 + δ) := by rw [← Real.rpow_add hY_pos]; congr 1; ring
                calc
                  (Y / (ℓ : ℝ)) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y)
                      = C_abc * ((Y * Y ^ ((1 : ℝ) / 2 + δ)) / (ℓ : ℝ)) * Real.log Y := by ring
                  _ = C_abc * (Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * Real.log Y := by rw [hY32]
        have hRHS_bound : (B_ne1.card : ℝ) * (((ℓ : ℝ) / 2) * Real.log (p₁ : ℝ)) ≤
            (C_abc * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * (D + 1)) *
              Real.log (p₁ : ℝ) := calc
          (B_ne1.card : ℝ) * (((ℓ : ℝ) / 2) * Real.log (p₁ : ℝ))
              ≤ C_abc * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * Real.log Y := by
                linarith
          _ ≤ C_abc * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) *
                ((D + 1) * Real.log (p₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogY_le_D1 (by positivity)
          _ = (C_abc * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * (D + 1)) *
                Real.log (p₁ : ℝ) := by ring
        have hdiv_log : (B_ne1.card : ℝ) * ((ℓ : ℝ) / 2) ≤
            C_abc * (D + 1) * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) := by
          have h := le_of_mul_le_mul_right (by linarith :
            ((B_ne1.card : ℝ) * ((ℓ : ℝ) / 2)) * Real.log (p₁ : ℝ) ≤
              (C_abc * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ)) * (D + 1)) *
                Real.log (p₁ : ℝ)) hlogp₁_pos
          linarith
        have hdiv_ℓ : (B_ne1.card : ℝ) ≤
            2 * C_abc * (D + 1) * (Y ^ ((1 : ℝ) / 2 + δ) / (ℓ : ℝ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ) ^ 2) := by
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) / 2)).mpr hdiv_log
          calc
            (B_ne1.card : ℝ) ≤ (C_abc * (D + 1) *
                (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ))) / ((ℓ : ℝ) / 2) := h
            _ = 2 * C_abc * (D + 1) *
                  (Y ^ ((1 : ℝ) / 2 + δ) / (ℓ : ℝ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ) ^ 2) := by
                  field_simp [hℓ_pos.ne']
        have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
        have h1_le : Y ^ ((1 : ℝ) / 2 + δ) / (ℓ : ℝ) ≤ Y ^ ((1 : ℝ) / 2 + δ) :=
          div_le_self (Real.rpow_nonneg hY_pos.le _) hℓ_ge1
        exact hdiv_ℓ.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hY12 : Y ^ ((1 : ℝ) / 2 + δ) ≤ M_C * (p₁ : ℝ) ^ (D / 2 + D * δ) := calc
      Y ^ ((1 : ℝ) / 2 + δ) ≤ (C * (p₁ : ℝ) ^ D) ^ ((1 : ℝ) / 2 + δ) :=
        Real.rpow_le_rpow hY_pos.le hspread (by positivity)
      _ = C ^ ((1 : ℝ) / 2 + δ) * (p₁ : ℝ) ^ (D / 2 + D * δ) := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg hp₁_pos.le _), ← Real.rpow_mul hp₁_pos.le]
            congr 2; ring
      _ ≤ M_C * (p₁ : ℝ) ^ (D / 2 + D * δ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp₁_pos.le _)
    have hY32 : Y ^ ((3 : ℝ) / 2 + δ) ≤ M_C * (p₁ : ℝ) ^ (3 * D / 2 + D * δ) := calc
      Y ^ ((3 : ℝ) / 2 + δ) ≤ (C * (p₁ : ℝ) ^ D) ^ ((3 : ℝ) / 2 + δ) :=
        Real.rpow_le_rpow hY_pos.le hspread (by positivity)
      _ = C ^ ((3 : ℝ) / 2 + δ) * (p₁ : ℝ) ^ (3 * D / 2 + D * δ) := by
            rw [Real.mul_rpow hC.le (Real.rpow_nonneg hp₁_pos.le _), ← Real.rpow_mul hp₁_pos.le]
            congr 2; ring
      _ ≤ M_C * (p₁ : ℝ) ^ (3 * D / 2 + D * δ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp₁_pos.le _)
    have h1_le_Y12 : (1 : ℝ) ≤ Y ^ ((1 : ℝ) / 2 + δ) := Real.one_le_rpow hY_ge1 (by positivity)
    have hB_R : (B.card : ℝ) ≤ (B₁_set.card : ℝ) + 1 + (B_ne1.card : ℝ) := by exact_mod_cast hB_card_split
    have hY32_div : Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ) ^ 2 ≤
        M_C * ((p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2) := by
      have h := div_le_div_of_nonneg_right hY32 (sq_nonneg (ℓ : ℝ))
      rwa [mul_div_assoc] at h
    have hBne1_p1 : (B_ne1.card : ℝ) ≤ 2 * C_abc * (D + 1) * M_C *
        ((p₁ : ℝ) ^ (D / 2 + D * δ) + (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2) := calc
      (B_ne1.card : ℝ) ≤ 2 * C_abc * (D + 1) * (Y ^ ((1 : ℝ) / 2 + δ) + Y ^ ((3 : ℝ) / 2 + δ) / (ℓ : ℝ) ^ 2) := hBne1_le
      _ ≤ 2 * C_abc * (D + 1) *
            (M_C * (p₁ : ℝ) ^ (D / 2 + D * δ) + M_C * ((p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hY12 hY32_div) (by positivity)
      _ = 2 * C_abc * (D + 1) * M_C *
            ((p₁ : ℝ) ^ (D / 2 + D * δ) + (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2) := by ring
    have hB1_p1 : (B₁_set.card : ℝ) + 1 ≤ (C_abc + 1) * M_C *
        ((p₁ : ℝ) ^ (D / 2 + D * δ) + (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2) := by
      have hnn : (0 : ℝ) ≤ (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2 := by positivity
      have h1 : (B₁_set.card : ℝ) + 1 ≤ (C_abc + 1) * Y ^ ((1 : ℝ) / 2 + δ) := by linarith
      have h2 : (C_abc + 1) * Y ^ ((1 : ℝ) / 2 + δ) ≤ (C_abc + 1) * (M_C * (p₁ : ℝ) ^ (D / 2 + D * δ)) :=
        mul_le_mul_of_nonneg_left hY12 (by positivity)
      have h3 : (C_abc + 1) * M_C * (p₁ : ℝ) ^ (D / 2 + D * δ) ≤
          (C_abc + 1) * M_C * ((p₁ : ℝ) ^ (D / 2 + D * δ) + (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (ℓ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    dsimp only [C_δ]
    linarith

private theorem model_m1_poly_spread_no_large_minFac_of_H_card_le_zp
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {D C C₂ β : ℝ} (hD : 0 < D) (hC : 0 < C) (_hC₂ : 0 < C₂) (hβ : β < 2) :
    ∃ P_thr : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P_thr ≤ n.minFac →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        C₂ * (n.minFac : ℝ) ^ β → False := by
  let β' : ℝ := (max 0 β + 2) / 2
  have hβ'_lt2 : β' < 2 := by have : max 0 β < 2 := max_lt (by norm_num) hβ; dsimp only [β']; linarith
  have hβ_lt : β < β' := by
    have h1 : β ≤ max 0 β := le_max_right 0 β
    have h2 : max 0 β < 2 := max_lt (by norm_num) hβ
    dsimp only [β']; linarith
  set δ : ℝ := β' - β
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨P_SN, c₀, hc₀_pos, hSN⟩ := unconditional_smooth_super_norton_stretched_exp PS hPS hβ'_lt2
  obtain ⟨P_exp, hexp⟩ := const_mul_rpow_le_exp_rpow_zp hC hD hc₀_pos
  let P_C : ℕ := Nat.ceil ((max 1 C₂) ^ (1 / δ)) + 1
  refine ⟨max (max 3 P_SN) (max P_exp P_C), fun n hodd hperf hP hspread hH ↦ ?_⟩
  have hmf3 : 3 ≤ n.minFac := le_trans (le_trans (le_max_left 3 P_SN) (le_max_left _ _)) hP
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC₂_le : C₂ ≤ (n.minFac : ℝ) ^ δ := by
    have h1 : (max 1 C₂) ^ (1 / δ) ≤ (n.minFac : ℝ) := by
      have hcast : (P_C : ℝ) ≤ (n.minFac : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right P_exp P_C) (le_max_right _ _)) hP
      have hceil := Nat.le_ceil ((max 1 C₂) ^ (1 / δ))
      dsimp only [P_C] at hcast; push_cast at hcast; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hδ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hpow
    exact (le_max_right 1 C₂).trans hpow
  have hH' : ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
      (n.minFac : ℝ) ^ β' := calc
    _ ≤ C₂ * (n.minFac : ℝ) ^ β := hH
    _ ≤ (n.minFac : ℝ) ^ δ * (n.minFac : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hC₂_le (Real.rpow_nonneg hmf_pos.le _)
    _ = (n.minFac : ℝ) ^ β' := by rw [← Real.rpow_add hmf_pos]; congr 1; dsimp only [δ]; ring
  have hlt := (hSN n hodd hperf
    (le_trans (le_trans (le_max_right 3 P_SN) (le_max_left _ _)) hP) hH').1
  have hle := hexp (n.minFac : ℝ)
    (by exact_mod_cast le_trans (le_trans (le_max_left P_exp P_C) (le_max_right _ _)) hP)
  linarith

private theorem finite_opn_of_minFac_le_and_poly_spread_zp
    {P_thr : ℕ} {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n.minFac ≤ P_thr ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D}.Finite := by
  let M : ℕ := Nat.floor (C * (P_thr : ℝ) ^ D)
  refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hmf_le, hspread⟩
  obtain ⟨_, _, _, hq_all⟩ := opn_smooth_props_zp hodd hperf
  have hP1_le : nthLargestPrimeFactor n 1 ≤ M := Nat.le_floor (hspread.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmf_le) hD.le) hC.le))
  have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
    Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2.2.1 hP1_le⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact ⟨hodd, hperf, hcard⟩

open Classical in
/-- **Breaking Model M1 Beyond `D = 2` (`2 ≤ D < 4` & `D < 8/3`, `EffectiveABC` ALONE)**:
for any finite set `PS` of odd primes, `2 ≤ D < 4`, and `C, C₁ > 0`, under the Model M1 bridge
hypothesis `(∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ v_q(n) + 1) ∨ (∀ r.Prime, r < p₁ → ¬ r ∣ v_q(n) + 1))`:
1. (**All `D < 4`, `α < 2 - D / 2`**): every sufficiently large Model M1 OPN with `P₁(n) ≤ C p₁^D`
   is FORCED to have a prime `ℓ ≥ p₁` with `C₁ p₁^α < |B(ℓ)|`, and the complementary set is FINITE;
2. (**`D < 8 / 3`, `γ < 4 - 3 * D / 2`**): every sufficiently large Model M1 OPN with
   `P₁(n) ≤ C p₁^D` is FORCED to have `C₁ p₁^γ < |(H_{p₁}).image (v_q + 1)|`, and the
   complementary set is FINITE. -/
theorem opn_model_m1_beyond_D2_dual_forcing_and_finite_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {D C C₁ : ℝ} (hD2 : 2 ≤ D) (hD4 : D < 4) (hC : 0 < C) (hC₁ : 0 < C₁) :
    (∀ {α : ℝ}, α < 2 - D / 2 →
      (∃ P_thr : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P_thr ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) →
        ∃ ℓ : ℕ, ℓ.Prime ∧ n.minFac ≤ ℓ ∧
          C₁ * (n.minFac : ℝ) ^ α <
            ((n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ)) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D ∧
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) ∧
        (∀ ℓ : ℕ, ℓ.Prime → n.minFac ≤ ℓ →
          ((n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ) ≤
            C₁ * (n.minFac : ℝ) ^ α)}.Finite) ∧
    (D < 8 / 3 → ∀ {γ : ℝ}, γ < 4 - 3 * D / 2 →
      (∃ P_thr : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P_thr ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) →
        let H_p1 := n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))
        C₁ * (n.minFac : ℝ) ^ γ <
          ((H_p1.image (fun q ↦ n.factorization q + 1)).card : ℝ)) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D ∧
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) ∧
        let H_p1 := n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))
        ((H_p1.image (fun q ↦ n.factorization q + 1)).card : ℝ) ≤
          C₁ * (n.minFac : ℝ) ^ γ}.Finite) := by
  have hD_pos : 0 < D := by linarith
  constructor
  · -- Part 1: `2 ≤ D < 4`, `α < 2 - D / 2`
    intro α hα
    obtain ⟨P₀, B₁, _, hB₁_ge1, _, hsubq⟩ :=
      opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc hABC hD2 hD4 hC (δ := 1) (by norm_num)
    have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨P_SN, hno_large⟩ := model_m1_poly_spread_no_large_minFac_of_H_card_le_zp PS hPS
      hD_pos hC (mul_pos hB₁_pos hC₁) (by linarith : D / 2 + α < 2)
    let P_thr : ℕ := max P₀ P_SN
    have hforce : ∀ n : ℕ, Odd n → Nat.Perfect n → P_thr ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) →
        ∃ ℓ : ℕ, ℓ.Prime ∧ n.minFac ≤ ℓ ∧
          C₁ * (n.minFac : ℝ) ^ α <
            ((n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ) := by
      intro n hodd hperf hP hspread hbridge
      by_contra hnot; push Not at hnot
      set p₁ : ℕ := n.minFac
      obtain ⟨_, hp₁3, _, _⟩ := opn_smooth_props_zp hodd hperf
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      set H_PS := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
      set H_p1 := n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → r < p₁ → ¬ (r ∣ n.factorization q + 1))
      have hHsub : H_PS ⊆ H_p1 := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hnoPS⟩
        rcases hbridge q hqn with ⟨r, hrPS, hdvd⟩ | hrough
        · exact absurd hdvd (hnoPS r hrPS)
        · exact Finset.mem_filter.mpr ⟨hqn, hrough⟩
      have hrough_all := (hsubq n hodd hperf (le_trans (le_max_left P₀ P_SN) hP) hspread).1
      set N_L : ℕ := Nat.floor ((B₁ : ℝ) * (p₁ : ℝ) ^ (D / 2))
      set P_L := (Finset.Icc 1 N_L).filter (fun ℓ ↦ ℓ.Prime ∧ p₁ ≤ ℓ)
      have hmaps : ∀ q ∈ H_p1, n.factorization q + 1 ∈ P_L := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hrough⟩
        obtain ⟨hLpr, hp1L, hLcap⟩ := hrough_all q hqn hrough
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hLpr.one_le, Nat.le_floor hLcap⟩, hLpr, hp1L⟩
      have hHp1_le : (H_p1.card : ℝ) ≤ (B₁ : ℝ) * C₁ * (p₁ : ℝ) ^ (D / 2 + α) := by
        have hfib : H_p1.card = ∑ ℓ ∈ P_L, (H_p1.filter (fun q ↦ n.factorization q + 1 = ℓ)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
        have hsum_le : (H_p1.card : ℝ) ≤ (P_L.card : ℝ) * (C₁ * (p₁ : ℝ) ^ α) := by
          rw [hfib, Nat.cast_sum]
          calc
            ∑ ℓ ∈ P_L, ((H_p1.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ)
                ≤ ∑ _ℓ ∈ P_L, (C₁ * (p₁ : ℝ) ^ α) := Finset.sum_le_sum fun ℓ hℓ ↦ by
                  rcases (Finset.mem_filter.mp hℓ).2 with ⟨hℓp, hp1ℓ⟩
                  have hsub : H_p1.filter (fun q ↦ n.factorization q + 1 = ℓ) ⊆
                      n.primeFactors.filter (fun q ↦ n.factorization q + 1 = ℓ) :=
                    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
                  exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans (hnot ℓ hℓp hp1ℓ)
            _ = (P_L.card : ℝ) * (C₁ * (p₁ : ℝ) ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hPL_le : (P_L.card : ℝ) ≤ (B₁ : ℝ) * (p₁ : ℝ) ^ (D / 2) := by
          have h1 : P_L.card ≤ N_L := by
            calc P_L.card ≤ (Finset.Icc 1 N_L).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = N_L := by rw [Nat.card_Icc]; omega
          exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
        calc
          (H_p1.card : ℝ) ≤ (P_L.card : ℝ) * (C₁ * (p₁ : ℝ) ^ α) := hsum_le
          _ ≤ ((B₁ : ℝ) * (p₁ : ℝ) ^ (D / 2)) * (C₁ * (p₁ : ℝ) ^ α) :=
                mul_le_mul_of_nonneg_right hPL_le (by positivity)
          _ = (B₁ : ℝ) * C₁ * ((p₁ : ℝ) ^ (D / 2) * (p₁ : ℝ) ^ α) := by ring
          _ = (B₁ : ℝ) * C₁ * (p₁ : ℝ) ^ (D / 2 + α) := by rw [← Real.rpow_add hp₁_pos]
      have hHPS_le : (H_PS.card : ℝ) ≤ (B₁ : ℝ) * C₁ * (p₁ : ℝ) ^ (D / 2 + α) :=
        ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hHsub)).trans hHp1_le
      exact hno_large n hodd hperf (le_trans (le_max_right P₀ P_SN) hP) hspread hHPS_le
    refine ⟨⟨P_thr, hforce⟩,
      (finite_opn_of_minFac_le_and_poly_spread_zp (P_thr := P_thr) hD_pos hC).subset fun n hn ↦ ?_⟩
    rcases hn with ⟨hodd, hperf, hspread, hbridge, hfib_ub⟩
    have hle : n.minFac ≤ P_thr := by
      by_contra hgt; push Not at hgt
      obtain ⟨ℓ, hℓp, hp1ℓ, hlt⟩ := hforce n hodd hperf hgt.le hspread hbridge
      linarith [hfib_ub ℓ hℓp hp1ℓ]
    exact ⟨hodd, hperf, hle, hspread⟩
  · -- Part 2: `2 ≤ D < 8 / 3`, `γ < 4 - 3 * D / 2`
    intro _hD83 γ hγ
    let δ : ℝ := (4 - 3 * D / 2 - γ) / (2 * D)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    obtain ⟨P₀, _, C_δ, _, hCδ_pos, hsubq⟩ :=
      opn_subquartic_spread_p1_rough_prime_and_mod_ell_cap_of_abc hABC hD2 hD4 hC hδ_pos
    let β : ℝ := γ + (3 * D / 2 - 2 + D * δ)
    have hβ_lt2 : β < 2 := by
      have hDδ : D * δ = (4 - 3 * D / 2 - γ) / 2 := by dsimp only [δ]; field_simp [hD_pos.ne']
      dsimp only [β]; linarith
    obtain ⟨P_SN, hno_large⟩ := model_m1_poly_spread_no_large_minFac_of_H_card_le_zp PS hPS
      hD_pos hC (by positivity : 0 < 2 * C_δ * C₁) hβ_lt2
    let P_thr : ℕ := max P₀ P_SN
    have hforce : ∀ n : ℕ, Odd n → Nat.Perfect n → P_thr ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D →
        (∀ q ∈ n.primeFactors, (∃ r ∈ PS, r ∣ n.factorization q + 1) ∨
          (∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))) →
        let H_p1 := n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))
        C₁ * (n.minFac : ℝ) ^ γ < ((H_p1.image (fun q ↦ n.factorization q + 1)).card : ℝ) := by
      intro n hodd hperf hP hspread hbridge
      dsimp only
      by_contra hnot; push Not at hnot
      set p₁ : ℕ := n.minFac
      obtain ⟨_, hp₁3, _, _⟩ := opn_smooth_props_zp hodd hperf
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp₁_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 1 ≤ p₁ by omega)
      set H_PS := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
      set H_p1 := n.primeFactors.filter (fun q ↦
        ∀ r : ℕ, r.Prime → r < p₁ → ¬ (r ∣ n.factorization q + 1))
      have hHsub : H_PS ⊆ H_p1 := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hnoPS⟩
        rcases hbridge q hqn with ⟨r, hrPS, hdvd⟩ | hrough
        · exact absurd hdvd (hnoPS r hrPS)
        · exact Finset.mem_filter.mpr ⟨hqn, hrough⟩
      obtain ⟨hrough_all, hmod_all⟩ := hsubq n hodd hperf (le_trans (le_max_left P₀ P_SN) hP) hspread
      set L_img := H_p1.image (fun q ↦ n.factorization q + 1)
      have hmaps : ∀ q ∈ H_p1, n.factorization q + 1 ∈ L_img := fun q hq ↦
        Finset.mem_image.mpr ⟨q, hq, rfl⟩
      have hHp1_le : (H_p1.card : ℝ) ≤ (2 * C_δ * C₁) * (p₁ : ℝ) ^ β := by
        have hfib : H_p1.card = ∑ ℓ ∈ L_img, (H_p1.filter (fun q ↦ n.factorization q + 1 = ℓ)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
        have hsum_le : (H_p1.card : ℝ) ≤
            (L_img.card : ℝ) * (2 * C_δ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) := by
          rw [hfib, Nat.cast_sum]
          calc
            ∑ ℓ ∈ L_img, ((H_p1.filter (fun q ↦ n.factorization q + 1 = ℓ)).card : ℝ)
                ≤ ∑ _ℓ ∈ L_img, (2 * C_δ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) := by
                  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
                  rcases Finset.mem_image.mp hℓ with ⟨q, hqH, rfl⟩
                  rcases Finset.mem_filter.mp hqH with ⟨hqn, hrough⟩
                  obtain ⟨hℓp, hp1ℓ, _⟩ := hrough_all q hqn hrough
                  have hsub : H_p1.filter (fun x ↦ n.factorization x + 1 = n.factorization q + 1) ⊆
                      n.primeFactors.filter (fun x ↦ n.factorization x + 1 = n.factorization q + 1) :=
                    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
                  have h1 := ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans (hmod_all _ hℓp hp1ℓ)
                  have hℓ2_ge : (p₁ : ℝ) ^ 2 ≤ ((n.factorization q + 1 : ℕ) : ℝ) ^ 2 :=
                    pow_le_pow_left₀ hp₁_pos.le (by exact_mod_cast hp1ℓ) 2
                  have hdiv : (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / ((n.factorization q + 1 : ℕ) : ℝ) ^ 2 ≤
                      (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ) := by
                    calc
                      (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / ((n.factorization q + 1 : ℕ) : ℝ) ^ 2
                          ≤ (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (p₁ : ℝ) ^ 2 :=
                            div_le_div_of_nonneg_left (Real.rpow_nonneg hp₁_pos.le _) (sq_pos_of_pos hp₁_pos) hℓ2_ge
                      _ = (p₁ : ℝ) ^ (3 * D / 2 + D * δ) / (p₁ : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
                      _ = (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ) := by
                            rw [← Real.rpow_sub hp₁_pos]; congr 1; ring
                  have hpow_le : (p₁ : ℝ) ^ (D / 2 + D * δ) ≤ (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ) :=
                    Real.rpow_le_rpow_of_exponent_le hp₁_ge1 (by linarith)
                  have h2 := mul_le_mul_of_nonneg_left (add_le_add hpow_le hdiv) hCδ_pos.le
                  linarith
            _ = (L_img.card : ℝ) * (2 * C_δ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        calc
          (H_p1.card : ℝ) ≤ (L_img.card : ℝ) * (2 * C_δ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) := hsum_le
          _ ≤ (C₁ * (p₁ : ℝ) ^ γ) * (2 * C_δ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) :=
                mul_le_mul_of_nonneg_right hnot (by positivity)
          _ = (2 * C_δ * C₁) * ((p₁ : ℝ) ^ γ * (p₁ : ℝ) ^ (3 * D / 2 - 2 + D * δ)) := by ring
          _ = (2 * C_δ * C₁) * (p₁ : ℝ) ^ β := by rw [← Real.rpow_add hp₁_pos]
      have hHPS_le : (H_PS.card : ℝ) ≤ (2 * C_δ * C₁) * (p₁ : ℝ) ^ β :=
        ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hHsub)).trans hHp1_le
      exact hno_large n hodd hperf (le_trans (le_max_right P₀ P_SN) hP) hspread hHPS_le
    refine ⟨⟨P_thr, hforce⟩,
      (finite_opn_of_minFac_le_and_poly_spread_zp (P_thr := P_thr) hD_pos hC).subset fun n hn ↦ ?_⟩
    rcases hn with ⟨hodd, hperf, hspread, hbridge, himg_ub⟩
    have hle : n.minFac ≤ P_thr := by
      by_contra hgt; push Not at hgt
      linarith [hforce n hodd hperf hgt.le hspread hbridge]
    exact ⟨hodd, hperf, hle, hspread⟩

open Classical in
/-- **Shrinking-Window `c₀ p₁`-Rough Crush at Exact Quadratic Spread `D = 2` (`JointRadicalBoundStmt`)**:
for every `C > 0` and `0 < c₀ ≤ 1`, there exist `P₀ : ℕ` and `C' > 0` (ZERO GRH, ZERO `Poly = 0`!)
such that every odd perfect number `n` with `P₀ ≤ n.minFac` and `P₁(n) ≤ C * n.minFac ^ 2`
satisfies, for `H := {q ∈ n.primeFactors : ∀ r.Prime, (r : ℝ) < c₀ * p₁ → ¬ r ∣ v_q(n) + 1}`:
- `|H| ≤ C' * p₁ / log p₁`;
- `∑_{q ∈ H} 1 / q ≤ C' / log p₁`. -/
theorem opn_quad_spread_c0_p1_rough_crush_of_jointRadical
    (hJR : JointRadicalBoundStmt) {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) :
    ∃ P₀ : ℕ, ∃ C' : ℝ, 0 < C' ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        P₀ ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 →
        let H := n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → (r : ℝ) < c₀ * (n.minFac : ℝ) → ¬ (r ∣ n.factorization q + 1))
        (H.card : ℝ) ≤ C' * (n.minFac : ℝ) / Real.log (n.minFac : ℝ) ∧
        ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ C' / Real.log (n.minFac : ℝ) := by
  obtain ⟨K₀, hK₀_pos, habc1⟩ := abc_one_of_jointRadicalBound hJR
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_of_abc_one_zp hK₀_pos habc1
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / 8) (by norm_num)
  let B_crude : ℝ := (A₁ + 3) * Cτ * 2
  have hBcrude_pos : 0 < B_crude := by positivity
  let C_crude : ℝ := B_crude ^ ((8 : ℝ) / 7)
  have hCcrude_pos : 0 < C_crude := Real.rpow_pos_of_pos hBcrude_pos _
  -- Prober Guard #2: scale `k`, `P₁`, AND `P₃` by `c₀`
  let k : ℕ := Nat.ceil (192 * C / c₀ ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨M, C₀, hC₀_pos, hfreq⟩ :=
    opn_frequent_exponent_cap_of_jointRadicalBound hJR hk1 (α := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let M' : ℕ := max 1 M
  let B₁ : ℕ := Nat.ceil (A₁ + 6 * Real.sqrt (3 * C)) + 1
  have hB₁_ge1 : 1 ≤ B₁ := Nat.le_add_left 1 _
  let P₁ : ℕ := Nat.ceil ((C_crude * C ^ ((3 : ℝ) / 4) / c₀ ^ 2) ^ 2) + 1
  let P₂ : ℕ := Nat.ceil C + 1
  let P₃ : ℕ := Nat.ceil (2 * C₀ / c₀) + 1
  let P₀ : ℕ := max 3 (max P₁ (max P₂ P₃))
  let C' : ℝ := 4 * (M' : ℝ) * (B₁ : ℝ)
  have hC'_pos : 0 < C' := by
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 M))
    have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨P₀, C', hC'_pos, fun n hodd hperf hP₀ hspread ↦ ?_⟩
  dsimp only
  set p₁ : ℕ := n.minFac
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  set H := n.primeFactors.filter (fun q ↦
    ∀ r : ℕ, r.Prime → (r : ℝ) < c₀ * (p₁ : ℝ) → ¬ (r ∣ n.factorization q + 1))
  obtain ⟨_, hp₁3, hY3, hq_props⟩ := opn_smooth_props_zp hodd hperf
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_pos : 0 < Y := by dsimp only [Y]; exact Nat.cast_pos.mpr (by omega)
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp₁3)))
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_zp
      (Real.log_le_log (by norm_num) (by dsimp only [Y]; exact_mod_cast hY3))
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by dsimp only [Y]; exact_mod_cast (show 1 ≤ Y_nat by omega)) hlogY_gt1.le)
  -- Step 1: crude `L ≤ C_crude * Y ^ (3 / 4)`
  have hcrude_L : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ C_crude * Y ^ ((3 : ℝ) / 4) := by
    intro q hq
    set L : ℕ := n.factorization q + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have h2 := (hbase n hodd hperf q hq).2
    have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
      have : 1 ≤ L.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hL_prod : (L : ℝ) ≤ (A₁ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
      have h1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) :=
        one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_YlogY_ge1
      have hA_mul : A₁ ≤ A₁ * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) :=
        le_mul_of_one_le_right hA₁_pos.le h1
      dsimp only [Y] at h1 hA_mul ⊢; linarith
    have hsqrt_bound : Real.sqrt (Y * Real.log Y) ≤ 2 * Y ^ ((5 : ℝ) / 8) := by
      have hlog_le : Real.log Y ≤ 4 * Y ^ ((1 : ℝ) / 4) := by
        simpa only [one_div, inv_inv] using log_le_inv_mul_rpow_zp hY_pos (by norm_num : (0 : ℝ) < 1 / 4)
      have hsr : Real.sqrt (Real.log Y) ≤ 2 * Y ^ ((1 : ℝ) / 8) := calc
        Real.sqrt (Real.log Y) ≤ Real.sqrt (4 * Y ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 4 * Real.sqrt (Y ^ ((1 : ℝ) / 4)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Y ^ ((1 : ℝ) / 8) := by
              rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; norm_num
      calc
        Real.sqrt (Y * Real.log Y) = Real.sqrt Y * Real.sqrt (Real.log Y) := Real.sqrt_mul hY_pos.le _
        _ ≤ Real.sqrt Y * (2 * Y ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)
        _ = 2 * (Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 8)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = 2 * Y ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hY_pos]; norm_num
    have hL_ineq : (L : ℝ) ≤ B_crude * Y ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := calc
      (L : ℝ) ≤ (A₁ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := hL_prod
      _ ≤ (A₁ + 3) * (Cτ * (L : ℝ) ^ ((1 : ℝ) / 8)) * (2 * Y ^ ((5 : ℝ) / 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hτ L hL1) (by positivity)) hsqrt_bound
              (Real.sqrt_nonneg _) (by positivity)
      _ = B_crude * Y ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by dsimp only [B_crude]; ring
    have hL_78 : (L : ℝ) ^ ((7 : ℝ) / 8) ≤ B_crude * Y ^ ((5 : ℝ) / 8) := by
      have hsplit : (L : ℝ) = (L : ℝ) ^ ((7 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_add hL_pos, show (7 : ℝ) / 8 + 1 / 8 = 1 by norm_num, Real.rpow_one]
      exact le_of_mul_le_mul_right (by rwa [← hsplit]) (Real.rpow_pos_of_pos hL_pos _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hL_78 (by norm_num : (0 : ℝ) ≤ 8 / 7)
    rw [← Real.rpow_mul hL_pos.le, show ((7 : ℝ) / 8) * (8 / 7) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow hBcrude_pos.le (Real.rpow_nonneg hY_pos.le _),
      ← Real.rpow_mul hY_pos.le, show ((5 : ℝ) / 8) * (8 / 7) = 5 / 7 by norm_num] at hpow
    have hY1 : (1 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast (show 1 ≤ Y_nat by omega)
    exact hpow.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) hCcrude_pos.le)
  -- Step 2: `(1/3) * log Y ≤ log q`, and every `q ∈ H` has `L.Prime`, `c₀ p₁ ≤ L ≤ B₁ p₁`, `τ(L) = 2`
  have hp₁_gt_C : C < (p₁ : ℝ) := by
    have h2 : (P₂ : ℝ) ≤ (p₁ : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left P₂ P₃) (le_trans (le_max_right P₁ _) (le_max_right 3 _))) hP₀
    have h3 := Nat.le_ceil C
    dsimp only [P₂] at h2; push_cast at h2; linarith
  have hlogY_le_3p₁ : Real.log Y ≤ 3 * Real.log (p₁ : ℝ) := by
    have hY_le_p13 : Y ≤ (p₁ : ℝ) ^ 3 := calc
      Y ≤ C * (p₁ : ℝ) ^ 2 := hspread
      _ ≤ (p₁ : ℝ) * (p₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp₁_gt_C.le (sq_nonneg _)
      _ = (p₁ : ℝ) ^ 3 := by ring
    have h := Real.log_le_log hY_pos hY_le_p13
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hlog_third : ∀ q ∈ n.primeFactors, (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) := fun q hq ↦ by
    have h1 : Real.log (p₁ : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hq).2.2.1)
    linarith
  have hH_prime_and_cap : ∀ q ∈ H,
      (n.factorization q + 1).Prime ∧
      c₀ * (p₁ : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) ∧
      (n.factorization q + 1).divisors.card = 2 ∧
      n.factorization q + 1 ≤ B₁ * p₁ := by
    intro q hq
    obtain ⟨hqm, hrough⟩ := Finset.mem_filter.mp hq
    set L : ℕ := n.factorization q + 1
    have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.2.1; omega
    have hL_lt_sq : (L : ℝ) < (c₀ * (p₁ : ℝ)) ^ 2 := by
      have hp₁_gt_P1 : (C_crude * C ^ ((3 : ℝ) / 4) / c₀ ^ 2) ^ 2 < (p₁ : ℝ) := by
        have h2 : (P₁ : ℝ) ≤ (p₁ : ℝ) := by
          exact_mod_cast le_trans (le_trans (le_max_left P₁ _) (le_max_right 3 _)) hP₀
        have h3 := Nat.le_ceil ((C_crude * C ^ ((3 : ℝ) / 4) / c₀ ^ 2) ^ 2)
        dsimp only [P₁] at h2; push_cast at h2; linarith
      have hcoeff_lt : C_crude * C ^ ((3 : ℝ) / 4) < c₀ ^ 2 * (p₁ : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : C_crude * C ^ ((3 : ℝ) / 4) / c₀ ^ 2 < (p₁ : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.lt_sqrt (by positivity)).mpr hp₁_gt_P1
        have := (div_lt_iff₀ (sq_pos_of_pos hc₀)).mp h1
        linarith
      have hL_le : (L : ℝ) ≤ (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := calc
        (L : ℝ) ≤ C_crude * Y ^ ((3 : ℝ) / 4) := hcrude_L q hqm
        _ ≤ C_crude * (C * (p₁ : ℝ) ^ 2) ^ ((3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY_pos.le hspread (by norm_num)) hCcrude_pos.le
        _ = (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [Real.mul_rpow hC.le (sq_nonneg _), ← Real.rpow_natCast (p₁ : ℝ) 2,
                ← Real.rpow_mul hp₁_pos.le, show ((2 : ℕ) : ℝ) * (3 / 4) = 3 / 2 by norm_num]; ring
      calc
        (L : ℝ) ≤ (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := hL_le
        _ < (c₀ ^ 2 * (p₁ : ℝ) ^ ((1 : ℝ) / 2)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
              mul_lt_mul_of_pos_right hcoeff_lt (Real.rpow_pos_of_pos hp₁_pos _)
        _ = c₀ ^ 2 * ((p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ = (c₀ * (p₁ : ℝ)) ^ 2 := by
              rw [← Real.rpow_add hp₁_pos, show (1 : ℝ) / 2 + 3 / 2 = 2 by norm_num,
                Real.rpow_two]; ring
    have hL_mf_pr : L.minFac.Prime := Nat.minFac_prime (by omega)
    have hL_mf_dvd : L.minFac ∣ L := Nat.minFac_dvd L
    have hc₀_le_mf : c₀ * (p₁ : ℝ) ≤ (L.minFac : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hrough L.minFac hL_mf_pr hlt hL_mf_dvd
    have hc₀_le_L : c₀ * (p₁ : ℝ) ≤ (L : ℝ) :=
      hc₀_le_mf.trans (by exact_mod_cast Nat.le_of_dvd (by omega) hL_mf_dvd)
    have hL_pr : L.Prime := by
      by_contra hnot
      have hsq : ((L.minFac ^ 2 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast Nat.minFac_sq_le_self (by omega) hnot
      have h1 : (c₀ * (p₁ : ℝ)) ^ 2 ≤ ((L.minFac ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hc₀_le_mf 2
      linarith
    have htau2 : L.divisors.card = 2 := by
      rw [hL_pr.divisors, Finset.card_pair hL_pr.ne_one.symm]
    have hL_le_B1 : L ≤ B₁ * p₁ := by
      have h1 := (hbase n hodd hperf q hqm).1
      have hlogq_pos : 0 < Real.log (q : ℝ) :=
        lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_zp
          (Real.log_le_log (by norm_num) (by exact_mod_cast (hq_props q hqm).2.1)))
      have hlogY_le_3q : Real.log Y ≤ 3 * Real.log (q : ℝ) := by have := hlog_third q hqm; linarith
      have hsqrt_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
          Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ) := by
        have hinner : Y * Real.log Y * Real.log (q : ℝ) ≤
            (3 * C * (p₁ : ℝ) ^ 2) * (Real.log (q : ℝ)) ^ 2 := by
          have ha : Y * Real.log Y ≤ (C * (p₁ : ℝ) ^ 2) * (3 * Real.log (q : ℝ)) :=
            mul_le_mul hspread hlogY_le_3q hlogY_pos.le (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha hlogq_pos.le
          nlinarith
        calc
          Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
              ≤ Real.sqrt ((3 * C * (p₁ : ℝ) ^ 2) * (Real.log (q : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
          _ = Real.sqrt (3 * C * (p₁ : ℝ) ^ 2) * Real.sqrt ((Real.log (q : ℝ)) ^ 2) :=
                Real.sqrt_mul (by positivity) _
          _ = (Real.sqrt (3 * C) * Real.sqrt ((p₁ : ℝ) ^ 2)) * Real.log (q : ℝ) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlogq_pos.le]
          _ = Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ) := by rw [Real.sqrt_sq hp₁_pos.le]
      have hmul_logq : (L : ℝ) * Real.log (q : ℝ) ≤
          (A₁ + 6 * Real.sqrt (3 * C) * (p₁ : ℝ)) * Real.log (q : ℝ) := by
        rw [show n.factorization q + 1 = L from rfl, htau2] at h1
        have h6 : 3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
            6 * (Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ)) := by
          calc
            3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
                = 6 * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) := by push_cast; ring
            _ ≤ 6 * (Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
        dsimp only [Y] at h6 ⊢; linarith
      have hL_lin : (L : ℝ) ≤ A₁ + 6 * Real.sqrt (3 * C) * (p₁ : ℝ) :=
        le_of_mul_le_mul_right hmul_logq hlogq_pos
      have hL_leR : (L : ℝ) ≤ ((B₁ * p₁ : ℕ) : ℝ) := by
        have hA_mul : A₁ ≤ A₁ * (p₁ : ℝ) :=
          le_mul_of_one_le_right hA₁_pos.le (by exact_mod_cast (show 1 ≤ p₁ by omega))
        have hB1_ge : A₁ + 6 * Real.sqrt (3 * C) ≤ (B₁ : ℝ) := by
          have := Nat.le_ceil (A₁ + 6 * Real.sqrt (3 * C))
          dsimp only [B₁]; push_cast; linarith
        calc
          (L : ℝ) ≤ (A₁ + 6 * Real.sqrt (3 * C)) * (p₁ : ℝ) := by linarith
          _ ≤ (B₁ : ℝ) * (p₁ : ℝ) := mul_le_mul_of_nonneg_right hB1_ge hp₁_pos.le
          _ = ((B₁ * p₁ : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hL_leR
    exact ⟨hL_pr, hc₀_le_L, htau2, hL_le_B1⟩
  -- Step 3: No exponent `L` occurs `≥ M'` times in `H`
  have hfiber_lt : ∀ L : ℕ, (H.filter (fun q ↦ n.factorization q + 1 = L)).card < M' := by
    intro L
    by_contra hge; push Not at hge
    have hM'_ge1 : 1 ≤ M' := le_max_left 1 M
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter (fun q ↦ n.factorization q + 1 = L)).card)
    obtain ⟨hq₀_H, hq₀_L⟩ := Finset.mem_filter.mp hq₀
    obtain ⟨hL_pr, hc₀_le_L, htau2, _⟩ := hH_prime_and_cap q₀ hq₀_H
    rw [hq₀_L] at hL_pr hc₀_le_L htau2
    have hsub : H.filter (fun q ↦ n.factorization q + 1 = L) ⊆
        n.primeFactors.filter (fun q : ℕ ↦ (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L) := by
      intro q hq
      obtain ⟨hqH, hqL⟩ := Finset.mem_filter.mp hq
      have hqm := (Finset.mem_filter.mp hqH).1
      exact Finset.mem_filter.mpr ⟨hqm, hlog_third q hqm, hqL⟩
    have hM_le : M ≤ (n.primeFactors.filter (fun q : ℕ ↦
        (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L)).card :=
      le_trans (le_max_right 1 M) (le_trans hge (Finset.card_le_card hsub))
    have hcap := hfreq n hodd hperf L hL_pr.two_le hM_le
    rw [htau2] at hcap
    have hk_ge : 192 * C / c₀ ^ 2 ≤ (k : ℝ) := by
      have h1 := Nat.le_ceil (192 * C / c₀ ^ 2)
      dsimp only [k]; push_cast; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 3))) ≤ (c₀ / 8) * (p₁ : ℝ) := by
      have hinner : Y / ((k : ℝ) * ((1 : ℝ) / 3)) ≤ ((c₀ / 8) * (p₁ : ℝ)) ^ 2 := by
        have h1 : Y / ((k : ℝ) * ((1 : ℝ) / 3)) = 3 * Y / (k : ℝ) := by field_simp [hk_pos.ne']
        rw [h1, div_le_iff₀ hk_pos]
        have h2 : 3 * Y ≤ 3 * C * (p₁ : ℝ) ^ 2 := by linarith
        have h3 : ((c₀ / 8) * (p₁ : ℝ)) ^ 2 * (192 * C / c₀ ^ 2) = 3 * C * (p₁ : ℝ) ^ 2 := by
          field_simp [hc₀.ne']; ring
        have h4 : ((c₀ / 8) * (p₁ : ℝ)) ^ 2 * (192 * C / c₀ ^ 2) ≤ ((c₀ / 8) * (p₁ : ℝ)) ^ 2 * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (sq_nonneg _)
        linarith
      calc
        Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 3)))
            ≤ Real.sqrt (((c₀ / 8) * (p₁ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = (c₀ / 8) * (p₁ : ℝ) := Real.sqrt_sq (by positivity)
    have hC₀_lt : C₀ < (c₀ / 2) * (p₁ : ℝ) := by
      have h2 : (P₃ : ℝ) ≤ (p₁ : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_right P₂ P₃) (le_trans (le_max_right P₁ _) (le_max_right 3 _))) hP₀
      have h3 := Nat.le_ceil (2 * C₀ / c₀)
      have h4 : 2 * C₀ / c₀ < (p₁ : ℝ) := by dsimp only [P₃] at h2; push_cast at h2; linarith
      have := (div_lt_iff₀ hc₀).mp h4
      linarith
    have h4 : 2 * ((2 : ℕ) : ℝ) * Real.sqrt ((Y_nat : ℝ) / ((k : ℝ) * ((1 : ℝ) / 3))) ≤
        (c₀ / 2) * (p₁ : ℝ) := by
      dsimp only [Y] at hsqrt_le; push_cast; linarith
    linarith
  -- Step 4: Count `H` fiberwise over primes `L ∈ [1, B₁ * p₁]`
  set P_set := (Finset.Icc 1 (B₁ * p₁)).filter Nat.Prime
  have hH_maps : ∀ q ∈ H, n.factorization q + 1 ∈ P_set := fun q hq ↦ by
    obtain ⟨hL_pr, _, _, hL_le⟩ := hH_prime_and_cap q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL_pr.one_le, hL_le⟩, hL_pr⟩
  have hH_card_nat : H.card ≤ P_set.card * M' := by
    rw [Finset.card_eq_sum_card_fiberwise hH_maps]
    calc
      ∑ L ∈ P_set, (H.filter (fun q ↦ n.factorization q + 1 = L)).card
          ≤ ∑ _L ∈ P_set, M' := Finset.sum_le_sum fun L _ ↦ (hfiber_lt L).le
      _ = P_set.card * M' := by rw [Finset.sum_const, smul_eq_mul]
  have hB1p1_ge2 : 2 ≤ B₁ * p₁ := by
    have h1 : 1 * 3 ≤ B₁ * p₁ := Nat.mul_le_mul hB₁_ge1 hp₁3
    omega
  have hPset_le : (P_set.card : ℝ) ≤ 4 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by
    have hcheb := primeCounting_le_four_mul_div_log hB1p1_ge2
    have hlog_mono : Real.log (p₁ : ℝ) ≤ Real.log ((B₁ * p₁ : ℕ) : ℝ) :=
      Real.log_le_log hp₁_pos (by exact_mod_cast Nat.le_mul_of_pos_left p₁ (by omega))
    have hdiv_le := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * ((B₁ * p₁ : ℕ) : ℝ))
      hlogp₁_pos hlog_mono
    have hcast : 4 * ((B₁ * p₁ : ℕ) : ℝ) / Real.log (p₁ : ℝ) =
        4 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by push_cast; ring
    exact hcheb.trans (hdiv_le.trans_eq hcast)
  have hH_card_real : (H.card : ℝ) ≤ C' * (p₁ : ℝ) / Real.log (p₁ : ℝ) := calc
    (H.card : ℝ) ≤ (P_set.card : ℝ) * (M' : ℝ) := by exact_mod_cast hH_card_nat
    _ ≤ (4 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ)) * (M' : ℝ) :=
          mul_le_mul_of_nonneg_right hPset_le (Nat.cast_nonneg M')
    _ = C' * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by dsimp only [C']; ring
  have hH_recip : ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ C' / Real.log (p₁ : ℝ) := calc
    ∑ q ∈ H, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ H, ((1 : ℝ) / (p₁ : ℝ)) := Finset.sum_le_sum fun q hq ↦
          one_div_le_one_div_of_le hp₁_pos
            (by exact_mod_cast (hq_props q (Finset.mem_filter.mp hq).1).2.2.1)
    _ = (H.card : ℝ) * ((1 : ℝ) / (p₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C' * (p₁ : ℝ) / Real.log (p₁ : ℝ)) * ((1 : ℝ) / (p₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hH_card_real (by positivity)
    _ = C' / Real.log (p₁ : ℝ) := by field_simp [hp₁_pos.ne', hlogp₁_pos.ne']
  exact ⟨hH_card_real, hH_recip⟩

/-! ### Block 5 — Pure-`ℕ` Anti-Spoof & Sharpness Certification -/

/-- **Descartes Anti-Spoof & Sub-Scale / `k`-Color / Model M1 Sharpness Certificate (100% pure `ℕ`)**:
certifies:
1. Descartes' spoof `descartesSpoofNat = 198585576189` (`P₁ = 61`, `127 ∣ σ₁(19²)`, `61 < 127`,
   `¬ Nat.Perfect 198585576189`);
2. Sharpness of `b < a` in `subscale_sigma_valuation_le_one_of_abc`: `σ₁(313²) = 3 · 181²` with
   `181 < 313`;
3. Necessity of the threshold `M > 0` even strictly sub-scale: `σ₁(3⁴) = 11²` with `3 < 11`. -/
theorem descartes_and_subscale_kcolor_m1_antispoof_filter :
    (descartesSpoofNat = 198585576189 ∧
      nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
      Nat.Prime 127 ∧ 127 ∣ σ 1 (19 ^ 2) ∧ 61 < 127 ∧
      ¬ Nat.Perfect 198585576189) ∧
    (Nat.Prime 313 ∧ Nat.Prime 181 ∧ 181 < 313 ∧
      σ 1 (313 ^ 2) = 3 * 181 ^ 2 ∧ 181 ^ 2 ∣ σ 1 (313 ^ 2)) ∧
    (Nat.Prime 3 ∧ Nat.Prime 11 ∧ 3 < 11 ∧
      σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 ^ 2 ∣ σ 1 (3 ^ 4)) := by
  have hd := descartesSpoof_joint_radical_critical_anti_spoof
  have hlc := leaking_cascade_top_shell_antispoof_filter
  have hp3 : Nat.Prime 3 := by decide
  have hσ3 : σ 1 (3 ^ 4) = 11 ^ 2 := by
    rw [sigma_one_prime_pow hp3]; norm_num [Finset.sum_range_succ]
  refine ⟨⟨hd.1, hd.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2, hlc.1.2.2.2.1⟩,
    ⟨hlc.2.2.2.1, hlc.2.2.2.2.1, by decide, hlc.2.2.2.2.2.2.1, hlc.2.2.2.2.2.2.2⟩,
    ⟨hp3, by norm_num, by decide, hσ3, by rw [hσ3]⟩⟩

end Strategy.Proofs
