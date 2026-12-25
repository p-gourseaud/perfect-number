module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.LockCJointRadical
import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blown-Up Hirzebruch Surface Log-Hyperbolicity & Truncated Vojta Closure (`Lock C` & `4/13`)

1. **Block 1 (Unconditional Picard Lattice)**: `(𝔽̃_{2e₀}, D̃_red)` intersection pairing,
   `K + D̃_red = π*E₀ + 4e₀ π*F - ∑ E_j`, `(K + D̃_red)² = 4e₀ > 0`, `C · (K + D̃_red) ≥ C.b`,
   and strict log-hyperbolicity `2g - 2 + (2 + 2e₀) ≥ 2e₀`.
2. **Block 2 (Master Uniform-in-`g` Inequality)**: `q₀^(2e₀ - 2 - 2ε) * g ≤ (8 C²) * rad(g)² * P.s`.
3. **Block 3 (Unified `q₀ ∤ P.s` / `q₀ ∣ P.s` Collapse & Lock C Closure)**: closes Structural Wall #2
   (`k = 3, e₀ = 3`) and general `k ≥ 3, 3 ≤ e₀ ≤ E₀` for all `g ≥ 1` and all orderings of `q i₀`.
4. **Block 4 (Wall 3 — `4/13` Micro-Poche → `2/7 + ε`, Zero `Poly = 0`)**: global `P₁(n) ≤ C * n^(4/13 + δ)`.
5. **Block 5 (Anti-Spoof Certificate)**: Descartes, Voight, and self-intersections `8, 12`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Unconditional Picard Intersection Lattice & Log-Hyperbolicity -/

/-- **Blown-up Hirzebruch divisor** `a * π*E₀ + b * π*F - ∑ m_j * E_j` in `Pic(𝔽̃_{2e₀})`. -/
structure BlownUpHirzebruchDivisor (e₀ : ℕ) where
  a : ℤ
  b : ℤ
  m : Fin (2 * e₀) → ℤ

/-- Explicit addition of divisor classes in `Pic(𝔽̃_{2e₀})`. -/
@[expose] def addDivisor (e₀ : ℕ) (D₁ D₂ : BlownUpHirzebruchDivisor e₀) :
    BlownUpHirzebruchDivisor e₀ := ⟨D₁.a + D₂.a, D₁.b + D₂.b, fun j ↦ D₁.m j + D₂.m j⟩

/-- Intersection pairing on `Pic(𝔽̃_{2e₀})` (`E₀² = -2e₀`, `E₀·F = 1`, `F² = 0`, `E_j² = -1`). -/
@[expose] def hirzebruchInter (e₀ : ℕ) (D₁ D₂ : BlownUpHirzebruchDivisor e₀) : ℤ :=
  -(2 * e₀ : ℤ) * D₁.a * D₂.a + D₁.a * D₂.b + D₁.b * D₂.a - ∑ j : Fin (2 * e₀), D₁.m j * D₂.m j

/-- Canonical divisor class `K_{𝔽̃_{2e₀}}`, reduced SNC boundary `D̃_red`, and `K + D̃_red`. -/
@[expose] def canonicalClass (e₀ : ℕ) : BlownUpHirzebruchDivisor e₀ :=
  ⟨-2, -(2 * (e₀ : ℤ) + 2), fun _ ↦ -1⟩

@[expose] def sncBoundaryClass (e₀ : ℕ) : BlownUpHirzebruchDivisor e₀ :=
  ⟨3, 6 * (e₀ : ℤ) + 2, fun _ ↦ 2⟩

@[expose] def logCanonicalClass (e₀ : ℕ) : BlownUpHirzebruchDivisor e₀ :=
  ⟨1, 4 * (e₀ : ℤ), fun _ ↦ 1⟩

theorem canonical_add_sncBoundary_eq_logCanonical (e₀ : ℕ) :
    addDivisor e₀ (canonicalClass e₀) (sncBoundaryClass e₀) = logCanonicalClass e₀ := by
  unfold addDivisor canonicalClass sncBoundaryClass logCanonicalClass; congr 1; ring

theorem logCanonical_self_intersection (e₀ : ℕ) :
    hirzebruchInter e₀ (logCanonicalClass e₀) (logCanonicalClass e₀) = 4 * (e₀ : ℤ) := by
  unfold hirzebruchInter logCanonicalClass
  simp only [one_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem logCanonical_self_intersection_pos {e₀ : ℕ} (he₀ : 1 ≤ e₀) :
    0 < hirzebruchInter e₀ (logCanonicalClass e₀) (logCanonicalClass e₀) := by
  rw [logCanonical_self_intersection]; omega

theorem logCanonical_curve_intersection_ge (e₀ : ℕ) (C : BlownUpHirzebruchDivisor e₀)
    (_ha : 0 ≤ C.a) (_hb : 0 ≤ C.b)
    (hm : ∑ j : Fin (2 * e₀), C.m j ≤ 2 * (e₀ : ℤ) * C.a) :
    C.b ≤ hirzebruchInter e₀ C (logCanonicalClass e₀) := by
  unfold hirzebruchInter logCanonicalClass; simp only [mul_one]; linarith

theorem horizontal_curve_strict_log_hyperbolicity (e₀ g : ℕ) :
    2 * (e₀ : ℤ) ≤ 2 * (g : ℤ) - 2 + (2 + 2 * (e₀ : ℤ)) ∧
    (1 ≤ e₀ → 0 < 2 * (g : ℤ) - 2 + (2 + 2 * (e₀ : ℤ))) := by
  constructor <;> omega

/-! ### Private Arithmetic & Real-Power Helpers -/

private theorem m_pos_hv {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_hv {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem p_add_one_eq_hv {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h1 := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h1

private theorem radical_dvd_self_hv {m : ℕ} (hm : m ≠ 0) : radical m ∣ m := by
  unfold radical
  calc ∏ p ∈ m.primeFactors, p = ∏ p ∈ m.primeFactors, p ^ 1 := by simp only [pow_one]
    _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p := Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
        pow_dvd_pow p (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
    _ = m := Nat.prod_factorization_pow_eq_self hm

private theorem squarefree_eq_radical_hv {m : ℕ} (hm : 0 < m) (hsq : Squarefree m) :
    m = radical m := by
  refine Nat.dvd_antisymm ?_ (radical_dvd_self_hv hm.ne')
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ ?_
  have hfac : m.factorization r ≤ 1 := by
    by_contra hgt
    exact (Nat.prime_of_mem_primeFactors hr).not_isUnit (hsq r (by
      rw [← sq]; exact dvd_trans (pow_dvd_pow r (by omega)) (Nat.ordProj_dvd m r)))
  simpa only [pow_one] using pow_dvd_pow r hfac

private theorem radical_le_of_prime_dvd_hv {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M :=
  Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩)
    (radical_dvd_self_hv hM.ne'))

private theorem sigma_prime_pow_pos_hv {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) :=
  sigma_one_prime_pow hq a ▸
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos a)⟩

private theorem sigma_prime_pow_ge_pow_hv {q : ℕ} (hq : q.Prime) (a : ℕ) : q ^ a ≤ σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]; exact Nat.le_add_left _ _

private theorem sigma_prime_pow_lt_two_mul_hv {q : ℕ} (hq : q.Prime) (a : ℕ) :
    σ 1 (q ^ a) < 2 * q ^ a := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq a; have hq2 := hq.two_le
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (
    calc (q - 1) * σ 1 (q ^ a) < q ^ (a + 1) := by omega
      _ = q * q ^ a := pow_succ' q a
      _ ≤ ((q - 1) * 2) * q ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ a) := by ring)

private theorem sigma_prime_pow_dvd_sigma_m_sq_hv {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hfact : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hdvd : q ^ (2 * P.m.factorization q) ∣ P.m ^ 2 := hfact ▸ Nat.ordProj_dvd (P.m ^ 2) q
  have hcop : Nat.Coprime (q ^ (2 * P.m.factorization q))
      ((P.m ^ 2) / q ^ (2 * P.m.factorization q)) :=
    hfact ▸ (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hq)
      (pow_ne_zero 2 (m_pos_hv P).ne')).pow_left ((P.m ^ 2).factorization q)
  have hσ_eq : P.p ^ P.α * P.index = σ 1 (P.m ^ 2) := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; rw [P.hsigma_m]; ring
  rw [hσ_eq, ← Nat.mul_div_cancel' hdvd,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact dvd_mul_right _ _

private theorem prime_mem_m_of_mem_index_hv {n : ℕ} (P : OddPerfectParams n) {q : ℕ}
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  exact Nat.mem_primeFactors.mpr ⟨hqp, hqp.dvd_of_dvd_pow (n := 2) (dvd_trans
    (Nat.dvd_of_mem_primeFactors hq)
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩),
    (m_pos_hv P).ne'⟩

private theorem not_two_dvd_s_of_alpha_one_hv {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    ¬ (2 ∣ P.s) := fun ⟨t, ht⟩ ↦ by
  have h4 : P.p + 1 = 4 * (t * P.v ^ 2) := by rw [p_add_one_eq_hv P hα, ht]; ring
  have := P.hp4; omega

private theorem rpow_master_sq_hv {e₀ : ℕ} {ε C q g rg rp s : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hg : 0 < g)
    (h1 : q ^ ((2 * e₀ : ℝ) - 1 - ε) ≤ C * rg * rp)
    (h2 : g * rp ^ 2 ≤ 8 * s * q ^ (2 * e₀)) :
    q ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * g ≤ (8 * C ^ 2) * rg ^ 2 * s := by
  have hq_sq : (q ^ ((2 * e₀ : ℝ) - 1 - ε)) ^ 2 =
      q ^ (2 * e₀) * q ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) := by
    rw [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq.le,
      ← Real.rpow_natCast q (2 * e₀), ← Real.rpow_add hq]; congr 1; push_cast; ring
  exact le_of_mul_le_mul_left (
    calc q ^ (2 * e₀) * (q ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * g)
          = (q ^ ((2 * e₀ : ℝ) - 1 - ε)) ^ 2 * g := by rw [hq_sq]; ring
      _ ≤ (C * rg * rp) ^ 2 * g :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) h1 2) hg.le
      _ = C ^ 2 * rg ^ 2 * (g * rp ^ 2) := by ring
      _ ≤ C ^ 2 * rg ^ 2 * (8 * s * q ^ (2 * e₀)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = q ^ (2 * e₀) * ((8 * C ^ 2) * rg ^ 2 * s) := by ring) (pow_pos hq (2 * e₀))

private theorem rpow_lock_c_subcase_hv {K q B : ℝ} (hK1 : 1 ≤ K) (hq1 : 1 ≤ q) (hB : 0 < B)
    (hB_lt : B < q ^ ((13 : ℝ) / 12)) (hq72 : q ^ ((7 : ℝ) / 2) ≤ K * B ^ 3) :
    q ≤ K ^ 4 ∧ B ≤ K ^ 8 := by
  have hq : 0 < q := by linarith
  have hB3 : B ^ 3 ≤ q ^ ((13 : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ hB.le hB_lt.le 3
    rw [← Real.rpow_natCast (q ^ _) 3, ← Real.rpow_mul hq.le] at h1
    rwa [show (13 : ℝ) / 12 * (3 : ℕ) = 13 / 4 by push_cast; ring] at h1
  have hq14 : q ^ ((1 : ℝ) / 4) ≤ K := le_of_mul_le_mul_right
    ((show q ^ ((7 : ℝ) / 2) = q ^ ((1 : ℝ) / 4) * q ^ ((13 : ℝ) / 4) by
        rw [← Real.rpow_add hq]; congr 1; norm_num) ▸
      hq72.trans (mul_le_mul_of_nonneg_left hB3 (by linarith))) (Real.rpow_pos_of_pos hq _)
  have hq4 : q ≤ K ^ 4 := by
    have h4 := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) hq14 4
    rw [← Real.rpow_natCast (q ^ _) 4, ← Real.rpow_mul hq.le] at h4
    rwa [show (1 : ℝ) / 4 * (4 : ℕ) = 1 by push_cast; ring, Real.rpow_one] at h4
  exact ⟨hq4, (hB_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (13 : ℝ) / 12 ≤ (2 : ℕ)))).trans
    (by rw [Real.rpow_natCast]; exact (pow_le_pow_left₀ hq.le hq4 2).trans (by ring_nf; exact le_rfl))⟩

private theorem rpow_two_sevenths_algebra_hv {C₀ ε q₀ g p m n : ℝ}
    (hC₀ : 0 < C₀) (hε : 0 < ε) (hq₀ : 0 < q₀) (hg1 : 1 ≤ g) (hp : 0 < p) (hn : 0 < n)
    (hn_eq : n = p * m ^ 2) (hq4_le_gp : q₀ ^ 4 ≤ g * p) (hgp_le : g * p ≤ 2 * q₀ ^ 4)
    (hq4_le_n : q₀ ^ 4 ≤ n) (hstep1 : q₀ ^ (5 - 7 * ε) ≤ (2 * C₀) * g * m) :
    p ≤ (2048 * C₀ ^ 4) ^ ((1 : ℝ) / 7) * n ^ ((2 : ℝ) / 7 + ε) := by
  have hg : 0 < g := by linarith
  have hstep2 : q₀ ^ (14 - 14 * ε) ≤ (4 * C₀ ^ 2) * g ^ 3 * n :=
    calc q₀ ^ (14 - 14 * ε) = q₀ ^ 4 * (q₀ ^ (5 - 7 * ε)) ^ 2 := by
          rw [← Real.rpow_natCast (q₀ ^ _) 2, ← Real.rpow_mul hq₀.le,
            ← Real.rpow_natCast q₀ 4, ← Real.rpow_add hq₀]; congr 1; push_cast; ring
      _ ≤ (g * p) * ((2 * C₀ * g * m) ^ 2) := mul_le_mul hq4_le_gp
          (pow_le_pow_left₀ (Real.rpow_nonneg hq₀.le _) hstep1 2) (sq_nonneg _) (by positivity)
      _ = (4 * C₀ ^ 2) * g ^ 3 * n := by rw [hn_eq]; ring
  have hstep3 : q₀ ^ 28 ≤ (16 * C₀ ^ 4) * g ^ 6 * n ^ (2 + 7 * ε) := by
    have hq28e : q₀ ^ (28 * ε) ≤ n ^ (7 * ε) := by
      have h := Real.rpow_le_rpow (by positivity) hq4_le_n (by linarith : (0 : ℝ) ≤ 7 * ε)
      rw [← Real.rpow_natCast q₀ 4, ← Real.rpow_mul hq₀.le] at h
      rwa [show ((4 : ℕ) : ℝ) * (7 * ε) = 28 * ε by push_cast; ring] at h
    calc q₀ ^ 28 = (q₀ ^ (14 - 14 * ε)) ^ 2 * q₀ ^ (28 * ε) := by
          rw [← Real.rpow_natCast (q₀ ^ _) 2, ← Real.rpow_mul hq₀.le,
            ← Real.rpow_add hq₀, ← Real.rpow_natCast q₀ 28]; congr 1; push_cast; ring
      _ ≤ ((4 * C₀ ^ 2) * g ^ 3 * n) ^ 2 * n ^ (7 * ε) := mul_le_mul
          (pow_le_pow_left₀ (Real.rpow_nonneg hq₀.le _) hstep2 2) hq28e
          (Real.rpow_nonneg hq₀.le _) (by positivity)
      _ = (16 * C₀ ^ 4) * g ^ 6 * n ^ (2 + 7 * ε) := by rw [Real.rpow_add hn, Real.rpow_two]; ring
  have hp7 : p ^ 7 ≤ (2048 * C₀ ^ 4) * n ^ (2 + 7 * ε) :=
    (le_mul_of_one_le_left (pow_nonneg hp.le 7) hg1).trans (le_of_mul_le_mul_left (
      calc g ^ 6 * (g * p ^ 7) = (g * p) ^ 7 := by ring
        _ ≤ (2 * q₀ ^ 4) ^ 7 := pow_le_pow_left₀ (by positivity) hgp_le 7
        _ = 128 * q₀ ^ 28 := by ring
        _ ≤ 128 * ((16 * C₀ ^ 4) * g ^ 6 * n ^ (2 + 7 * ε)) :=
            mul_le_mul_of_nonneg_left hstep3 (by norm_num)
        _ = g ^ 6 * ((2048 * C₀ ^ 4) * n ^ (2 + 7 * ε)) := by ring) (pow_pos hg 6))
  have hroot := Real.rpow_le_rpow (pow_nonneg hp.le 7) hp7 (by norm_num : (0 : ℝ) ≤ 1 / 7)
  rw [← Real.rpow_natCast p 7, ← Real.rpow_mul hp.le,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le] at hroot
  rwa [show ((7 : ℕ) : ℝ) * ((1 : ℝ) / 7) = 1 by push_cast; ring, Real.rpow_one,
    show (2 + 7 * ε) * ((1 : ℝ) / 7) = (2 : ℝ) / 7 + ε by ring] at hroot

/-! ### Block 2 — Master Uniform-in-`g` Inequality under `TruncatedVojtaSigmaSurfaceStmt` -/

private theorem hirzebruch_vojta_opn_master_ineq_of_bound {n : ℕ} (P : OddPerfectParams n)
    (hα : P.α = 1) {q₀ e₀ : ℕ} (hq₀ : q₀.Prime) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * e₀)))
    {ε C : ℝ} (hC : 0 < C)
    (hbound : ∀ x g : ℕ, 2 ≤ x → 1 ≤ g → g ∣ (∑ j ∈ Finset.range (2 * e₀ + 1), x ^ j) →
      (x : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤
        C * (radical g : ℝ) *
          (radical ((∑ j ∈ Finset.range (2 * e₀ + 1), x ^ j) / g + 1) : ℝ)) :
    let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
    (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤ C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) ∧
    (radical (P.p + 1) : ℝ) ^ 2 ≤ 8 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀) / (g : ℝ) ∧
    (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * (g : ℝ) ≤
      (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := by
  intro g
  have hσ_sum := sigma_one_prime_pow hq₀ (2 * e₀)
  have hgp : g * P.p = σ 1 (q₀ ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have hg_pos_nat : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul] at hgp; exact (sigma_prime_pow_pos_hv hq₀ (2 * e₀)).ne' hgp.symm
  have h1 : (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤
      C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) := by
    have hb := hbound q₀ g hq₀.two_le hg_pos_nat ⟨P.p, by rw [← hσ_sum, hgp]⟩
    rwa [show (∑ j ∈ Finset.range (2 * e₀ + 1), q₀ ^ j) / g = P.p by
      rw [← hσ_sum, ← hgp, Nat.mul_div_right P.p hg_pos_nat]] at hb
  have hp1_eq := p_add_one_eq_hv P hα
  have hrad_p1_le : radical (P.p + 1) ≤ 2 * P.s * P.v :=
    radical_le_of_prime_dvd_hv (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
      fun r hr hrdvd ↦ by
        rw [hp1_eq] at hrdvd
        rcases hr.dvd_mul.mp hrdvd with h2s | hv2
        · exact dvd_mul_of_dvd_left h2s P.v
        · exact dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (2 * P.s)
  have hrad_sq_nat : g * (radical (P.p + 1)) ^ 2 ≤ 8 * P.s * q₀ ^ (2 * e₀) :=
    calc g * (radical (P.p + 1)) ^ 2 ≤ g * (2 * P.s * P.v) ^ 2 :=
          Nat.mul_le_mul_left g (Nat.pow_le_pow_left hrad_p1_le 2)
      _ = 2 * P.s * (g * (P.p + 1)) := by rw [hp1_eq]; ring
      _ ≤ 2 * P.s * (g * (2 * P.p)) :=
          Nat.mul_le_mul_left (2 * P.s) (Nat.mul_le_mul_left g (by have := P.hp_prime.two_le; omega))
      _ = 4 * P.s * σ 1 (q₀ ^ (2 * e₀)) := by rw [← hgp]; ring
      _ ≤ 4 * P.s * (2 * q₀ ^ (2 * e₀)) :=
          Nat.mul_le_mul_left (4 * P.s) (sigma_prime_pow_lt_two_mul_hv hq₀ (2 * e₀)).le
      _ = 8 * P.s * q₀ ^ (2 * e₀) := by ring
  have hrad_sq_real : (g : ℝ) * (radical (P.p + 1) : ℝ) ^ 2 ≤
      8 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀) := by exact_mod_cast hrad_sq_nat
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_nat
  exact ⟨h1, by rw [le_div_iff₀ hg_pos, mul_comm]; exact hrad_sq_real,
    rpow_master_sq_hv hC (by exact_mod_cast hq₀.pos) hg_pos h1 hrad_sq_real⟩

/-- **Master Uniform-in-`g` OPN Inequality on `(𝔽̃_{2e₀}, D̃_red)`**. -/
theorem hirzebruch_vojta_opn_master_ineq (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e₀ : ℕ) (he₀ : 2 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
        P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
        let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
        (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤ C * (radical g : ℝ) * (radical (P.p + 1) : ℝ) ∧
        (radical (P.p + 1) : ℝ) ^ 2 ≤ 8 * (P.s : ℝ) * (q₀ : ℝ) ^ (2 * e₀) / (g : ℝ) ∧
        (q₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * (g : ℝ) ≤
          (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hTV e₀ he₀ ε hε
  exact ⟨C, hC, fun _ P _ hα hq₀_m _ hp_dvd ↦
    hirzebruch_vojta_opn_master_ineq_of_bound P hα
      (Nat.prime_of_mem_primeFactors hq₀_m) hp_dvd hC hbound⟩

/-! ### Block 3 — Unified `q₀ ∤ P.s` & `q₀ ∣ P.s` Collapse + Structural Wall #2 & `e₀ ≥ 3` Closure -/

/-- **Congruence Lower Bound on `g` when `q₀ ∣ P.s`**: `q₀ ∣ P.p + 1 ∧ q₀ ∣ g + 1 ∧ 2 q₀ ≤ 3 g`. -/
theorem q0_dvd_g_add_one_and_two_mul_le_three_mul_g {n : ℕ} (P : OddPerfectParams n)
    (hα : P.α = 1) {q₀ e₀ : ℕ} (hq₀ : q₀.Prime) (hq₀_s : q₀ ∣ P.s)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * e₀))) :
    let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
    q₀ ∣ P.p + 1 ∧ q₀ ∣ g + 1 ∧ q₀ - 1 ≤ g ∧ 2 * q₀ ≤ 3 * g := by
  intro g
  have hq₀_p1 : q₀ ∣ P.p + 1 := p_add_one_eq_hv P hα ▸
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq₀_s 2) (P.v ^ 2)
  have hM : σ 1 (q₀ ^ (2 * e₀)) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + 1 := by
    rw [sigma_one_prime_pow hq₀ (2 * e₀), Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
  have hgp1 : g * (P.p + 1) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
    calc g * (P.p + 1) = g * P.p + g := by ring
      _ = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
          rw [Nat.div_mul_cancel hp_dvd, hM]; ring
  have hq₀_g1 : q₀ ∣ g + 1 :=
    (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp (hgp1 ▸ dvd_mul_of_dvd_right hq₀_p1 g)
  have hle : q₀ - 1 ≤ g := Nat.sub_le_iff_le_add.mpr (Nat.le_of_dvd (Nat.succ_pos g) hq₀_g1)
  have hq₀_ge3 : 3 ≤ q₀ := by
    have hne2 : q₀ ≠ 2 := fun h2 ↦ not_two_dvd_s_of_alpha_one_hv P hα (h2 ▸ hq₀_s)
    have := hq₀.two_le; omega
  exact ⟨hq₀_p1, hq₀_g1, hle, (by omega : 2 * q₀ ≤ 3 * (q₀ - 1)).trans (Nat.mul_le_mul_left 3 hle)⟩

private theorem hirzebruch_vojta_q0_le_B_three_fourths_of_bound {k n : ℕ}
    (P : OddPerfectParams n) (hα : P.α = 1) (q : Fin k → ℕ) (i₀ : Fin k)
    (hq_img : Finset.image q Finset.univ = P.index.primeFactors)
    {e₀ : ℕ} (he₀ : P.m.factorization (q i₀) = e₀) (hp_dvd : P.p ∣ σ 1 ((q i₀) ^ (2 * e₀)))
    {ε C : ℝ} (hC : 0 < C)
    (hbound : ∀ x g : ℕ, 2 ≤ x → 1 ≤ g → g ∣ (∑ j ∈ Finset.range (2 * e₀ + 1), x ^ j) →
      (x : ℝ) ^ ((2 * e₀ : ℝ) - 1 - ε) ≤
        C * (radical g : ℝ) *
          (radical ((∑ j ∈ Finset.range (2 * e₀ + 1), x ^ j) / g + 1) : ℝ)) :
    let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
    let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
    (q i₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) ≤ (12 * C ^ 2) * (B : ℝ) ^ 3 := by
  intro e B
  have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦
    hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
  have hB_pos_nat : 0 < B := Finset.prod_pos fun j _ ↦ pow_pos (hq_prime j).pos _
  have hprime_dvd_B : ∀ r, r.Prime → r ∣ P.index → r ≠ q i₀ → r ∣ B := fun r hr hrdvd hrne ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp
      (hq_img.symm ▸ Nat.mem_primeFactors.mpr ⟨hr, hrdvd, (index_pos_hv P).ne'⟩)
    refine dvd_trans (Finset.dvd_prod_of_mem q
      (Finset.mem_erase.mpr ⟨fun h ↦ hrne (congrArg q h), Finset.mem_univ j⟩))
      (Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦ ?_)
    have hm := prime_mem_m_of_mem_index_hv P (hq_mem l)
    have hne : e l ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    simpa only [pow_one] using pow_dvd_pow (q l) (by omega : 1 ≤ 2 * e l - 1)
  let g := σ 1 ((q i₀) ^ (2 * e₀)) / P.p
  have hmaster :=
    (hirzebruch_vojta_opn_master_ineq_of_bound P hα (hq_prime i₀) hp_dvd hC hbound).2.2
  have hgp : g * P.p = σ 1 ((q i₀) ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have hg_pos_nat : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul] at hgp; exact (sigma_prime_pow_pos_hv (hq_prime i₀) (2 * e₀)).ne' hgp.symm
  have hg_dvd_idx : g ∣ P.index := by
    have hσ_dvd := sigma_prime_pow_dvd_sigma_m_sq_hv P (prime_mem_m_of_mem_index_hv P (hq_mem i₀))
    rw [he₀, hα, pow_one, ← hgp] at hσ_dvd
    rcases hσ_dvd with ⟨t, ht⟩; exact ⟨t, Nat.mul_left_cancel P.hp_prime.pos (by linarith)⟩
  have hq0_ndvd_g : ¬ (q i₀ ∣ g) := fun hd ↦ (hq_prime i₀).not_dvd_one
    ((coprime_prime_sigma_one_prime_pow (hq_prime i₀) (2 * e₀)).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (hgp ▸ dvd_mul_of_dvd_left hd P.p))
  have hrad_g_real : (radical g : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast radical_le_of_prime_dvd_hv hB_pos_nat fun r hr hrdvd ↦
      hprime_dvd_B r hr (dvd_trans hrdvd hg_dvd_idx) (fun h ↦ hq0_ndvd_g (h ▸ hrdvd))
  have h2s_le : 2 * P.s ≤ 3 * g * B := by
    by_cases hq0_s : q i₀ ∣ P.s
    · have hcong := (q0_dvd_g_add_one_and_two_mul_le_three_mul_g P hα (hq_prime i₀) hq0_s hp_dvd).2.2.2
      have hsq_le : P.s / q i₀ ≤ B := by
        have hndvd : ¬ (q i₀ ∣ P.s / q i₀) := fun hd ↦ (hq_prime i₀).not_isUnit
          (P.hs_squarefree (q i₀) (by rw [← Nat.mul_div_cancel' hq0_s]; exact mul_dvd_mul_left _ hd))
        rw [squarefree_eq_radical_hv (Nat.div_pos (Nat.le_of_dvd P.hs_pos hq0_s) (hq_prime i₀).pos)
          (P.hs_squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hq0_s))]
        exact radical_le_of_prime_dvd_hv hB_pos_nat fun r hr hrdvd ↦
          hprime_dvd_B r hr (dvd_trans hrdvd (dvd_trans (Nat.div_dvd_of_dvd hq0_s)
            (dvd_mul_right P.s (P.u ^ 2)))) (fun h ↦ hndvd (h ▸ hrdvd))
      calc 2 * P.s = 2 * q i₀ * (P.s / q i₀) := by rw [mul_assoc, Nat.mul_div_cancel' hq0_s]
        _ ≤ (3 * g) * B := Nat.mul_le_mul hcong hsq_le
    · have hs_le : P.s ≤ B := by
        rw [squarefree_eq_radical_hv P.hs_pos P.hs_squarefree]
        exact radical_le_of_prime_dvd_hv hB_pos_nat fun r hr hrdvd ↦
          hprime_dvd_B r hr (dvd_trans hrdvd (dvd_mul_right P.s (P.u ^ 2))) (fun h ↦ hq0_s (h ▸ hrdvd))
      calc 2 * P.s ≤ 3 * 1 * B := by omega
        _ ≤ 3 * g * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 3 hg_pos_nat)
  have hs_unif : (P.s : ℝ) ≤ (3 / 2 : ℝ) * (g : ℝ) * (B : ℝ) := by
    have hc : (2 : ℝ) * (P.s : ℝ) ≤ 3 * (g : ℝ) * (B : ℝ) := by exact_mod_cast h2s_le
    linarith
  exact le_of_mul_le_mul_right (
    calc (q i₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) * (g : ℝ)
          ≤ (8 * C ^ 2) * (radical g : ℝ) ^ 2 * (P.s : ℝ) := hmaster
      _ ≤ (8 * C ^ 2) * (B : ℝ) ^ 2 * ((3 / 2 : ℝ) * (g : ℝ) * (B : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_g_real 2) (by positivity))
            hs_unif (Nat.cast_nonneg _) (by positivity)
      _ = ((12 * C ^ 2) * (B : ℝ) ^ 3) * (g : ℝ) := by ring) (by exact_mod_cast hg_pos_nat)

/-- **Unified `q₀ ∤ P.s` & `q₀ ∣ P.s` Collapse**:
for every `e₀ ≥ 3`, `ε > 0`, gives `C > 0` such that `(q i₀ : ℝ) ^ (2e₀ - 2 - 2ε) ≤ (12 C²) * B³`. -/
theorem hirzebruch_vojta_q0_le_B_three_fourths (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (e₀ : ℕ) (he₀ : 3 ≤ e₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (_hk : 3 ≤ k) (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        e i₀ = e₀ → P.p ∣ σ 1 ((q i₀) ^ (2 * e₀)) →
        (q i₀ : ℝ) ^ ((2 * e₀ : ℝ) - 2 - 2 * ε) ≤ (12 * C ^ 2) * (B : ℝ) ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := hTV e₀ (by omega) ε hε
  exact ⟨C, hC, fun _ _ _ P q i₀ hα _ hq_img he₀_eq hp_dvd ↦
    hirzebruch_vojta_q0_le_B_three_fourths_of_bound P hα q i₀ hq_img he₀_eq hp_dvd hC hbound⟩

private theorem truncated_vojta_uniform_up_to (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (E₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, 2 ≤ e → e ≤ E₀ →
      ∀ x g : ℕ, 2 ≤ x → 1 ≤ g → g ∣ (∑ j ∈ Finset.range (2 * e + 1), x ^ j) →
        (x : ℝ) ^ ((2 * e : ℝ) - 1 - ε) ≤
          C * (radical g : ℝ) *
            (radical ((∑ j ∈ Finset.range (2 * e + 1), x ^ j) / g + 1) : ℝ) := by
  induction E₀ with
  | zero => exact ⟨1, le_rfl, fun _ he hle ↦ by omega⟩
  | succ E₀ ih =>
    obtain ⟨C₁, hC₁, hbd₁⟩ := ih
    by_cases h2 : 2 ≤ E₀ + 1
    · obtain ⟨C₂, _, hbd₂⟩ := hTV (E₀ + 1) h2 ε hε
      refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun e he hle x g hx hg hdvd ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact (hbd₂ x g hx hg hdvd).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      · exact (hbd₁ e he (by omega) x g hx hg hdvd).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    · exact ⟨C₁, hC₁, fun _ he hle ↦ by omega⟩

/-- **100% Closure of General `e₀ ≥ 3` Lock C for ALL `k ≥ 3`, ALL `g ≥ 1`, ALL orderings of `q i₀`**. -/
theorem lock_c_hirzebruch_vojta_closes_e0_ge_three_all_k
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (hJ : JointRadicalBoundStmt)
    (k E₀ : ℕ) (_hk : 3 ≤ k) (_hE₀ : 3 ≤ E₀) :
    ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
        P.α = 1 → Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        3 ≤ e i₀ → e i₀ ≤ E₀ → P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧
          (P.p : ℝ) ≤ 2 * M ^ (2 * E₀) := by
  obtain ⟨C, hC1, hTV_unif⟩ := truncated_vojta_uniform_up_to hTV E₀ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨Poly, M₁, hPoly_ne, hM₁, hJRB⟩ :=
    lock_c_d_joint_radical_bounded_of_excess hJ k E₀ (by norm_num : (0 : ℝ) < 1 / 12)
  let K : ℝ := 12 * C ^ 2
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
  let M : ℝ := max M₁ (K ^ 8)
  have hM₁_le : M₁ ≤ M := le_max_left _ _; have hK8_le : K ^ 8 ≤ M := le_max_right _ _
  refine ⟨Poly, M, hPoly_ne, le_trans hM₁ hM₁_le,
    fun n P q i₀ hα hq_inj hq_img he3 heE hp_dvd hne ↦ ?_⟩
  let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
  let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
  by_cases hexcess : (q i₀ : ℝ) ^ (1 + (1 : ℝ) / 12) ≤ (B : ℝ)
  · obtain ⟨hB, hq0, hrad, hp⟩ := hJRB n P q i₀ hq_inj hq_img hp_dvd heE hexcess hne
    exact ⟨hB.trans hM₁_le, hq0.trans hM₁_le,
      hrad.trans (pow_le_pow_left₀ (by linarith) hM₁_le 2),
      hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hM₁_le (2 * E₀)) (by norm_num))⟩
  · have hq_mem : ∀ i, q i ∈ P.index.primeFactors := fun i ↦
      hq_img ▸ Finset.mem_image_of_mem q (Finset.mem_univ i)
    have hq_prime : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (hq_mem i)
    have hq0_ge1 : (1 : ℝ) ≤ (q i₀ : ℝ) := by exact_mod_cast (hq_prime i₀).one_le
    have hB_pos : (0 : ℝ) < (B : ℝ) := by
      exact_mod_cast Finset.prod_pos (s := Finset.univ.erase i₀) fun j _ ↦
        pow_pos (hq_prime j).pos _
    have hq72 : (q i₀ : ℝ) ^ ((7 : ℝ) / 2) ≤ K * (B : ℝ) ^ 3 := by
      have he3' : 3 ≤ e i₀ := he3; have heE' : e i₀ ≤ E₀ := heE
      have h3r : (3 : ℝ) ≤ (e i₀ : ℝ) := by exact_mod_cast he3'
      exact (Real.rpow_le_rpow_of_exponent_le hq0_ge1 (by linarith)).trans
        (hirzebruch_vojta_q0_le_B_three_fourths_of_bound P hα q i₀ hq_img
          rfl hp_dvd (by linarith : 0 < C) (hTV_unif (e i₀) (by omega) heE'))
    obtain ⟨hq0_le_K4, hB_le_K8⟩ := rpow_lock_c_subcase_hv hK1 hq0_ge1 hB_pos
      (by rwa [show (13 : ℝ) / 12 = 1 + 1 / 12 by norm_num, ← not_le]) hq72
    have hq0_le_M : (q i₀ : ℝ) ≤ M :=
      (hq0_le_K4.trans (pow_le_pow_right₀ hK1 (by decide))).trans hK8_le
    have hB_le_M : (B : ℝ) ≤ M := hB_le_K8.trans hK8_le
    have hrad_nat : radical P.index ≤ q i₀ * B := by
      have hrad_eq : radical P.index = ∏ i : Fin k, q i := by
        unfold radical; rw [← hq_img, Finset.prod_image (fun _ _ _ _ hab ↦ hq_inj hab)]
      rw [hrad_eq, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)]
      refine Nat.mul_le_mul_left (q i₀) (Finset.prod_le_prod fun j _ ↦ ?_)
      have hm := prime_mem_m_of_mem_index_hv P (hq_mem j)
      have hne' : e j ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      simpa only [pow_one] using Nat.pow_le_pow_right (hq_prime j).pos (by omega : 1 ≤ 2 * e j - 1)
    have hp_nat : P.p ≤ 2 * (q i₀) ^ (2 * E₀) := by
      have heE' : e i₀ ≤ E₀ := heE
      exact (lt_of_le_of_lt (Nat.le_of_dvd (sigma_prime_pow_pos_hv (hq_prime i₀) _) hp_dvd)
        (sigma_prime_pow_lt_two_mul_hv (hq_prime i₀) (2 * e i₀))).le.trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (hq_prime i₀).pos (by omega)))
    refine ⟨hB_le_M, hq0_le_M, ?_, ?_⟩
    · calc (radical P.index : ℝ) ≤ (q i₀ : ℝ) * (B : ℝ) := by exact_mod_cast hrad_nat
        _ ≤ M * M := mul_le_mul hq0_le_M hB_le_M hB_pos.le (by linarith)
        _ = M ^ 2 := (sq M).symm
    · exact (by exact_mod_cast hp_nat : (P.p : ℝ) ≤ 2 * (q i₀ : ℝ) ^ (2 * E₀)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq0_le_M (2 * E₀)) (by norm_num))

/-- **Structural Wall #2 Closure (`k = 3, e₀ = 3`, all `g ≥ 1`, all orderings of `q i₀`)**. -/
theorem lock_c_structural_wall_2_closed_of_hirzebruch_vojta_and_jrb
    (hTV : TruncatedVojtaSigmaSurfaceStmt) (hJ : JointRadicalBoundStmt) :
    ∃ (Poly : MvPolynomial (Fin 3) ℚ) (M : ℝ), Poly ≠ 0 ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q : Fin 3 → ℕ) (i₀ : Fin 3),
        P.α = 1 → Function.Injective q →
        Finset.image q Finset.univ = P.index.primeFactors →
        let e : Fin 3 → ℕ := fun i ↦ P.m.factorization (q i)
        let B : ℕ := ∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1)
        e i₀ = 3 → P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) →
        MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) Poly ≠ 0 →
        (B : ℝ) ≤ M ∧ (q i₀ : ℝ) ≤ M ∧ (radical P.index : ℝ) ≤ M ^ 2 ∧
          (P.p : ℝ) ≤ 2 * M ^ 6 := by
  obtain ⟨Poly, M, hPoly_ne, hM1, hmain⟩ :=
    lock_c_hirzebruch_vojta_closes_e0_ge_three_all_k hTV hJ 3 3 le_rfl le_rfl
  exact ⟨Poly, M, hPoly_ne, hM1, fun n P q i₀ hα hq_inj hq_img he3 hp_dvd hne ↦
    hmain n P q i₀ hα hq_inj hq_img (by omega) (by omega) hp_dvd hne⟩

/-! ### Block 4 — Wall 3 (`4/13` Micro-Poche → `2/7 + ε`, ZERO `Poly = 0`!) -/

/-- **Unconditional-in-`g` `2/7 + ε` Bound for `e₀ = 2, f = 0`** (works for ALL `g ≥ 1`). -/
theorem hirzebruch_vojta_e0_two_two_sevenths (hTV : TruncatedVojtaSigmaSurfaceStmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
        P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + ε) := by
  obtain ⟨C₀, hC₀, hbound⟩ := hTV 2 (by decide) (7 * ε) (by linarith)
  refine ⟨(2048 * C₀ ^ 4) ^ ((1 : ℝ) / 7), Real.rpow_pos_of_pos (by positivity) _,
    fun n P q₀ hα hq₀_m he2 hp_dvd hndvd ↦ ?_⟩
  have hq₀ := Nat.prime_of_mem_primeFactors hq₀_m
  let g := σ 1 (q₀ ^ 4) / P.p
  have h1 := (hirzebruch_vojta_opn_master_ineq_of_bound P hα hq₀ (e₀ := 2) hp_dvd hC₀ hbound).1
  have hgp : g * P.p = σ 1 (q₀ ^ 4) := Nat.div_mul_cancel hp_dvd
  have hg_pos_nat : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    rw [hg0, zero_mul] at hgp; exact (sigma_prime_pow_pos_hv hq₀ 4).ne' hgp.symm
  have hq02_dvd_m : q₀ ^ 2 ∣ P.m := he2 ▸ Nat.ordProj_dvd P.m q₀
  have hrad_p1_le : radical (P.p + 1) ≤ 2 * (P.m / q₀ ^ 2) := by
    refine radical_le_of_prime_dvd_hv (Nat.mul_pos (by decide)
      (Nat.div_pos (Nat.le_of_dvd (m_pos_hv P) hq02_dvd_m) (pow_pos hq₀.pos 2))) fun r hr hrdvd ↦ ?_
    have hr_ne : r ≠ q₀ := fun h ↦ hndvd (h ▸ hrdvd)
    rw [p_add_one_eq_hv P hα] at hrdvd
    have hrm : r ∣ P.m → r ∣ 2 * (P.m / q₀ ^ 2) := fun hm ↦ by
      rw [← Nat.mul_div_cancel' hq02_dvd_m] at hm
      exact dvd_mul_of_dvd_right
        ((((Nat.coprime_primes hr hq₀).mpr hr_ne).pow_right 2).dvd_of_dvd_mul_left hm) 2
    rcases hr.dvd_mul.mp hrdvd with h2s | hv2
    · rcases hr.dvd_mul.mp h2s with hr2 | hrs
      · exact dvd_mul_of_dvd_left hr2 _
      · exact hrm (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v)
    · exact hrm (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (P.s * P.u))
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
  have hn_eq_nat : n = P.p * P.m ^ 2 := by conv_lhs => rw [P.hn_eq]; rw [hα, pow_one]
  have hstep1 : (q₀ : ℝ) ^ (5 - 7 * ε) ≤ (2 * C₀) * (g : ℝ) * (P.m : ℝ) :=
    calc (q₀ : ℝ) ^ (5 - 7 * ε) = (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ ((2 * (2 : ℕ) : ℝ) - 1 - 7 * ε) := by
          rw [← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_add hq₀_pos]; congr 1; push_cast; ring
      _ ≤ (q₀ : ℝ) ^ 2 * (C₀ * (radical g : ℝ) * (radical (P.p + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (q₀ : ℝ) ^ 2 * (C₀ * (g : ℝ) * (2 * ((P.m / q₀ ^ 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
            (by exact_mod_cast Nat.le_of_dvd hg_pos_nat (radical_dvd_self_hv hg_pos_nat.ne')) hC₀.le)
            (by exact_mod_cast hrad_p1_le) (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (2 * C₀) * (g : ℝ) * ((q₀ : ℝ) ^ 2 * ((P.m / q₀ ^ 2 : ℕ) : ℝ)) := by ring
      _ = (2 * C₀) * (g : ℝ) * (P.m : ℝ) := by
          rw [show (q₀ : ℝ) ^ 2 * ((P.m / q₀ ^ 2 : ℕ) : ℝ) = (P.m : ℝ) by
            exact_mod_cast Nat.mul_div_cancel' hq02_dvd_m]
  have hq4_le_n : q₀ ^ 4 ≤ n := by
    rw [hn_eq_nat]
    calc q₀ ^ 4 = (q₀ ^ 2) ^ 2 := by ring
      _ ≤ P.m ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd (m_pos_hv P) hq02_dvd_m) 2
      _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
  have hn_pos_nat : 0 < n := by rw [hn_eq_nat]; exact Nat.mul_pos P.hp_prime.pos (pow_pos (m_pos_hv P) 2)
  exact rpow_two_sevenths_algebra_hv hC₀ hε hq₀_pos (by exact_mod_cast hg_pos_nat)
    (by exact_mod_cast P.hp_prime.pos) (by exact_mod_cast hn_pos_nat)
    (by exact_mod_cast hn_eq_nat) (by exact_mod_cast (hgp ▸ sigma_prime_pow_ge_pow_hv hq₀ 4))
    (by exact_mod_cast (hgp ▸ (sigma_prime_pow_lt_two_mul_hv hq₀ 4).le))
    (by exact_mod_cast hq4_le_n) hstep1

private theorem sigma_prod_prime_pow_sq_hv (T : Finset ℕ) (f : ℕ → ℕ)
    (hT : ∀ q ∈ T, q.Prime) : σ 1 (∏ q ∈ T, q ^ (2 * f q)) = ∏ q ∈ T, σ 1 (q ^ (2 * f q)) := by
  classical
  induction T using Finset.induction with
  | empty => simp only [Finset.prod_empty, ArithmeticFunction.isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    have hs_p : ∀ q ∈ s, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ (2 * f a)) (∏ q ∈ s, q ^ (2 * f q)) :=
      Nat.Coprime.prod_right fun q hq ↦ (((Nat.coprime_primes (hT a (Finset.mem_insert_self a s))
        (hs_p q hq)).mpr fun h ↦ ha (h ▸ hq)).pow_left _).pow_right _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_p]

private theorem exists_prime_dvd_sigma_of_alpha_one_hv {n : ℕ} (P : OddPerfectParams n)
    (hα : P.α = 1) : ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
  have hm_sq : P.m ^ 2 = ∏ q ∈ P.m.primeFactors, q ^ (2 * P.m.factorization q) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (m_pos_hv P).ne']
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun q _ ↦ by rw [← pow_mul, mul_comm]
  have hσ_prod := hm_sq ▸ sigma_prod_prime_pow_sq_hv P.m.primeFactors (fun q ↦ P.m.factorization q)
    fun _ hq ↦ Nat.prime_of_mem_primeFactors hq
  exact P.hp_prime.prime.exists_mem_finset_dvd (by
    rw [← hσ_prod]; dsimp only [OddPerfectParams.m]; rw [P.hsigma_m, hα, pow_one]
    exact ⟨P.s * P.u ^ 2, by ring⟩)

/-- **GLOBAL ZERO-`Poly` `4/13 + δ` TOP-PRIME BOUND (ZERO RESIDUAL POCKET)**. -/
theorem odd_perfect_largest_prime_four_thirteenths_global_zero_poly_of_hirzebruch_vojta
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hTV : TruncatedVojtaSigmaSurfaceStmt)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) := by
  obtain ⟨C₁, hC₁, hIso⟩ :=
    top_prime_four_thirteenths_zero_poly_residual_isolation K hABC 1 le_rfl δ hδ
  obtain ⟨C₂, _, hHV⟩ :=
    hirzebruch_vojta_e0_two_two_sevenths hTV (by norm_num : (0 : ℝ) < 2 / 91)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun n hodd hperf ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  rcases hIso n hodd hperf with hbd | ⟨P, hP1_eq, hα1, hres⟩
  · exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg hn_pos.le _))
  · obtain ⟨q₀, hq₀_m, hp_dvd⟩ := exists_prime_dvd_sigma_of_alpha_one_hv P hα1
    obtain ⟨he2, _, _, _, hf0, _, _⟩ := hres q₀ hq₀_m hp_dvd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_ne2 : q₀ ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by
      rw [P.hn_eq]; exact dvd_mul_of_dvd_right
        (dvd_pow (h2 ▸ Nat.dvd_of_mem_primeFactors hq₀_m) (by decide : 2 ≠ 0)) _))
    have hndvd : ¬ (q₀ ∣ P.p + 1) := fun hd ↦ by
      have hp1_eq := p_add_one_eq_hv P hα1
      have hhalf_eq : (P.p + 1) / 2 = P.s * P.v ^ 2 := by
        rw [hp1_eq, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hq₀_half : q₀ ∣ (P.p + 1) / 2 :=
        ((Nat.coprime_primes hq₀_pr Nat.prime_two).mpr hq₀_ne2).dvd_of_dvd_mul_left
          (by rwa [show 2 * ((P.p + 1) / 2) = P.p + 1 by rw [hhalf_eq, hp1_eq]; ring])
      have := (hq₀_pr.dvd_iff_one_le_factorization
        (hhalf_eq ▸ Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne').mp hq₀_half; omega
    rw [hP1_eq]
    calc (P.p : ℝ) ≤ C₂ * (n : ℝ) ^ ((2 : ℝ) / 7 + 2 / 91) :=
          hHV n P q₀ hα1 hq₀_m he2 (by rwa [he2] at hp_dvd) hndvd
      _ ≤ max C₁ C₂ * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) :=
        mul_le_mul (le_max_right C₁ C₂) (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
          (Real.rpow_nonneg hn_pos.le _) (lt_of_lt_of_le hC₁ (le_max_left _ _)).le

/-! ### Block 5 — Anti-Spoof Certificate (`descartes_and_voight_hirzebruch_filter`) -/

private theorem factorization_descartes_m_le_one_hv (q : ℕ) : (3003 : ℕ).factorization q ≤ 1 := by
  have h3003 : (3003 : ℕ) = 3 * (7 * (11 * 13)) := by norm_num
  rw [h3003, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), Nat.factorization_mul (by decide) (by decide),
    (by norm_num : Nat.Prime 3).factorization, (by norm_num : Nat.Prime 7).factorization,
    (by norm_num : Nat.Prime 11).factorization, (by norm_num : Nat.Prime 13).factorization]
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> omega

/-- **Anti-Spoof & Picard Self-Intersection Certificate** (Descartes, Voight, `4*2 = 8, 4*3 = 12`). -/
theorem descartes_and_voight_hirzebruch_filter :
    IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
    (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
      2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
    hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
    hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 := by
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
  exact ⟨descartesSpoof_isSpoofPerfect,
    fun hpr ↦ by rcases hpr.eq_one_or_self_of_dvd 19 ⟨19 * 61, by norm_num⟩ with h | h <;> norm_num at h,
    by norm_num, factorization_descartes_m_le_one_hv, by norm_num, by rw [hvoight_σ]; norm_num,
    by rw [logCanonical_self_intersection 2]; norm_num,
    by rw [logCanonical_self_intersection 3]; norm_num⟩

end Strategy.Proofs
