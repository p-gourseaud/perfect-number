module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Defs
public import Strategy.CanonicalForm

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.PrimalityAblation

/-!
# Lock B Bennett–Skinner Frey Curve & Modularity / Level-Lowering Reduction Atlas

Pure-Mathlib (`v4.37.0`) formalization of the Bennett–Skinner Frey elliptic curve attached to
`X ^ ℓ + 1 = 2 * s_B * y ^ 2` in Residual Lock B (`5 ≤ α`) for an odd perfect number
`n = p ^ α * m ^ 2`:
1. **Block 1**: Exact `WeierstrassCurve ℤ` model `bennettSkinnerFreyCurve`, invariants
   `b₂, b₄, b₆, b₈, c₄, c₆, Δ`, nonsingularity over `ℚ`, and rational `2`-torsion `(0, 0)`.
2. **Block 2**: Unconditional valuation atlas (`p ∤ c₄`, `v_p(Δ) = 2 * m' * ℓ`, `v_2(Δ) = 9`,
   `v_2(c₄) = 5`, `gcd(s_B, p^(m'*ℓ)+4) ∣ 3`, Kodaira valuations at `q ∣ s_B`,
   `radical E.Δ.natAbs = 2 * s_B * p`).
3. **Block 3**: Lock B OPN specialization (`opn_lock_b_frey_curve_reduction_data`), non-OPN
   Bennett–Skinner / Wiles–Ribet interfaces, and `{3, 5}`-smoothness of `(P.α + 1) / 2`.
4. **Block 4**: Anti-spoof & sharpness filter (`23 ^ 3 + 1 = 2 * 1 * 78 ^ 2`, Descartes, Voight).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset WeierstrassCurve
open scoped sigma

/-! ### Block 0 — Private arithmetic & valuation helpers -/

private theorem factorization_eq_one_of_squarefree_dvd {s q : ℕ}
    (hs_sf : Squarefree s) (hq : q.Prime) (hq_dvd : q ∣ s) : s.factorization q = 1 := by
  have hpos : 0 < s.factorization q := hq.factorization_pos_of_dvd hs_sf.ne_zero hq_dvd
  have hle : s.factorization q ≤ 1 := by
    by_contra h
    have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs_sf.ne_zero).mpr (by omega)
    rw [sq] at hq2
    exact hq.not_isUnit (hs_sf q hq2)
  omega

private theorem prime_ne_two_of_odd {q : ℕ} (hq_odd : Odd q) : q ≠ 2 :=
  fun h ↦ (by decide : ¬ Odd 2) (h ▸ hq_odd)

private theorem not_two_dvd_of_odd {n : ℕ} (hn : Odd n) : ¬ (2 ∣ n) :=
  fun h ↦ (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)

private theorem odd_of_dvd_odd_frey {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso; exact not_two_dvd_of_odd hb (dvd_trans (even_iff_two_dvd.mp ha_ev) hab)
  · exact ha_od

private theorem radical_eq_self_of_squarefree {m : ℕ} (hm_sf : Squarefree m) :
    radical m = m := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hm_sf.ne_zero
  unfold radical
  conv_rhs => rw [← hprod]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [factorization_eq_one_of_squarefree_dvd hm_sf (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), pow_one]

private theorem factorization_delta_split {s_B p e q : ℕ} (hs0 : s_B ≠ 0) (hp0 : p ≠ 0) :
    (2 ^ 9 * s_B ^ 3 * p ^ e).factorization q =
      9 * (2 : ℕ).factorization q + 3 * s_B.factorization q + e * p.factorization q := by
  rw [Nat.factorization_mul (mul_ne_zero (by decide) (pow_ne_zero 3 hs0)) (pow_ne_zero e hp0),
    Nat.factorization_mul (by decide) (pow_ne_zero 3 hs0), add_apply, add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]

private theorem factorization_c4_split {s_B M q : ℕ} (hs0 : s_B ≠ 0) (hM0 : M ≠ 0) :
    (2 ^ 5 * s_B * M).factorization q =
      5 * (2 : ℕ).factorization q + s_B.factorization q + M.factorization q := by
  rw [Nat.factorization_mul (mul_ne_zero (by decide) hs0) hM0,
    Nat.factorization_mul (by decide) hs0, add_apply, add_apply,
    Nat.factorization_pow, smul_apply, smul_eq_mul]

/-! ### Block 1 — Exact Bennett–Skinner Frey Curve in Mathlib's `WeierstrassCurve ℤ` -/

/-- The Bennett–Skinner Frey elliptic curve attached to `X_pow + 1 = 2 * s_B * y ^ 2`:
`Y ^ 2 = T ^ 3 + 4 * s_B * y * T ^ 2 + 2 * s_B * X_pow * T`. -/
@[expose] def bennettSkinnerFreyCurve (X_pow s_B y : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 4 * s_B * y, 0, 2 * s_B * X_pow, 0⟩

/-- Exact Weierstrass `b`-invariants of `bennettSkinnerFreyCurve X_pow s_B y`. -/
theorem freyCurve_b_invariants (X_pow s_B y : ℤ) :
    let E := bennettSkinnerFreyCurve X_pow s_B y
    E.b₂ = 16 * s_B * y ∧ E.b₄ = 4 * X_pow * s_B ∧
    E.b₆ = 0 ∧ E.b₈ = -4 * X_pow ^ 2 * s_B ^ 2 := by
  dsimp only [bennettSkinnerFreyCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact Weierstrass `c₄, c₆, Δ` invariants whenever `X_pow + 1 = 2 * s_B * y ^ 2`. -/
theorem freyCurve_c4_c6_Delta (X_pow s_B y : ℤ) (heq : X_pow + 1 = 2 * s_B * y ^ 2) :
    let E := bennettSkinnerFreyCurve X_pow s_B y
    E.c₄ = 32 * s_B * (X_pow + 4) ∧ E.c₆ = 256 * s_B ^ 2 * y * (X_pow - 8) ∧
    E.Δ = 512 * s_B ^ 3 * X_pow ^ 2 := by
  dsimp only [bennettSkinnerFreyCurve, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact ⟨by linear_combination 128 * s_B * heq.symm,
    by linear_combination -2048 * s_B ^ 2 * y * heq.symm,
    by linear_combination 512 * s_B ^ 3 * X_pow ^ 2 * heq.symm⟩

/-- Strictly positive discriminant `Δ > 0` and nonsingularity (`IsElliptic`) over `ℚ`. -/
theorem freyCurve_Delta_pos_and_isElliptic (X_pow s_B y : ℤ)
    (heq : X_pow + 1 = 2 * s_B * y ^ 2) (hs : 0 < s_B) (hX : X_pow ≠ 0) :
    let E := bennettSkinnerFreyCurve X_pow s_B y
    0 < E.Δ ∧ (E.baseChange ℚ).IsElliptic := by
  intro E
  have hΔ : E.Δ = 512 * s_B ^ 3 * X_pow ^ 2 := (freyCurve_c4_c6_Delta X_pow s_B y heq).2.2
  have hΔ_pos : 0 < E.Δ := by rw [hΔ]; have := sq_pos_of_ne_zero hX; positivity
  refine ⟨hΔ_pos, (WeierstrassCurve.isElliptic_iff _).mpr ?_⟩
  rw [WeierstrassCurve.baseChange, map_Δ, eq_intCast]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hΔ_pos.ne')

/-- Exact rational `2`-torsion point `(0, 0)` over `ℤ` and in `(E.baseChange ℚ).toAffine.Point`. -/
theorem freyCurve_rational_two_torsion (X_pow s_B y : ℤ) :
    let E := bennettSkinnerFreyCurve X_pow s_B y
    E.toAffine.Equation 0 0 ∧ 2 * (0 : ℤ) + E.a₁ * 0 + E.a₃ = 0 ∧
    E.twoTorsionPolynomial.toPoly.IsRoot 0 ∧
    (s_B ≠ 0 → X_pow ≠ 0 →
      ∃ hns : (E.baseChange ℚ).toAffine.Nonsingular 0 0,
        WeierstrassCurve.Affine.Point.some 0 0 hns ≠ 0 ∧
        WeierstrassCurve.Affine.Point.some 0 0 hns +
          WeierstrassCurve.Affine.Point.some 0 0 hns = 0) := by
  intro E
  refine ⟨WeierstrassCurve.Affine.equation_zero.mpr rfl, by dsimp only [E, bennettSkinnerFreyCurve]; ring,
    ?_, fun hs hX ↦ ?_⟩
  · rw [Polynomial.IsRoot.def, WeierstrassCurve.eval_toPoly_twoTorsionPolynomial]
    dsimp only [E, bennettSkinnerFreyCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring
  · have hns : (E.baseChange ℚ).toAffine.Nonsingular 0 0 := by
      rw [WeierstrassCurve.Affine.nonsingular_zero]
      refine ⟨map_zero (algebraMap ℤ ℚ), Or.inr ?_⟩
      change (algebraMap ℤ ℚ) (2 * s_B * X_pow) ≠ 0
      exact Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hs) hX)
    refine ⟨hns, WeierstrassCurve.Affine.Point.some_ne_zero hns,
      WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_⟩
    dsimp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      E, bennettSkinnerFreyCurve]; norm_num

/-! ### Block 2 — Exact Multiplicative & Additive Reduction Valuation Atlas (100% Unconditional) -/

private theorem freyCurve_natAbs_formulas {p m' ℓ s_B y : ℕ}
    (heq : p ^ (m' * ℓ) + 1 = 2 * s_B * y ^ 2) :
    let E := bennettSkinnerFreyCurve (((p ^ m' : ℕ) : ℤ) ^ ℓ) (s_B : ℤ) (y : ℤ)
    E.c₄ = ((2 ^ 5 * s_B * (p ^ (m' * ℓ) + 4) : ℕ) : ℤ) ∧
    E.Δ = ((2 ^ 9 * s_B ^ 3 * p ^ (2 * m' * ℓ) : ℕ) : ℤ) ∧
    E.c₄.natAbs = 2 ^ 5 * s_B * (p ^ (m' * ℓ) + 4) ∧
    E.Δ.natAbs = 2 ^ 9 * s_B ^ 3 * p ^ (2 * m' * ℓ) := by
  intro E
  have hpow : (((p ^ m' : ℕ) : ℤ) ^ ℓ) = ((p ^ (m' * ℓ) : ℕ) : ℤ) := by
    rw [← Nat.cast_pow, ← pow_mul]
  have heqZ : (((p ^ m' : ℕ) : ℤ) ^ ℓ) + 1 = 2 * (s_B : ℤ) * (y : ℤ) ^ 2 := by
    rw [hpow]
    exact_mod_cast heq
  obtain ⟨hc4_raw, _, hΔ_raw⟩ := freyCurve_c4_c6_Delta (((p ^ m' : ℕ) : ℤ) ^ ℓ) s_B y heqZ
  have hc4 : E.c₄ = ((2 ^ 5 * s_B * (p ^ (m' * ℓ) + 4) : ℕ) : ℤ) := by
    rw [hc4_raw, hpow]; push_cast; ring
  have hΔ : E.Δ = ((2 ^ 9 * s_B ^ 3 * p ^ (2 * m' * ℓ) : ℕ) : ℤ) := by
    have hexp : p ^ (2 * m' * ℓ) = (p ^ (m' * ℓ)) ^ 2 := by
      rw [← pow_mul, show m' * ℓ * 2 = 2 * m' * ℓ by ring]
    rw [hΔ_raw, hpow, hexp]; push_cast; ring
  exact ⟨hc4, hΔ, by rw [hc4, Int.natAbs_natCast], by rw [hΔ, Int.natAbs_natCast]⟩

/-- **Coprimality & multiplicative reduction at `p`**:
`p ∤ s_B`, `p ∤ p ^ (m' * ℓ) + 4`, `¬ (p : ℤ) ∣ E.c₄`, `(p ^ (2 * m' * ℓ) : ℤ) ∣ E.Δ`, and
`v_p(Δ) = 2 * m' * ℓ` (divisible by `ℓ`). -/
theorem freyCurve_coprimality_and_multiplicative_reduction
    {p m' ℓ s_B y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm' : 1 ≤ m') (_hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (hs_pos : 0 < s_B) (_hs_sf : Squarefree s_B) (_hs_odd : Odd s_B) (_hy_pos : 0 < y)
    (heq : p ^ (m' * ℓ) + 1 = 2 * s_B * y ^ 2) :
    let E := bennettSkinnerFreyCurve (((p ^ m' : ℕ) : ℤ) ^ ℓ) (s_B : ℤ) (y : ℤ)
    Nat.Coprime p s_B ∧ Nat.Coprime p (p ^ (m' * ℓ) + 4) ∧
    ¬ (p : ℤ) ∣ E.c₄ ∧ E.c₄.natAbs.factorization p = 0 ∧
    ((p ^ (2 * m' * ℓ) : ℕ) : ℤ) ∣ E.Δ ∧
    E.Δ.natAbs.factorization p = 2 * m' * ℓ ∧ ℓ ∣ E.Δ.natAbs.factorization p := by
  intro E
  obtain ⟨_, hΔZ, hc4_abs, hΔ_abs⟩ := freyCurve_natAbs_formulas heq
  have hm'ℓ_pos : 0 < m' * ℓ := Nat.mul_pos (by omega) (by omega)
  have hp_ne2 : p ≠ 2 := prime_ne_two_of_odd hp_odd
  have hp_dvd_pow : p ∣ p ^ (m' * ℓ) := dvd_pow_self p hm'ℓ_pos.ne'
  have hp_ndvd_sB : ¬ (p ∣ s_B) := by
    intro hps
    have hp_rhs : p ∣ 2 * s_B * y ^ 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hps 2) (y ^ 2)
    rw [← heq] at hp_rhs
    exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd_pow).mp hp_rhs)
  have hcop_psB : Nat.Coprime p s_B := hp.coprime_iff_not_dvd.mpr hp_ndvd_sB
  have hp_ndvd_p4 : ¬ (p ∣ p ^ (m' * ℓ) + 4) := by
    intro hp4
    have h4 : p ∣ 2 ^ 2 := by
      have : p ∣ 4 := (Nat.dvd_add_right hp_dvd_pow).mp hp4
      simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using this
    exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
  have hcop_pp4 : Nat.Coprime p (p ^ (m' * ℓ) + 4) := hp.coprime_iff_not_dvd.mpr hp_ndvd_p4
  have hp_ndvd_c4_nat : ¬ (p ∣ E.c₄.natAbs) := by
    rw [hc4_abs]
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · rcases hp.dvd_mul.mp h1 with h25 | hs
      · exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h25))
      · exact hp_ndvd_sB hs
    · exact hp_ndvd_p4 h2
  have hp_ndvd_c4 : ¬ (p : ℤ) ∣ E.c₄ := fun h ↦ hp_ndvd_c4_nat (Int.natCast_dvd.mp h)
  have hc4_vp : E.c₄.natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hp_ndvd_c4_nat
  have hΔ_dvd : ((p ^ (2 * m' * ℓ) : ℕ) : ℤ) ∣ E.Δ := by
    rw [hΔZ]
    refine ⟨((2 ^ 9 * s_B ^ 3 : ℕ) : ℤ), ?_⟩
    push_cast
    ring
  have hΔ_vp : E.Δ.natAbs.factorization p = 2 * m' * ℓ := by
    rw [hΔ_abs, factorization_delta_split hs_pos.ne' hp.ne_zero,
      Nat.Prime.factorization_self hp,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_sB,
      Nat.factorization_eq_zero_of_not_dvd fun h2 ↦
        hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)]
    ring
  exact ⟨hcop_psB, hcop_pp4, hp_ndvd_c4, hc4_vp, hΔ_dvd, hΔ_vp, ⟨2 * m', by rw [hΔ_vp]; ring⟩⟩

/-- **2-adic minimality & additive primes `q ∣ s_B`**:
`v_2(Δ) = 9 < 12`, `v_2(c₄) = 5`, `gcd(s_B, p ^ (m' * ℓ) + 4) ∣ 3`, and for every prime
`q ∣ s_B`: `v_q(Δ) = 3`, `q ≥ 5 → v_q(c₄) = 1` (Kodaira type `III`), `q = 3 → 2 ≤ v_3(c₄)`. -/
theorem freyCurve_two_adic_and_additive_reduction
    {p m' ℓ s_B y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm' : 1 ≤ m') (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (hs_pos : 0 < s_B) (hs_sf : Squarefree s_B) (hs_odd : Odd s_B) (hy_pos : 0 < y)
    (heq : p ^ (m' * ℓ) + 1 = 2 * s_B * y ^ 2) :
    let E := bennettSkinnerFreyCurve (((p ^ m' : ℕ) : ℤ) ^ ℓ) (s_B : ℤ) (y : ℤ)
    E.Δ.natAbs.factorization 2 = 9 ∧ E.Δ.natAbs.factorization 2 < 12 ∧
    E.c₄.natAbs.factorization 2 = 5 ∧ 5 ≤ E.c₄.natAbs.factorization 2 ∧
    Nat.gcd s_B (p ^ (m' * ℓ) + 4) ∣ 3 ∧
    ∀ q : ℕ, q.Prime → q ∣ s_B →
      E.Δ.natAbs.factorization q = 3 ∧
      (5 ≤ q → E.c₄.natAbs.factorization q = 1) ∧
      (q = 3 → 2 ≤ E.c₄.natAbs.factorization 3) := by
  intro E
  obtain ⟨_, _, hc4_abs, hΔ_abs⟩ := freyCurve_natAbs_formulas heq
  have hcop_psB : Nat.Coprime p s_B :=
    (freyCurve_coprimality_and_multiplicative_reduction hp hp_odd hm' hℓ_odd hℓ3
      hs_pos hs_sf hs_odd hy_pos heq).1
  have hp4_ne0 : p ^ (m' * ℓ) + 4 ≠ 0 := by positivity
  have hp4_odd : Odd (p ^ (m' * ℓ) + 4) := by
    have hpow_odd : Odd (p ^ (m' * ℓ)) := hp_odd.pow
    rcases hpow_odd with ⟨t, ht⟩
    exact ⟨t + 2, by omega⟩
  have hΔ_v2 : E.Δ.natAbs.factorization 2 = 9 := by
    rw [hΔ_abs, factorization_delta_split hs_pos.ne' hp.ne_zero,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hs_odd),
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hp_odd)]
    ring
  have hc4_v2 : E.c₄.natAbs.factorization 2 = 5 := by
    rw [hc4_abs, factorization_c4_split hs_pos.ne' hp4_ne0,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hs_odd),
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_of_odd hp4_odd)]
  have hgcd3 : Nat.gcd s_B (p ^ (m' * ℓ) + 4) ∣ 3 := by
    have h1 : Nat.gcd s_B (p ^ (m' * ℓ) + 4) ∣ p ^ (m' * ℓ) + 1 := by
      rw [heq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (y ^ 2)
    have h2 : Nat.gcd s_B (p ^ (m' * ℓ) + 4) ∣ (p ^ (m' * ℓ) + 1) + 3 := by
      simpa only [show (p ^ (m' * ℓ) + 1) + 3 = p ^ (m' * ℓ) + 4 by omega] using
        Nat.gcd_dvd_right s_B (p ^ (m' * ℓ) + 4)
    exact (Nat.dvd_add_right h1).mp h2
  refine ⟨hΔ_v2, by omega, hc4_v2, by omega, hgcd3, ?_⟩
  intro q hq hqs
  have hq_odd : Odd q := odd_of_dvd_odd_frey hs_odd hqs
  have hq_ne2 : q ≠ 2 := prime_ne_two_of_odd hq_odd
  have hq_ndvd_2 : ¬ (q ∣ 2) := fun h ↦ hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hq_ndvd_p : ¬ (q ∣ p) := fun hqp ↦ by
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    subst hqp_eq
    exact hp.not_dvd_one (hcop_psB.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqs)
  have hsB_vq : s_B.factorization q = 1 := factorization_eq_one_of_squarefree_dvd hs_sf hq hqs
  have hΔ_vq : E.Δ.natAbs.factorization q = 3 := by
    rw [hΔ_abs, factorization_delta_split hs_pos.ne' hp.ne_zero, hsB_vq,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_2,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_p]
    ring
  have hc4_vq_split : E.c₄.natAbs.factorization q = 1 + (p ^ (m' * ℓ) + 4).factorization q := by
    rw [hc4_abs, factorization_c4_split hs_pos.ne' hp4_ne0, hsB_vq,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_2]
  refine ⟨hΔ_vq, ?_, ?_⟩
  · intro hq5
    have hq_ndvd_p4 : ¬ (q ∣ p ^ (m' * ℓ) + 4) := by
      intro hqp4
      have hq3 : q ∣ 3 := dvd_trans (Nat.dvd_gcd hqs hqp4) hgcd3
      have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hq3
      omega
    rw [hc4_vq_split, Nat.factorization_eq_zero_of_not_dvd hq_ndvd_p4]
  · intro hq3
    subst hq3
    have h3_p4 : 3 ∣ p ^ (m' * ℓ) + 4 := by
      have h3_p1 : 3 ∣ p ^ (m' * ℓ) + 1 := by
        rw [heq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqs 2) (y ^ 2)
      rw [show p ^ (m' * ℓ) + 4 = (p ^ (m' * ℓ) + 1) + 3 by omega]
      exact dvd_add h3_p1 dvd_rfl
    have hpos : 0 < (p ^ (m' * ℓ) + 4).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd hp4_ne0 h3_p4
    omega

/-- **Exact conductor radical support**: every prime dividing `E.Δ.natAbs` divides `2 * s_B * p`,
`E.Δ.natAbs.primeFactors = (2 * s_B * p).primeFactors`, and `radical E.Δ.natAbs = 2 * s_B * p`. -/
theorem freyCurve_conductor_radical_support
    {p m' ℓ s_B y : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm' : 1 ≤ m') (hℓ_odd : Odd ℓ) (hℓ3 : 3 ≤ ℓ)
    (hs_pos : 0 < s_B) (hs_sf : Squarefree s_B) (hs_odd : Odd s_B) (hy_pos : 0 < y)
    (heq : p ^ (m' * ℓ) + 1 = 2 * s_B * y ^ 2) :
    let E := bennettSkinnerFreyCurve (((p ^ m' : ℕ) : ℤ) ^ ℓ) (s_B : ℤ) (y : ℤ)
    (∀ q : ℕ, q.Prime → q ∣ E.Δ.natAbs → q ∣ 2 * s_B * p) ∧
    E.Δ.natAbs.primeFactors = (2 * s_B * p).primeFactors ∧
    radical E.Δ.natAbs = 2 * s_B * p := by
  intro E
  obtain ⟨_, _, _, hΔ_abs⟩ := freyCurve_natAbs_formulas heq
  have hcop_psB : Nat.Coprime p s_B :=
    (freyCurve_coprimality_and_multiplicative_reduction hp hp_odd hm' hℓ_odd hℓ3
      hs_pos hs_sf hs_odd hy_pos heq).1
  have hΔ_ne0 : E.Δ.natAbs ≠ 0 := by
    rw [hΔ_abs]
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 3 hs_pos.ne'))
      (pow_ne_zero _ hp.ne_zero)
  have h2sp_ne0 : 2 * s_B * p ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hs_pos.ne') hp.ne_zero
  have hdvd_dir : ∀ q : ℕ, q.Prime → q ∣ E.Δ.natAbs → q ∣ 2 * s_B * p := by
    intro q hq hqΔ
    rw [hΔ_abs] at hqΔ
    rcases hq.dvd_mul.mp hqΔ with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h29 | hs3
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq.dvd_of_dvd_pow h29) s_B) p
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hs3) 2) p
    · exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow h2) (2 * s_B)
  have hpf_eq : E.Δ.natAbs.primeFactors = (2 * s_B * p).primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, ne_eq, hΔ_ne0, h2sp_ne0, not_false_eq_true, and_true]
    refine ⟨fun ⟨hq, hqd⟩ ↦ ⟨hq, hdvd_dir q hq hqd⟩, fun ⟨hq, hqd⟩ ↦ ⟨hq, ?_⟩⟩
    rw [hΔ_abs]
    rcases hq.dvd_mul.mp hqd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with h2d | hsd
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h2d (by decide)) (s_B ^ 3)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hsd (by decide)) (2 ^ 9)) _
    · exact dvd_mul_of_dvd_right
        (dvd_pow h2 (Nat.mul_pos (Nat.mul_pos (by decide) hm') (by omega)).ne') _
  have hcop_2sB : Nat.Coprime 2 s_B := Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_of_odd hs_odd)
  have hcop_2p : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (not_two_dvd_of_odd hp_odd)
  have h2sB_sf : Squarefree (2 * s_B) :=
    (Nat.squarefree_mul hcop_2sB).mpr ⟨Nat.prime_two.squarefree, hs_sf⟩
  have h2sp_sf : Squarefree (2 * s_B * p) :=
    (Nat.squarefree_mul (hcop_2p.mul_left hcop_psB.symm)).mpr ⟨h2sB_sf, hp.squarefree⟩
  have hrad_eq : radical E.Δ.natAbs = 2 * s_B * p := by
    unfold radical
    rw [hpf_eq]
    exact radical_eq_self_of_squarefree h2sp_sf
  exact ⟨hdvd_dir, hpf_eq, hrad_eq⟩

/-! ### Block 3 — Lock B OPN Real-Quadratic `+1` Specialization & Bennett–Skinner Interface -/

/-- **OPN Lock B Frey Curve Reduction Atlas (100% Unconditional)**:
For every hypothetical odd perfect number with `5 ≤ P.α` and `k := (P.α + 1) / 2`, there exist
odd squarefree `s_B ∣ P.s` and `y > 0` with `P.p ^ k + 1 = 2 * s_B * y ^ 2` such that for EVERY
prime `ℓ ∣ k` (`m' := k / ℓ`), the attached Bennett–Skinner Frey curve `E` has `E.Δ > 0`,
`(E.baseChange ℚ).IsElliptic`, exact rational `2`-torsion `(0, 0)`, multiplicative reduction at
`P.p` with `ℓ ∣ v_{P.p}(Δ)`, minimal `2`-adic valuation `v_2(Δ) = 9`, and conductor radical
`radical E.Δ.natAbs = 2 * s_B * P.p`. -/
theorem opn_lock_b_frey_curve_reduction_data
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    Odd k ∧ 3 ≤ k ∧ 2 * k = P.α + 1 ∧
    ∃ s_B y : ℕ,
      0 < s_B ∧ Squarefree s_B ∧ Odd s_B ∧ s_B ∣ P.s ∧ 0 < y ∧
      P.p ^ k + 1 = 2 * s_B * y ^ 2 ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k →
        let m' := k / ℓ
        let E := bennettSkinnerFreyCurve (((P.p ^ m' : ℕ) : ℤ) ^ ℓ) (s_B : ℤ) (y : ℤ)
        Odd ℓ ∧ 3 ≤ ℓ ∧ 1 ≤ m' ∧ m' * ℓ = k ∧
        0 < E.Δ ∧ (E.baseChange ℚ).IsElliptic ∧
        E.toAffine.Equation 0 0 ∧ 2 * (0 : ℤ) + E.a₁ * 0 + E.a₃ = 0 ∧
        (∃ hns : (E.baseChange ℚ).toAffine.Nonsingular 0 0,
          WeierstrassCurve.Affine.Point.some 0 0 hns ≠ 0 ∧
          WeierstrassCurve.Affine.Point.some 0 0 hns +
            WeierstrassCurve.Affine.Point.some 0 0 hns = 0) ∧
        ¬ (P.p : ℤ) ∣ E.c₄ ∧
        E.Δ.natAbs.factorization P.p = 2 * m' * ℓ ∧
        ℓ ∣ E.Δ.natAbs.factorization P.p ∧
        E.Δ.natAbs.factorization 2 = 9 ∧
        E.c₄.natAbs.factorization 2 = 5 ∧
        radical E.Δ.natAbs = 2 * s_B * P.p := by
  intro k
  obtain ⟨hk_odd, hk3, hk_eq, sA, sB, _, y, _, hsB_pos, _, hy_pos, _, hsB_sf,
      _, hsB_odd, _, _, hs_eq, _, _, hB_fac, _, _, _, _, _, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  refine ⟨hk_odd, hk3, hk_eq, sB, y, hsB_pos, hsB_sf, hsB_odd, ⟨sA, by rw [hs_eq, mul_comm]⟩,
    hy_pos, hB_fac, ?_⟩
  intro ℓ hℓ_prime hℓ_dvd m' E
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_frey hk_odd hℓ_dvd
  have hℓ_ge3 : 3 ≤ ℓ := by
    have h2 := hℓ_prime.two_le
    have hne2 := prime_ne_two_of_odd hℓ_odd
    omega
  have hm'ℓ : m' * ℓ = k := Nat.div_mul_cancel hℓ_dvd
  have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero fun hm'0 ↦ by
    rw [hm'0, zero_mul] at hm'ℓ
    omega
  have heq_m' : P.p ^ (m' * ℓ) + 1 = 2 * sB * y ^ 2 := by rw [hm'ℓ]; exact hB_fac
  have heqZ : (((P.p ^ m' : ℕ) : ℤ) ^ ℓ) + 1 = 2 * (sB : ℤ) * (y : ℤ) ^ 2 := by
    rw [← Nat.cast_pow, ← pow_mul]
    exact_mod_cast heq_m'
  have hX_ne0 : (((P.p ^ m' : ℕ) : ℤ) ^ ℓ) ≠ 0 :=
    pow_ne_zero ℓ (Int.natCast_ne_zero.mpr (pow_ne_zero m' P.hp_prime.ne_zero))
  have hsZ_pos : (0 : ℤ) < (sB : ℤ) := by exact_mod_cast hsB_pos
  obtain ⟨hΔ_pos, hEll⟩ := freyCurve_Delta_pos_and_isElliptic _ _ _ heqZ hsZ_pos hX_ne0
  obtain ⟨hEq0, hY0, _, hTors⟩ := freyCurve_rational_two_torsion (((P.p ^ m' : ℕ) : ℤ) ^ ℓ) sB y
  obtain ⟨_, _, hp_ndvd_c4, _, _, hΔ_vp, hℓ_dvd_vp⟩ :=
    freyCurve_coprimality_and_multiplicative_reduction P.hp_prime hp_odd hm'1 hℓ_odd hℓ_ge3
      hsB_pos hsB_sf hsB_odd hy_pos heq_m'
  obtain ⟨hΔ_v2, _, hc4_v2, _, _, _⟩ :=
    freyCurve_two_adic_and_additive_reduction P.hp_prime hp_odd hm'1 hℓ_odd hℓ_ge3
      hsB_pos hsB_sf hsB_odd hy_pos heq_m'
  obtain ⟨_, _, hrad⟩ :=
    freyCurve_conductor_radical_support P.hp_prime hp_odd hm'1 hℓ_odd hℓ_ge3
      hsB_pos hsB_sf hsB_odd hy_pos heq_m'
  exact ⟨hℓ_odd, hℓ_ge3, hm'1, hm'ℓ, hΔ_pos, hEll, hEq0, hY0,
    hTors hsZ_pos.ne' hX_ne0, hp_ndvd_c4, hΔ_vp, hℓ_dvd_vp, hΔ_v2, hc4_v2, hrad⟩

/-- **Bennett–Skinner Modularity Exclusion Statement (pure Diophantine, non-OPN)**:
For a given odd squarefree parameter `s_B`, the generalized Fermat equation
`X ^ ℓ + 1 = 2 * s_B * y ^ 2` has no solutions with odd `X ≥ 2`, `y > 0`, and prime `ℓ ≥ 7`
(reflecting Bennett–Skinner 2004 Theorems 1.1–1.2 via Wiles–BCDT–Ribet–Mazur when
`S_2^{new}(Γ_0(2^β s_B^2))` has no surviving mod-`ℓ` form). -/
abbrev BennettSkinnerModularityExclusionStmt (s_B : ℕ) : Prop :=
  ∀ (X y ℓ : ℕ), 2 ≤ X → Odd X → 0 < y → ℓ.Prime → 7 ≤ ℓ → X ^ ℓ + 1 ≠ 2 * s_B * y ^ 2

/-- **Wiles–Ribet Frey Newform Prime-Bound Statement (pure Diophantine, non-OPN)**:
For every odd squarefree `s_B > 0`, there exists an explicit prime bound `L₀(s_B)` (computable
from `S_2(Γ_0(2^8 s_B^2))`) such that `X ^ ℓ + 1 = 2 * s_B * y ^ 2` has no solutions with odd
`X ≥ 2`, `y > 0`, and prime `ℓ > L₀(s_B)`. -/
abbrev WilesRibetFreyNewformBoundStmt : Prop :=
  ∀ s_B : ℕ, 0 < s_B → Squarefree s_B → Odd s_B →
    ∃ L₀ : ℕ, ∀ (X y ℓ : ℕ), 2 ≤ X → Odd X → 0 < y → ℓ.Prime → L₀ < ℓ →
      X ^ ℓ + 1 ≠ 2 * s_B * y ^ 2

/-- **Lock B Euler-Exponent Smoothness from Bennett–Skinner / Wiles–Ribet Bounds**:
For any fixed odd squarefree `s_B > 0`:
1. Under `WilesRibetFreyNewformBoundStmt`, there is a uniform bound `L₀` (independent of
   `n, P.p, P.m, P.α, y`) such that every prime factor `ℓ ∣ (P.α + 1) / 2` satisfies `ℓ ≤ L₀`.
2. Under `BennettSkinnerModularityExclusionStmt s_B`, every prime factor `ℓ ∣ (P.α + 1) / 2`
   satisfies `ℓ ∈ {3, 5}`, so `(P.α + 1) / 2 = 3 ^ a * 5 ^ b` is `{3, 5}`-smooth. -/
theorem opn_lock_b_euler_exponent_smooth_of_sB_bound
    (s_B : ℕ) (hs_pos : 0 < s_B) (hs_sf : Squarefree s_B) (hs_odd : Odd s_B) :
    (WilesRibetFreyNewformBoundStmt →
      ∃ L₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
        ∀ y : ℕ, 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 →
          ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ L₀) ∧
    (BennettSkinnerModularityExclusionStmt s_B →
      ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
        ∀ y : ℕ, 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 →
          (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ = 3 ∨ ℓ = 5) ∧
          ∃ a b : ℕ, (P.α + 1) / 2 = 3 ^ a * 5 ^ b) := by
  have hsetup : ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
      ∀ (y ℓ : ℕ), 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 →
      ℓ.Prime → ℓ ∣ (P.α + 1) / 2 →
      let X := P.p ^ (((P.α + 1) / 2) / ℓ)
      Odd ((P.α + 1) / 2) ∧ 2 ≤ X ∧ Odd X ∧ X ^ ℓ + 1 = 2 * s_B * y ^ 2 := by
    intro n P hα5 y ℓ _ heq _ hℓ_dvd X
    set k := (P.α + 1) / 2
    have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
    have hk_pos : 0 < k := by omega
    have hm'ℓ : k / ℓ * ℓ = k := Nat.div_mul_cancel hℓ_dvd
    have hm'1 : 1 ≤ k / ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_mul] at hm'ℓ
      omega
    have hX2 : 2 ≤ X := by
      dsimp only [X]
      calc
        2 ≤ P.p := P.hp_prime.two_le
        _ = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ (k / ℓ) := Nat.pow_le_pow_right P.hp_prime.pos hm'1
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    have hX_odd : Odd X := hp_odd.pow
    have hX_eq : X ^ ℓ + 1 = 2 * s_B * y ^ 2 := by
      dsimp only [X]
      rw [← pow_mul, hm'ℓ]
      exact heq
    exact ⟨hk_odd, hX2, hX_odd, hX_eq⟩
  constructor
  · intro hWR
    obtain ⟨L₀, hL₀⟩ := hWR s_B hs_pos hs_sf hs_odd
    refine ⟨L₀, fun n P hα5 y hy_pos heq ℓ hℓ_prime hℓ_dvd ↦ ?_⟩
    obtain ⟨_, hX2, hX_odd, hX_eq⟩ := hsetup n P hα5 y ℓ hy_pos heq hℓ_prime hℓ_dvd
    by_contra hgt
    have hlt : L₀ < ℓ := by omega
    exact hL₀ _ y ℓ hX2 hX_odd hy_pos hℓ_prime hlt hX_eq
  · intro hBS n P hα5 y hy_pos heq
    set k := (P.α + 1) / 2
    have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
    have hk_ne0 : k ≠ 0 := by omega
    have hmem : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ k → ℓ = 3 ∨ ℓ = 5 := by
      intro ℓ hℓ_prime hℓ_dvd
      obtain ⟨_, hX2, hX_odd, hX_eq⟩ := hsetup n P hα5 y ℓ hy_pos heq hℓ_prime hℓ_dvd
      have hlt7 : ℓ < 7 := by
        by_contra hge
        have h7 : 7 ≤ ℓ := by omega
        exact hBS _ y ℓ hX2 hX_odd hy_pos hℓ_prime h7 hX_eq
      have hℓ_ne2 : ℓ ≠ 2 := prime_ne_two_of_odd (odd_of_dvd_odd_frey hk_odd hℓ_dvd)
      have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
      have hℓ_ne4 : ℓ ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hℓ_prime)
      have hℓ_ne6 : ℓ ≠ 6 := fun h6 ↦ (by decide : ¬ Nat.Prime 6) (h6 ▸ hℓ_prime)
      omega
    refine ⟨hmem, k.factorization 3, k.factorization 5, ?_⟩
    have hsub : k.factorization.support ⊆ ({3, 5} : Finset ℕ) := by
      intro q hq
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
      rcases hmem q hq.1 hq.2.1 with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have hprod := Finsupp.prod_of_support_subset k.factorization hsub (fun q e ↦ q ^ e)
      (fun q _ ↦ pow_zero q)
    rw [Nat.prod_factorization_pow_eq_self hk_ne0, Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]
      at hprod
    exact hprod

/-! ### Block 4 — Anti-Spoof & Sharpness Filter -/

/-- **Anti-spoof & sharpness filter**:
1. Certifies the concrete solution `23 ^ 3 + 1 = 2 * 1 * 78 ^ 2` (`s_B = 1`, `ℓ = 3`, non-Euler
   `23 ≡ 3 [MOD 4]`), proving sharpness of `7 ≤ ℓ` in `BennettSkinnerModularityExclusionStmt 1`,
   together with its exact Frey curve invariants `Δ = 512 * 23 ^ 6`, `c₄ = 32 * (23 ^ 3 + 4)`,
   `v_23(Δ) = 6`, `v_2(Δ) = 9`, and `radical E.Δ.natAbs = 46`.
2. Excludes Descartes's spoof (`α = 1 < 5`, composite `22021`) and Voight's signed spoof
   (`p = -127 < 0`). -/
theorem descartes_and_voight_frey_filter :
    let E23 := bennettSkinnerFreyCurve ((23 : ℤ) ^ 3) 1 78
    (23 ^ 3 + 1 = 2 * 1 * 78 ^ 2 ∧ Nat.Prime 23 ∧ 23 % 4 = 3 ∧ Nat.Prime 3) ∧
    (E23.Δ = 512 * 23 ^ 6 ∧ E23.c₄ = 32 * (23 ^ 3 + 4) ∧
      E23.c₆ = 256 * 78 * (23 ^ 3 - 8) ∧ E23.toAffine.Equation 0 0 ∧
      ¬ (23 : ℤ) ∣ E23.c₄ ∧ E23.Δ.natAbs.factorization 23 = 6 ∧
      E23.Δ.natAbs.factorization 2 = 9 ∧ radical E23.Δ.natAbs = 46) ∧
    (IsSpoofPerfect descartesSpoof ∧ (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) % 4 = 1 ∧ Nat.Prime 127 ∧ (-127 : ℤ) < 0) := by
  intro E23
  have heq23 : 23 ^ (1 * 3) + 1 = 2 * 1 * 78 ^ 2 := by norm_num
  have heq23Z : ((23 : ℤ) ^ 3) + 1 = 2 * 1 * 78 ^ 2 := by norm_num
  have hE23_eq :
      E23 = bennettSkinnerFreyCurve (((23 ^ 1 : ℕ) : ℤ) ^ 3) ((1 : ℕ) : ℤ) ((78 : ℕ) : ℤ) := by
    simp only [E23, pow_one, Nat.cast_ofNat, Nat.cast_one]
  have hp23 : Nat.Prime 23 := by norm_num
  have h23_odd : Odd 23 := ⟨11, by decide⟩
  obtain ⟨hc4, hc6, hΔ⟩ := freyCurve_c4_c6_Delta ((23 : ℤ) ^ 3) 1 78 heq23Z
  obtain ⟨hEq0, _, _, _⟩ := freyCurve_rational_two_torsion ((23 : ℤ) ^ 3) 1 78
  obtain ⟨_, _, hndvd23, _, _, hv23, _⟩ := freyCurve_coprimality_and_multiplicative_reduction
    hp23 h23_odd (by decide) ⟨1, by decide⟩ (by decide) (by decide) squarefree_one ⟨0, by decide⟩
    (by decide) heq23
  obtain ⟨hv2, _, _, _, _, _⟩ := freyCurve_two_adic_and_additive_reduction
    hp23 h23_odd (by decide) ⟨1, by decide⟩ (by decide) (by decide) squarefree_one ⟨0, by decide⟩
    (by decide) heq23
  obtain ⟨_, _, hrad23⟩ := freyCurve_conductor_radical_support
    hp23 h23_odd (by decide) ⟨1, by decide⟩ (by decide) (by decide) squarefree_one ⟨0, by decide⟩
    (by decide) heq23
  rw [← hE23_eq] at hndvd23 hv23 hv2 hrad23
  refine ⟨⟨by norm_num, hp23, by decide, by norm_num⟩,
    ⟨by rw [hΔ]; norm_num, by rw [hc4]; norm_num, by rw [hc6]; norm_num, hEq0, hndvd23,
      by omega, hv2, by omega⟩,
    ⟨descartesSpoof_isSpoofPerfect, by decide, fun hp ↦ by
      rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by norm_num⟩ with h | h <;> omega⟩, ?_⟩
  obtain ⟨hvoight, hmod4, h127, hneg, _⟩ := voight_spoof
  exact ⟨hvoight, hmod4, h127, hneg⟩

end Strategy.Proofs
