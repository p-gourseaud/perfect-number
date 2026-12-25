module

public import Assumptions.ExternalConjectures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.ImagQuadUniversalDescentAndGenus
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring
import Strategy.Proofs.ImagQuadRedeiFourRank
import Strategy.Proofs.LegendreTernaryMinkowskiCylinder
import Strategy.Proofs.SigmaPowerResidueOrientation

/-!
# Unconditional Rédei–Legendre 4-Rank Amplification & `σ`-Digraph QR-Clique Bridge

Pure-Mathlib (`v4.37.0`) unification of:
- Mordell's 3D Minkowski cylinder proof of Legendre's ternary quadratic form theorem
  (`LegendreTernaryMinkowskiCylinder`),
- Pure-`CommRing` Rédei 4-rank & ternary norm-equation criteria (`ImagQuadRedeiFourRank`), and
- `σ`-digraph power-residue orientation (`SigmaPowerResidueOrientation`).

Main blocks:
1. **Block 1**: Pure-congruence Rédei 4-rank theorems with **zero manual witnesses**
   (`4 ∣ h(-p)` for every prime `p ≡ 1 [8]`, `2^t ∣ h(-d)` for squarefree `d ≡ 1 [4]` with
   all prime factors `≡ 1, 7 [8]`, and `2^t ∣ h(-d)` for any squarefree QR-splitting `d = a * b`).
2. **Block 2**: Unconditional OPN class-group & 16× amplified Minkowski bounds
   (`2^t * k ∣ h(-d)`, `16^t * k^4 < 69 * d^3`, GRH Littlewood coupling, Lock B & non-Euler
   OPN specializations, and sharp explicit `d` lower-bound jumps up to `d ≥ 132`).
3. **Block 3**: Direct `σ`-digraph QR-clique trigger into Rédei 4-rank amplification.
4. **Block 4**: Concrete witness certificates (`p ∈ {17, 41, 73, 89, 97}`, `d = 145 = 5 * 29`)
   and Descartes anti-spoof filter (`d₁₃ = 61`, `¬ Nat.Prime 22021`).
-/

public section

namespace Strategy.Proofs

open NumberField Finset ArithmeticFunction
open scoped sigma Real

/-! ### Block 1 — Pure-Congruence Rédei 4-Rank Theorems (Zero Manual Witnesses) -/

/-- **Rédei–Legendre Congruence / QR-Splitting Condition** on `d : ℕ`:
either `d ≡ 1 [4]` with every prime factor `p ≡ 1, 7 [8]`, or `d = a * b` with `1 < a, 1 < b`,
`a ≡ b ≡ 1 [4]`, and mutual Legendre-symbol splitting `(b / p) = 1` (`p ∣ a`) and
`(a / q) = 1` (`q ∣ b`). -/
@[expose] def RedeiLegendreSplit (d : ℕ) : Prop :=
  (d % 4 = 1 ∧ ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∨
  (∃ a b : ℕ, d = a * b ∧ 1 < a ∧ 1 < b ∧ a % 4 = 1 ∧ b % 4 = 1 ∧
    (∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1) ∧
    (∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1))

private lemma one_le_card_imagQuadRamifiedPrimes {d : ℕ} (hd1 : 1 < d) :
    1 ≤ (imagQuadRamifiedPrimes d).card := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  exact Finset.card_pos.mpr ⟨p, by
    dsimp only [imagQuadRamifiedPrimes]
    split_ifs
    exacts [Finset.mem_insert_of_mem hpf, hpf]⟩

private lemma ge_five_of_redei_legendre {d : ℕ} (hd1 : 1 < d) (hRL : RedeiLegendreSplit d) :
    5 ≤ d := by
  rcases hRL with ⟨hd4, _⟩ | ⟨a, b, rfl, ha1, hb1, ha4, hb4, _, _⟩
  · omega
  · have ha5 : 5 ≤ a := by omega
    have hb5 : 5 ≤ b := by omega
    nlinarith

private lemma two_dvd_twoTorsionSquare_of_ambiguous_sq' {G : Type*} [CommGroup G]
    (hamb : ∃ x : G, x ≠ 1 ∧ x ^ 2 = 1 ∧ ∃ c : G, c ^ 2 = x) :
    2 ^ 1 ∣ Nat.card (twoTorsionSquareSubgroup G) := by
  obtain ⟨x, hx1, hx2, c, hc⟩ := hamb
  let y : twoTorsionSquareSubgroup G := ⟨x, hx2, c, hc⟩
  have hy_ord : orderOf y = 2 := by
    have hdvd2 := orderOf_dvd_of_pow_eq_one (Subtype.ext hx2 : y ^ 2 = 1)
    have hpos : 0 < orderOf y := Nat.pos_of_dvd_of_pos hdvd2 (by decide)
    have hne1 : orderOf y ≠ 1 := fun h1 =>
      hx1 (congrArg Subtype.val (orderOf_eq_one_iff.mp h1))
    have hle := Nat.le_of_dvd (by decide) hdvd2
    omega
  rw [pow_one, ← hy_ord]
  exact orderOf_dvd_natCard y

private lemma exists_ambiguous_sq_of_redei_legendre {d : ℕ} (hd1 : 1 < d) (hsq : Squarefree d)
    (hRL : RedeiLegendreSplit d) :
    have : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast (by omega : 0 < d)⟩
    ∃ C : ClassGroup (𝓞 (ImagQuadField d)), C ≠ 1 ∧ C ^ 2 = 1 ∧ ∃ B, B ^ 2 = C := by
  rcases hRL with ⟨hd4, hd_qr⟩ | ⟨a, b, hab, ha1, hb1, ha4, hb4, hba, hab_leg⟩
  · obtain ⟨x, y, z, hx, hy, hz, hcop, heq⟩ :=
      legendre_two_sq_exists_primitive_sol hd4 hsq hd_qr
    exact (ambiguous_class_is_square_of_two_mul_sq_norm_eq hd1 hsq hd4 hx hy hz hcop heq).1
  · obtain ⟨hcop_ab, ha_sqf, hb_sqf⟩ := Nat.squarefree_mul_iff.mp (hab ▸ hsq)
    obtain ⟨x, y, z, _, htern, hcop_xy, hz_imp⟩ :=
      legendre_ternary_exists_primitive_sol (Nat.odd_iff.mpr (by omega))
        (Nat.odd_iff.mpr (by omega)) hcop_ab ha_sqf hb_sqf hba hab_leg
    have hd4 : d % 4 = 1 := by rw [hab, Nat.mul_mod, ha4, hb4]
    exact (ambiguous_class_is_square_of_ternary_norm_eq hd1 hsq (Or.inl hd4) hab.symm
      ha1 (by nlinarith) hcop_xy (hz_imp ha4 hb4) htern).1

/-- **Pure-Congruence Prime `4 ∣ h(-p)` Theorem (Zero Manual Witnesses)**:
for EVERY prime `p ≡ 1 [MOD 8]`, `4 ∣ imagQuadClassNumber p hp.pos`. -/
theorem imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    4 ∣ imagQuadClassNumber p hp.pos := by
  have hp4 : p % 4 = 1 := by omega
  have hcard : (imagQuadRamifiedPrimes p).card = 2 := by
    simp only [imagQuadRamifiedPrimes, hp4, ↓reduceIte, hp.primeFactors]
    exact Finset.card_pair (by omega)
  obtain ⟨x, y, z, hx, hy, hz, hcop, heq⟩ := exists_two_sq_of_prime_mod_eight_eq_one hp hp8
  have h := (ambiguous_class_is_square_of_two_mul_sq_norm_eq hp.one_lt hp.squarefree
    hp4 hx hy hz hcop heq).2
  rwa [hcard] at h

/-- **Unconditional Mod-8 Rédei 4-Rank Theorem (`r₄ ≥ 1`)**:
for EVERY squarefree `d > 1` with `d ≡ 1 [MOD 4]` whose prime factors are all `≡ 1` or `7 [MOD 8]`,
`2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d _`. -/
theorem imagQuad_two_pow_ramified_dvd_of_all_primes_mod_eight_pm_one {d : ℕ}
    (hd1 : 1 < d) (hsq : Squarefree d) (hd4 : d % 4 = 1)
    (hd_qr : ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by omega) := by
  obtain ⟨x, y, z, hx, hy, hz, hcop, heq⟩ := legendre_two_sq_exists_primitive_sol hd4 hsq hd_qr
  exact (ambiguous_class_is_square_of_two_mul_sq_norm_eq hd1 hsq hd4 hx hy hz hcop heq).2

/-- **Unconditional Rédei QR-Splitting Theorem (`r₄ ≥ 1`)**:
for EVERY squarefree `d = a * b` with `1 < a`, `1 < b`, `Nat.Coprime a b`, `a ≡ b ≡ 1 [MOD 4]`,
and mutual Legendre splitting `(b / p) = 1` (`p ∣ a`), `(a / q) = 1` (`q ∣ b`),
`2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d _`. -/
theorem imagQuad_two_pow_ramified_dvd_of_qr_splitting {d a b : ℕ}
    (hsq : Squarefree d) (hab : d = a * b) (ha1 : 1 < a) (hb1 : 1 < b)
    (hcop : Nat.Coprime a b) (ha4 : a % 4 = 1) (hb4 : b % 4 = 1)
    (hba : ∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1)
    (hab_leg : ∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1) :
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by nlinarith) := by
  obtain ⟨_, ha_sqf, hb_sqf⟩ := Nat.squarefree_mul_iff.mp (hab ▸ hsq)
  obtain ⟨x, y, z, _, htern, hcop_xy, hz_imp⟩ :=
    legendre_ternary_exists_primitive_sol (Nat.odd_iff.mpr (by omega))
      (Nat.odd_iff.mpr (by omega)) hcop ha_sqf hb_sqf hba hab_leg
  have hd4 : d % 4 = 1 := by rw [hab, Nat.mul_mod, ha4, hb4]
  exact (ambiguous_class_is_square_of_ternary_norm_eq (by nlinarith) hsq (Or.inl hd4)
    hab.symm ha1 (by nlinarith) hcop_xy (hz_imp ha4 hb4) htern).2

/-! ### Block 2 — Unconditional OPN Class-Group & 16× Amplified Minkowski Bounds -/

private lemma odd_m_of_params_local {n : ℕ} (P : OddPerfectParams n) : Odd P.m := by
  have hsum_mod : ∀ (r k N : ℕ), r % k = 1 → (∑ i ∈ Finset.range N, r ^ i) % k = N % k :=
    fun r k N hr => by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
      | succ N ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow, ← Nat.add_mod]
  have hσ_sq_odd : ∀ m : ℕ, 0 < m → Odd (σ 1 (m ^ 2)) := fun m =>
    Nat.recOnPosPrimePosCoprime (motive := fun m => 0 < m → Odd (σ 1 (m ^ 2)))
      (fun r a hr _ _ => by
        rw [← pow_mul, mul_comm a 2, ArithmeticFunction.sigma_one_apply_prime_pow hr]
        rcases hr.eq_two_or_odd with rfl | hrodd
        · rw [Finset.sum_range_succ', pow_zero]
          rcases Finset.dvd_sum (fun i _ => dvd_pow_self 2 (Nat.succ_ne_zero i))
            (s := Finset.range (2 * a)) with ⟨k, hk⟩
          exact ⟨k, by rw [hk]⟩
        · exact Nat.odd_iff.mpr (by rw [hsum_mod r 2 _ hrodd]; omega))
      (fun h => absurd h (by decide)) (fun _ => by decide)
      (fun a b ha hb hcop iha ihb _ => by
        rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((hcop.pow_left 2).pow_right 2)]
        exact (iha (by omega)).mul (ihb (by omega))) m
  have hσm := hσ_sq_odd P.m (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos)
  rw [P.hsigma_m, Nat.odd_iff] at hσm
  have hs_odd : Odd P.s := Nat.odd_iff.mpr (by
    by_contra h
    have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _
    omega)
  have hu_odd : Odd P.u := Nat.odd_iff.mpr (by
    by_contra h
    have : 2 ∣ P.p ^ P.α * P.s * P.u ^ 2 := dvd_mul_of_dvd_right (dvd_pow (by omega : 2 ∣ P.u) (by decide)) _
    omega)
  have hv_odd : Odd P.v := Nat.odd_iff.mpr (by
    have hσp := P.hsigma_p
    rw [ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime] at hσp
    have hmod2 : (2 * P.s * P.v ^ 2) % 4 = 2 := by
      rw [← hσp, hsum_mod P.p 4 _ P.hp4]; have := P.hα4; omega
    by_contra h
    rcases (show 2 ∣ P.v by omega) with ⟨t, ht⟩
    have : 4 ∣ 2 * P.s * P.v ^ 2 := ⟨2 * P.s * t ^ 2, by rw [ht]; ring⟩
    omega)
  exact (hs_odd.mul hu_odd).mul hv_odd

/-- **Unconditional Rédei–Legendre 4-Rank & 16× Amplified Minkowski Growth Theorem**:
for any odd `Q ≥ 3`, odd `k ≥ 3`, `¬(Q = 3 ∧ k = 5)`, squarefree `d > 1`, `Q ^ k = 1 + d * w ^ 2`
satisfying `RedeiLegendreSplit d` (mod-8 `±1` OR QR-splitting):
1. `2 ^ t * k ∣ h(-d)`,
2. `16 ^ t * k ^ 4 < 69 * d ^ 3`, and
3. under any GRH Littlewood upper bound constant `C > 0`,
   `(2 ^ t * k)² ≤ C² * d * (log (log (4 * d + 16)))²`. -/
theorem opn_redei_legendre_unconditional_four_rank_and_growth {Q k d w : ℕ}
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hne35 : ¬ (Q = 3 ∧ k = 5)) (hd1 : 1 < d) (hsq : Squarefree d)
    (heq : Q ^ k = 1 + d * w ^ 2) (hRL : RedeiLegendreSplit d) :
    let t := (imagQuadRamifiedPrimes d).card
    2 ^ t * k ∣ imagQuadClassNumber d (by omega) ∧
    16 ^ t * k ^ 4 < 69 * d ^ 3 ∧
    (∀ C : ℝ, 0 < C →
      (∀ (d' : ℕ) (hd' : 0 < d'), 3 ≤ d' → Squarefree d' →
        (imagQuadClassNumber d' hd' : ℝ) ≤
          C * Real.sqrt (d' : ℝ) * Real.log (Real.log ((4 * d' + 16 : ℕ) : ℝ))) →
      ((2 ^ t * k : ℕ) : ℝ) ^ 2 ≤
        C ^ 2 * (d : ℝ) * (Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))) ^ 2) := by
  dsimp only
  set t := (imagQuadRamifiedPrimes d).card
  have hd : 0 < d := by omega
  have ht1 : 1 ≤ t := one_le_card_imagQuadRamifiedPrimes hd1
  have hr : have : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
      2 ^ 1 ∣ Nat.card (twoTorsionSquareSubgroup (ClassGroup (𝓞 (ImagQuadField d)))) := by
    have : Fact (¬ IsSquare (-(d : ℚ))) := ⟨not_isSquare_neg_natCast hd⟩
    exact two_dvd_twoTorsionSquare_of_ambiguous_sq' (exists_ambiguous_sq_of_redei_legendre hd1 hsq hRL)
  obtain ⟨hdvd, hlt, _⟩ :=
    imagQuad_four_rank_mul_k_dvd_classNumber hQ3 hQ_odd hk_odd hk3 hd hsq hne35 heq hr
  rw [show t - 1 + 1 = t by omega] at hdvd hlt
  refine ⟨hdvd, hlt, fun C _ hC => ?_⟩
  have hd3 : 3 ≤ d := by have := ge_five_of_redei_legendre hd1 hRL; omega
  have hlin : ((2 ^ t * k : ℕ) : ℝ) ≤
      C * Real.sqrt (d : ℝ) * Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ)) :=
    (show ((2 ^ t * k : ℕ) : ℝ) ≤ (imagQuadClassNumber d hd : ℝ) by
      exact_mod_cast Nat.le_of_dvd (imagQuadClassNumber_pos hd) hdvd).trans (hC d hd hd3 hsq)
  have hsq_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hsq_le
  exact hsq_le

/-- **Uniform GRH Littlewood Coupling for Rédei–Legendre OPN Equations**:
under `ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber`, a single absolute constant
`C > 0` bounds `(2 ^ t * k)² ≤ C² * d * (log (log (4 * d + 16)))²` across all `Q, k, d, w`. -/
theorem opn_redei_legendre_grh_littlewood_bound
    (hGRH : Assumptions.ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Q k d w : ℕ}, 3 ≤ Q → Odd Q → Odd k → 3 ≤ k → ¬ (Q = 3 ∧ k = 5) →
        1 < d → Squarefree d → Q ^ k = 1 + d * w ^ 2 → RedeiLegendreSplit d →
        let t := (imagQuadRamifiedPrimes d).card
        ((2 ^ t * k : ℕ) : ℝ) ^ 2 ≤
          C ^ 2 * (d : ℝ) * (Real.log (Real.log ((4 * d + 16 : ℕ) : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := hGRH
  exact ⟨C, hC_pos, fun hQ3 hQ_odd hk_odd hk3 hne35 hd1 hsq heq hRL =>
    (opn_redei_legendre_unconditional_four_rank_and_growth hQ3 hQ_odd hk_odd hk3
      hne35 hd1 hsq heq hRL).2.2 C hC_pos hC⟩

/-- **OPN Lock B Specialization (`5 ≤ P.α`)**:
whenever the squarefree part `d_A` of `P.p ^ ((P.α + 1) / 2) - 1` satisfies `RedeiLegendreSplit d_A`,
`2 ^ t * k ∣ h(-d_A)` and `16 ^ t * k ^ 4 < 69 * d_A ^ 3`. -/
theorem opn_lock_b_redei_legendre_unconditional {n d_A w : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hd_A : 0 < d_A) (hsq : Squarefree d_A)
    (heq : P.p ^ ((P.α + 1) / 2) - 1 = d_A * w ^ 2) (hRL : RedeiLegendreSplit d_A) :
    let k := (P.α + 1) / 2
    let t := (imagQuadRamifiedPrimes d_A).card
    2 ^ t * k ∣ imagQuadClassNumber d_A hd_A ∧ 16 ^ t * k ^ 4 < 69 * d_A ^ 3 := by
  have hp2 := P.hp_prime.two_le
  have hp4 := P.hp4
  have hα4 := P.hα4
  have hd23 := opn_alpha_ge_five_dA_ge_23_unconditional P hα5 hd_A heq
  have heq' : P.p ^ ((P.α + 1) / 2) = 1 + d_A * w ^ 2 := by
    have := Nat.one_le_pow ((P.α + 1) / 2) P.p (by omega); omega
  obtain ⟨hdvd, hlt, _⟩ := opn_redei_legendre_unconditional_four_rank_and_growth
    (by omega) (Nat.odd_iff.mpr (by omega)) ⟨(P.α - 1) / 4, by omega⟩ (by omega)
    (by omega) (by omega) hsq heq' hRL
  exact ⟨hdvd, hlt⟩

/-- **OPN Non-Euler Specialization (`q ∈ P.m.primeFactors`, `¬(q = 3 ∧ e = 2)`)**:
whenever the squarefree part `d_q` of `q ^ (2 * e + 1) - 1` satisfies `RedeiLegendreSplit d_q`,
`2 ^ t * (2 * e + 1) ∣ h(-d_q)` and `16 ^ t * (2 * e + 1) ^ 4 < 69 * d_q ^ 3`. -/
theorem opn_non_euler_redei_legendre_unconditional {n q d_q w : ℕ} (P : OddPerfectParams n)
    (hq_mem : q ∈ P.m.primeFactors) (hd_q : 0 < d_q) (hsq : Squarefree d_q)
    (hne32 : ¬ (q = 3 ∧ P.m.factorization q = 2))
    (heq : q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w ^ 2)
    (hRL : RedeiLegendreSplit d_q) :
    let k := 2 * P.m.factorization q + 1
    let t := (imagQuadRamifiedPrimes d_q).card
    2 ^ t * k ∣ imagQuadClassNumber d_q hd_q ∧ 16 ^ t * k ^ 4 < 69 * d_q ^ 3 := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := (Nat.even_or_odd q).resolve_left fun h => by
    rcases Nat.dvd_of_mem_primeFactors hq_mem with ⟨u, hu⟩
    exact (Nat.not_even_iff_odd.mpr (odd_m_of_params_local P)) (hu ▸ h.mul_right u)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; rcases hq_odd with ⟨u, rfl⟩; omega
  have he_pos : 0 < P.m.factorization q :=
    hq_pr.factorization_pos_of_dvd (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
      (Nat.dvd_of_mem_primeFactors hq_mem)
  have hd23 := (opn_non_euler_all_dvd_classNumber_and_bounds P hq_mem hd_q hne32 heq).2.1
  have heq' : q ^ (2 * P.m.factorization q + 1) = 1 + d_q * w ^ 2 := by
    have := Nat.one_le_pow (2 * P.m.factorization q + 1) q (by omega); omega
  obtain ⟨hdvd, hlt, _⟩ := opn_redei_legendre_unconditional_four_rank_and_growth
    hq3 hq_odd ⟨P.m.factorization q, rfl⟩ (by omega)
    (fun ⟨h1, h2⟩ => hne32 ⟨h1, by omega⟩) (by omega) hsq heq' hRL
  exact ⟨hdvd, hlt⟩

private lemma d_ge_of_sixteen_pow_lt {t k d t₀ k₀ d₀ : ℕ}
    (h : 16 ^ t * k ^ 4 < 69 * d ^ 3) (ht : t₀ ≤ t) (hk : k₀ ≤ k)
    (hcmp : 69 * (d₀ - 1) ^ 3 ≤ 16 ^ t₀ * k₀ ^ 4) : d₀ ≤ d := by
  by_contra hlt
  have h1 : 16 ^ t₀ * k₀ ^ 4 ≤ 16 ^ t * k ^ 4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) (Nat.pow_le_pow_left hk 4)
  have h2 : 69 * d ^ 3 ≤ 69 * (d₀ - 1) ^ 3 :=
    Nat.mul_le_mul_left 69 (Nat.pow_le_pow_left (by omega) 3)
  omega

/-- **Explicit Arithmetic Lower-Bound Jumps** from `16 ^ t * k ^ 4 < 69 * d ^ 3` alone:
`t ≥ 3, k ≥ 5 → 34 ≤ d`; `t ≥ 3, k ≥ 7 → 53 ≤ d`; `t ≥ 4, k ≥ 3 → 43 ≤ d`;
`t ≥ 4, k ≥ 5 → 85 ≤ d` (surpasses the global `71` record); `t ≥ 4, k ≥ 7 → 132 ≤ d`. -/
theorem opn_redei_legendre_explicit_d_jumps {t k d : ℕ}
    (h : 16 ^ t * k ^ 4 < 69 * d ^ 3) :
    (3 ≤ t → 5 ≤ k → 34 ≤ d) ∧
    (3 ≤ t → 7 ≤ k → 53 ≤ d) ∧
    (4 ≤ t → 3 ≤ k → 43 ≤ d) ∧
    (4 ≤ t → 5 ≤ k → 85 ≤ d) ∧
    (4 ≤ t → 7 ≤ k → 132 ≤ d) :=
  ⟨fun ht hk => d_ge_of_sixteen_pow_lt h ht hk (by norm_num),
   fun ht hk => d_ge_of_sixteen_pow_lt h ht hk (by norm_num),
   fun ht hk => d_ge_of_sixteen_pow_lt h ht hk (by norm_num),
   fun ht hk => d_ge_of_sixteen_pow_lt h ht hk (by norm_num),
   fun ht hk => d_ge_of_sixteen_pow_lt h ht hk (by norm_num)⟩

/-! ### Block 3 — Direct `σ`-Digraph QR-Clique Trigger -/

private lemma legendreSym_pair_eq_one_of_sigma_even {p q e : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod4 : p % 4 = 1 ∨ q % 4 = 1) (hdvd : q ∣ σ 1 (p ^ (2 * e))) :
    legendreSym p (q : ℤ) = 1 ∧ legendreSym q (p : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨y, hy⟩ := (non_euler_sigma_edge_power_residue hp hq hq2 (even_two_mul e) hdvd).2.2.2 1
  have hpne0 : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hqp : legendreSym q (p : ℤ) = 1 :=
    (legendreSym.eq_one_iff q hpne0).mpr ⟨y, by simpa only [Int.cast_natCast, pow_one, sq] using hy.symm⟩
  have hrec : legendreSym p (q : ℤ) = legendreSym q (p : ℤ) := by
    rcases hmod4 with hp4 | hq4
    · exact (legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2).symm
    · exact legendreSym.quadratic_reciprocity_one_mod_four hq4 hp2
  exact ⟨hrec.trans hqp, hqp⟩

private lemma legendreSym_eq_one_of_forall_primeFactors {p m : ℕ} [Fact p.Prime]
    (hm : Squarefree m) (h : ∀ q ∈ m.primeFactors, legendreSym p (q : ℤ) = 1) :
    legendreSym p (m : ℤ) = 1 := by
  have hprod : (m : ℤ) = ∏ q ∈ m.primeFactors, (q : ℤ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
    push_cast; rfl
  rw [hprod]
  change (legendreSym.hom p) (∏ q ∈ m.primeFactors, (q : ℤ)) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun q hq => h q hq

/-- **Direct `σ`-Digraph QR-Clique Trigger into Rédei 4-Rank Amplification**:
if `d = a * b` is squarefree with `1 < a, 1 < b`, `Nat.Coprime a b`, `a ≡ b ≡ 1 [MOD 4]`,
one side consists entirely of primes `≡ 1 [MOD 4]` (ensuring symmetric quadratic reciprocity),
and every pair `(p, q) ∈ a.primeFactors × b.primeFactors` is connected by an even-exponent
`σ`-edge in either direction, then `(b / p) = 1` for all `p ∣ a`, `(a / q) = 1` for all `q ∣ b`,
`RedeiLegendreSplit d` holds, and `2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d _`. -/
theorem opn_sigma_qr_clique_triggers_redei_four_rank {d a b : ℕ}
    (hsq : Squarefree d) (hab : d = a * b) (ha1 : 1 < a) (hb1 : 1 < b)
    (hcop : Nat.Coprime a b) (ha4 : a % 4 = 1) (hb4 : b % 4 = 1)
    (hmod4 : (∀ p ∈ a.primeFactors, p % 4 = 1) ∨ (∀ q ∈ b.primeFactors, q % 4 = 1))
    (hedges : ∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors,
      (∃ e : ℕ, q ∣ σ 1 (p ^ (2 * e))) ∨ (∃ e : ℕ, p ∣ σ 1 (q ^ (2 * e)))) :
    (∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1) ∧
    (∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1) ∧
    RedeiLegendreSplit d ∧
    2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by nlinarith) := by
  obtain ⟨_, ha_sqf, hb_sqf⟩ := Nat.squarefree_mul_iff.mp (hab ▸ hsq)
  have hpair : ∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors,
      ∀ [Fact p.Prime] [Fact q.Prime],
        legendreSym p (q : ℤ) = 1 ∧ legendreSym q (p : ℤ) = 1 := by
    intro p hp q hq _ _
    have hp_pr : p.Prime := Fact.out
    have hq_pr : q.Prime := Fact.out
    have hp2 : p ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hp; omega
    have hq2 : q ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
    have hpq : p ≠ q := by
      rintro rfl
      exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
    have hpq4 : p % 4 = 1 ∨ q % 4 = 1 := hmod4.elim (fun h => Or.inl (h p hp)) (fun h => Or.inr (h q hq))
    rcases hedges p hp q hq with ⟨e, hdvd⟩ | ⟨e, hdvd⟩
    · exact legendreSym_pair_eq_one_of_sigma_even hp2 hq2 hpq hpq4 hdvd
    · exact (legendreSym_pair_eq_one_of_sigma_even hq2 hp2 hpq.symm hpq4.symm hdvd).symm
  have hba : ∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1 := by
    intro p hp _
    refine legendreSym_eq_one_of_forall_primeFactors hb_sqf fun q hq => ?_
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    exact (hpair p hp q hq).1
  have hab_leg : ∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1 := by
    intro q hq _
    refine legendreSym_eq_one_of_forall_primeFactors ha_sqf fun p hp => ?_
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (hpair p hp q hq).2
  exact ⟨hba, hab_leg, Or.inr ⟨a, b, hab, ha1, hb1, ha4, hb4, hba, hab_leg⟩,
    imagQuad_two_pow_ramified_dvd_of_qr_splitting hsq hab ha1 hb1 hcop ha4 hb4 hba hab_leg⟩

/-- **OPN `σ`-Digraph QR-Clique Amplification**:
on any OPN `P : OddPerfectParams n`, a bipartite non-Euler `σ`-digraph clique between the prime
factors of `a` and `b` (`d = a * b`) directly triggers `2 ^ t * k ∣ h(-d)` and
`16 ^ t * k ^ 4 < 69 * d ^ 3` for every associated equation `Q ^ k = 1 + d * w ^ 2`. -/
theorem opn_sigma_digraph_qr_clique_mul_k_dvd {n Q k d w a b : ℕ}
    (P : OddPerfectParams n)
    (hQ3 : 3 ≤ Q) (hQ_odd : Odd Q) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hne35 : ¬ (Q = 3 ∧ k = 5)) (heq : Q ^ k = 1 + d * w ^ 2)
    (hsq : Squarefree d) (hab : d = a * b) (ha1 : 1 < a) (hb1 : 1 < b)
    (hcop : Nat.Coprime a b) (ha4 : a % 4 = 1) (hb4 : b % 4 = 1)
    (hmod4 : (∀ p ∈ a.primeFactors, p % 4 = 1) ∨ (∀ q ∈ b.primeFactors, q % 4 = 1))
    (hpa : P.p ∉ a.primeFactors) (hpb : P.p ∉ b.primeFactors)
    (hedges : ∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors,
      sigmaEdge n p q ∨ sigmaEdge n q p) :
    let t := (imagQuadRamifiedPrimes d).card
    2 ^ t * k ∣ imagQuadClassNumber d (by nlinarith) ∧ 16 ^ t * k ^ 4 < 69 * d ^ 3 := by
  have hedges' : ∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors,
      (∃ e : ℕ, q ∣ σ 1 (p ^ (2 * e))) ∨ (∃ e : ℕ, p ∣ σ 1 (q ^ (2 * e))) := by
    intro p hp q hq
    rcases hedges p hp q hq with hdir | hdir
    · obtain ⟨e, he⟩ := even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hp)
        (fun h => hpa (h ▸ hp))
      exact Or.inl ⟨e, by simpa only [he, two_mul] using hdir.2.2⟩
    · obtain ⟨e, he⟩ := even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hq)
        (fun h => hpb (h ▸ hq))
      exact Or.inr ⟨e, by simpa only [he, two_mul] using hdir.2.2⟩
  have hRL := (opn_sigma_qr_clique_triggers_redei_four_rank hsq hab ha1 hb1 hcop ha4 hb4
    hmod4 hedges').2.2.1
  obtain ⟨hdvd, hlt, _⟩ := opn_redei_legendre_unconditional_four_rank_and_growth
    hQ3 hQ_odd hk_odd hk3 hne35 (by nlinarith) hsq heq hRL
  exact ⟨hdvd, hlt⟩

/-! ### Block 4 — Anti-Spoof & Concrete Witness Certificate -/

/-- **Concrete Unconditional Witness & Descartes Anti-Spoof Certificate**:
- `4 ∣ h(-p)` for `p ∈ {17, 41, 73, 89, 97}` (1 line each, **zero manual ternary solutions**!),
- `8 ∣ h(-145)` via QR-splitting `145 = 5 * 29` (zero manual ternary solution!), and
- Descartes spoof filter: `13^3 - 1 = 61 * 6^2`, `61 % 8 = 5 ≠ 1`, `¬ RedeiLegendreSplit 61`,
  and `¬ Nat.Prime 22021`. -/
theorem descartes_and_redei_legendre_filter :
    4 ∣ imagQuadClassNumber 17 (by decide) ∧
    4 ∣ imagQuadClassNumber 41 (by decide) ∧
    4 ∣ imagQuadClassNumber 73 (by decide) ∧
    4 ∣ imagQuadClassNumber 89 (by decide) ∧
    4 ∣ imagQuadClassNumber 97 (by decide) ∧
    8 ∣ imagQuadClassNumber 145 (by decide) ∧
    13 ^ 3 - 1 = 61 * 6 ^ 2 ∧
    61 % 8 = 5 ∧ 61 % 8 ≠ 1 ∧ ¬ RedeiLegendreSplit 61 ∧
    ¬ Nat.Prime 22021 := by
  have hsq145 : Squarefree 145 := Nat.squarefree_mul_iff.mpr
    ⟨by decide, (by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 29).squarefree⟩
  have hc145 : (imagQuadRamifiedPrimes 145).card = 3 := by
    simp only [imagQuadRamifiedPrimes, ↓reduceIte]
    rw [show (145 : ℕ) = 5 * 29 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 29).primeFactors]
    decide
  have h8_145 : 8 ∣ imagQuadClassNumber 145 (by decide) := by
    have h := imagQuad_two_pow_ramified_dvd_of_qr_splitting (d := 145) (a := 5) (b := 29)
      hsq145 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun p hp _ => by
        rw [(by decide : Nat.Prime 5).primeFactors, Finset.mem_singleton] at hp
        subst hp; norm_num)
      (fun q hq _ => by
        rw [(by decide : Nat.Prime 29).primeFactors, Finset.mem_singleton] at hq
        subst hq; norm_num)
    rwa [hc145] at h
  have hnot61 : ¬ RedeiLegendreSplit 61 := by
    rintro (⟨_, h8⟩ | ⟨a, b, hab, ha1, hb1, _, _, _, _⟩)
    · have h61 : 61 ∈ (61 : ℕ).primeFactors := by
        rw [(by decide : Nat.Prime 61).primeFactors]; exact Finset.mem_singleton_self 61
      rcases h8 61 h61 with h | h <;> omega
    · rcases (by decide : Nat.Prime 61).eq_one_or_self_of_dvd a ⟨b, hab⟩ with rfl | rfl <;> nlinarith
  have h22021 : ¬ Nat.Prime 22021 := fun h => by
    rcases h.eq_one_or_self_of_dvd 61 ⟨361, by decide⟩ with h1 | h1 <;> omega
  exact ⟨imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one (by decide) (by decide),
    imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one (by decide) (by decide),
    imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one (by decide) (by decide),
    imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one (by decide) (by decide),
    imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one (by decide) (by decide),
    h8_145, by decide, by decide, by decide, hnot61, h22021⟩

end Strategy.Proofs
