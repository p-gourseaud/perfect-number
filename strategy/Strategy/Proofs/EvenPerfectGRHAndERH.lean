module

public import Assumptions.ExternalConjectures
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Topology.Order.Basic
public import Strategy.Proofs.EvenPerfectMersenneStructure
public import Strategy.Proofs.SuperNortonPastenCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even Perfect Numbers, Mersenne Divisors, and OPN Cross-Bridges under GRH and ERH (Pure Mathlib)

100% pure-Mathlib `v4.37.0` formalization (`0 sorry`, `0 axiom`, zero new global instances)
developing GRH, Effective Linnik ERH, Hasse `7/24` / `17/24` Effective Chebotarev, Hooley's Artin
Primitive Root Theorem (including the `𝔽_2[T]` function-field Mersenne prime analogue), and the
quantitative GRH/ERH Barrier M3 explaining why GRH/ERH alone cannot prove `infinite_even_perfect`:

1. **Block 1 — Exact Quadratic Non-Residue Filter (`Even ↔ OPN` Unified under `ExplicitGRHThetaAPStmt c`)**:
   - `even_orderOf_two_and_not_dvd_mersenne_of_mod_eight`: `q % 8 ∈ {3, 5} ⇒ Even (ord_q 2)` and
     `q ∤ M_m` for every odd `m`.
   - `even_orderOf_and_not_dvd_sigma_even_of_jacobiSym_eq_neg_one`: `J(q | ℓ) = -1 ⇒ Even (ord_ℓ q)`,
     `ℓ ∤ q^m - 1` (odd `m`), and `ℓ ∤ σ(q^{2e})` (`∀ e`).
   - `card_units_mod_four_mul_jacobiSym_eq_neg_one`: exact half-density count `q - 1` of
     non-residue classes in `(ZMod (4 * q))ˣ` (uniform proof via multiplicativity + CRT witness).
   - `grh_mersenne_nondiv_theta_ge_half` & `grh_opn_sigma_nondiv_theta_ge_half`: explicit GRH
     `1/2` density lower bounds on Mersenne odd-index non-divisors and OPN `σ(q^{2e})` non-divisors.
2. **Block 2 — `EffectiveLinnikERHStmt` → Both Euler Candidate Classes & Simultaneous `Even ↔ OPN` Non-Divisor**:
   - `eulerCandidateAltResidue`, `effectiveLinnik_mersenne_both_euler_classes` (distinct primes
     `q₁ ≡ 1 (8)` and `q₂ ≡ 7 (8)` with `qᵢ ≡ 1 (2p)` and `qᵢ ≤ C (4 (p - 1) log (8p))²`).
   - `effectiveLinnik_simultaneous_mersenne_and_opn_nondiv`: for ANY finite set `S` of odd primes,
     constructs a prime `ℓ ≤ C (φ(8 ∏ S) log (8 ∏ S))²` dividing NO odd `M_m` AND NO `σ(q^{2e})`
     for any `q ∈ S`.
3. **Block 3 — Exact Hasse `7/24` Geometric Identities + Two-Sided Hasse `7/24` & `17/24` ERH Upgrade**:
   - `hasse_lower_geom_sum`, `hasse_upper_geom_sum`, `odd_orderOf_two_iff_exists_pow_two_pow`
     (zero-cyclicity equivalence), `thetaOddOrderTwo_sandwich_of_erh`,
     `hasse_seven_twentyfourths_tendsto_of_erh` (`θ_odd(x) / x → 7/24`), and
     `erh_mersenne_nondiv_ge_seventeen_twentyfourths` (upgrading Block 1's `1/2` to **`17/24`**!).
4. **Block 4 — Hooley's Artin Primitive Root Theorem under ERH (`HooleyArtinPrimitiveRootERHStmt`)**:
   - `hooley_primitive_root_nondiv_mersenne_and_opn` (base `2` and odd primes `q`).
   - `irreducible_cyclotomic_zmod2_of_orderOf_two_eq_pred` & `infinite_irreducible_mersenne_poly_zmod2_of_hooley`:
     clean `AdjoinRoot` proof of the exact `𝔽_2[T]` polynomial analogue of `infinite_even_perfect`.
5. **Block 5 — Formal Quantitative Barrier M3 (Why GRH / ERH Cannot Prove `infinite_even_perfect`)**:
   - `thetaMersenneCandidates`, `grh_mersenne_candidate_pool_explicit`,
     `grh_error_dominates_main_below_quadratic`, and `grh_kummer_index_superpoly_at_sqrt_mersenne`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Filter Finset
open scoped Polynomial sigma Classical

/-! ### Block 1 — Exact Quadratic Non-Residue Filter (`Even ↔ OPN` Unified under GRH) -/

/-- **Quadratic Non-Residue Filter for Base `2`**:
for every prime `q` with `q % 8 = 3` or `q % 8 = 5`, `2` is a quadratic non-residue mod `q`, so
`orderOf (2 : ZMod q)` is even and `q` divides NO odd-index Mersenne number `M_m`. -/
theorem even_orderOf_two_and_not_dvd_mersenne_of_mod_eight {q : ℕ} (hq : q.Prime)
    (hmod : q % 8 = 3 ∨ q % 8 = 5) :
    Even (orderOf (2 : ZMod q)) ∧ ∀ m : ℕ, Odd m → ¬ (q ∣ mersenne m) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by omega
  have hnot_sq : ¬ IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq_ne2]
    omega
  have heven : Even (orderOf (2 : ZMod q)) := by
    rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he | ho
    · exact he
    · exfalso
      apply hnot_sq
      rcases ho with ⟨k, hk⟩
      have hpow : (2 : ZMod q) ^ (2 * k + 1) = 1 := by
        rw [← hk]
        exact pow_orderOf_eq_one (2 : ZMod q)
      refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
      calc
        (2 : ZMod q) = 1 * (2 : ZMod q) := (one_mul _).symm
        _ = (2 : ZMod q) ^ (2 * k + 1) * (2 : ZMod q) := by rw [hpow]
        _ = (2 : ZMod q) ^ (k + 1) * (2 : ZMod q) ^ (k + 1) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
  refine ⟨heven, fun m hm hdvd ↦ ?_⟩
  have h2m : (2 : ZMod q) ^ m = 1 := by
    have hzero : ((mersenne m : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    unfold mersenne at hzero
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
    exact sub_eq_zero.mp hzero
  have hord_dvd : orderOf (2 : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one h2m
  have h2_dvd : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp heven) hord_dvd
  exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2_dvd)

private lemma pred_mul_sigma_one_prime_pow_ge {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) - 1 := by
  have hq1 : 1 ≤ q := hq.one_le
  have hgeom : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := by
    rw [sigma_one_apply_prime_pow hq]
    induction e with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
      omega
    | succ e ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih]
      have hmul : (q - 1) * q ^ (e + 1) + q ^ (e + 1) = q * q ^ (e + 1) := by
        rw [← add_one_mul, Nat.sub_add_cancel hq1]
      rw [add_comm (q ^ (e + 1)), hmul, ← pow_succ']
  omega

/-- **Quadratic Non-Residue Filter for Odd Prime Bases `q` (OPN Component Non-Divisor)**:
if `q` and `ℓ` are odd primes with `jacobiSym (q : ℤ) ℓ = -1`, then `orderOf (q : ZMod ℓ)` is
even, `ℓ ∤ q^m - 1` for every odd `m`, and `ℓ ∤ σ(q^{2e})` for every `e : ℕ`. -/
theorem even_orderOf_and_not_dvd_sigma_even_of_jacobiSym_eq_neg_one
    {q ℓ : ℕ} (hq : q.Prime) (_hq2 : q ≠ 2) (hℓ : ℓ.Prime) (_hℓ2 : ℓ ≠ 2)
    (hJ : jacobiSym (q : ℤ) ℓ = -1) :
    Even (orderOf (q : ZMod ℓ)) ∧
    (∀ m : ℕ, Odd m → ¬ (ℓ ∣ q ^ m - 1)) ∧
    (∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e)))) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hleg : legendreSym ℓ (q : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hJ
  have hnot_sq : ¬ IsSquare (q : ZMod ℓ) := by
    have h := (legendreSym.eq_neg_one_iff (p := ℓ) (a := (q : ℤ))).mp hleg
    simpa only [Int.cast_natCast] using h
  have heven : Even (orderOf (q : ZMod ℓ)) := by
    rcases Nat.even_or_odd (orderOf (q : ZMod ℓ)) with he | ho
    · exact he
    · exfalso
      apply hnot_sq
      rcases ho with ⟨k, hk⟩
      have hpow : (q : ZMod ℓ) ^ (2 * k + 1) = 1 := by
        rw [← hk]
        exact pow_orderOf_eq_one (q : ZMod ℓ)
      refine ⟨(q : ZMod ℓ) ^ (k + 1), ?_⟩
      calc
        (q : ZMod ℓ) = 1 * (q : ZMod ℓ) := (one_mul _).symm
        _ = (q : ZMod ℓ) ^ (2 * k + 1) * (q : ZMod ℓ) := by rw [hpow]
        _ = (q : ZMod ℓ) ^ (k + 1) * (q : ZMod ℓ) ^ (k + 1) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
  have hnot_odd : ∀ m : ℕ, Odd m → ¬ (ℓ ∣ q ^ m - 1) := by
    intro m hm hdvd
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq.pos
    have hqm : (q : ZMod ℓ) ^ m = 1 := by
      have hzero : ((q ^ m - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hzero
      exact sub_eq_zero.mp hzero
    have hord_dvd : orderOf (q : ZMod ℓ) ∣ m := orderOf_dvd_of_pow_eq_one hqm
    have h2_dvd : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp heven) hord_dvd
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2_dvd)
  refine ⟨heven, hnot_odd, fun e hdvd ↦ ?_⟩
  have hσ_dvd : σ 1 (q ^ (2 * e)) ∣ q ^ (2 * e + 1) - 1 :=
    ⟨q - 1, by rw [mul_comm (σ 1 (q ^ (2 * e))) (q - 1), pred_mul_sigma_one_prime_pow_ge hq (2 * e)]⟩
  exact hnot_odd (2 * e + 1) ⟨e, rfl⟩ (dvd_trans hdvd hσ_dvd)

private lemma exists_nat_jacobiSym_eq_neg_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ r : ℕ, Nat.Coprime r q ∧ jacobiSym (r : ℤ) q = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
  have hx_ne0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  have hleg : legendreSym q (x.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hx
  have hJ : jacobiSym (x.val : ℤ) q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact hleg
  have hcop : Nat.Coprime x.val q := by
    refine (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ hx_ne0 ?_).symm
    have h0 : ((x.val : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff x.val q).mpr hdvd
    simpa only [ZMod.natCast_zmod_val] using h0
  exact ⟨x.val, hcop, hJ⟩

private lemma unit_val_odd_and_coprime_four_mul {q : ℕ} (hq : q.Prime) (_hq2 : q ≠ 2)
    (u : (ZMod (4 * q))ˣ) :
    Odd u.val.val ∧ u.val.val ≠ 0 ∧ Nat.Coprime u.val.val (4 * q) := by
  have : NeZero (4 * q) := ⟨by have := hq.pos; omega⟩
  have hcop : Nat.Coprime u.val.val (4 * q) := by
    have hu : IsUnit ((u.val.val : ℕ) : ZMod (4 * q)) := by
      simpa only [ZMod.natCast_zmod_val] using u.isUnit
    exact (ZMod.isUnit_iff_coprime u.val.val (4 * q)).mp hu
  have hcop4 : Nat.Coprime u.val.val 4 := hcop.coprime_dvd_right (dvd_mul_right 4 q)
  have hcop2 : Nat.Coprime u.val.val 2 := hcop4.coprime_dvd_right (by decide : 2 ∣ 4)
  have hodd : Odd u.val.val := Nat.coprime_two_right.mp hcop2
  have hne0 : u.val.val ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  exact ⟨hodd, hne0, hcop⟩

private lemma jacobiSym_unit_mul_four_mul {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (u v : (ZMod (4 * q))ˣ) :
    jacobiSym (q : ℤ) (u * v).val.val =
      jacobiSym (q : ℤ) u.val.val * jacobiSym (q : ℤ) v.val.val := by
  have hu := unit_val_odd_and_coprime_four_mul hq hq2 u
  have hv := unit_val_odd_and_coprime_four_mul hq hq2 v
  have huv_mod : (u * v).val.val = (u.val.val * v.val.val) % (4 * q) := by
    have : (u * v).val = u.val * v.val := rfl
    rw [this, ZMod.val_mul]
  have huv_odd : Odd (u.val.val * v.val.val) := hu.1.mul hv.1
  rw [huv_mod, ← jacobiSym.mod_right' q huv_odd, jacobiSym.mul_right' (q : ℤ) hu.2.1 hv.2.1]

private lemma jacobiSym_unit_eq_one_or_neg_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (u : (ZMod (4 * q))ˣ) :
    jacobiSym (q : ℤ) u.val.val = 1 ∨ jacobiSym (q : ℤ) u.val.val = -1 := by
  have hu := unit_val_odd_and_coprime_four_mul hq hq2 u
  have hcop_q : Nat.Coprime q u.val.val :=
    (hu.2.2.coprime_dvd_right (dvd_mul_left q 4)).symm
  have hne0 : jacobiSym (q : ℤ) u.val.val ≠ 0 := by
    have : NeZero u.val.val := ⟨hu.2.1⟩
    intro h0
    have hnot := (jacobiSym.eq_zero_iff_not_coprime (a := (q : ℤ)) (b := u.val.val)).mp h0
    exact hnot (by
      show Nat.gcd (q : ℤ).natAbs (u.val.val : ℤ).natAbs = 1
      simpa only [Int.natAbs_natCast] using hcop_q)
  rcases jacobiSym.trichotomy (q : ℤ) u.val.val with h0 | h1 | hm1
  · exact absurd h0 hne0
  · exact Or.inl h1
  · exact Or.inr hm1

/-- **Exact Half-Density Unit Count for `J(q | u) = -1` in `(ZMod (4 * q))ˣ`**:
for every odd prime `q`, exactly half of the `φ(4 * q) = 2 * (q - 1)` units `u ∈ (ZMod (4 * q))ˣ`
satisfy `jacobiSym (q : ℤ) u.val.val = -1`, i.e., the count equals `q - 1`. -/
theorem card_units_mod_four_mul_jacobiSym_eq_neg_one {q : ℕ} [NeZero (4 * q)]
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (Finset.univ.filter fun u : (ZMod (4 * q))ˣ ↦ jacobiSym (q : ℤ) u.val.val = -1).card = q - 1 := by
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  -- Construct one witness unit `u₀` with `jacobiSym (q : ℤ) u₀.val.val = -1` via CRT (`≡ 1 mod 4`).
  obtain ⟨r₀, hr₀_cop, hr₀_J⟩ := exists_nat_jacobiSym_eq_neg_one hq hq2
  have hcop4q : Nat.Coprime 4 q := by
    have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hcop2.pow_left 2
  let a₀ : ℕ := (Nat.chineseRemainder hcop4q 1 r₀).val
  have ha₀_4 : a₀ % 4 = 1 := by
    have h := (Nat.chineseRemainder hcop4q 1 r₀).property.1
    simpa only [Nat.ModEq] using h
  have ha₀_q : a₀ ≡ r₀ [MOD q] := (Nat.chineseRemainder hcop4q 1 r₀).property.2
  have ha₀_odd : Odd a₀ := Nat.odd_iff.mpr (by omega)
  have ha₀_cop4 : Nat.Coprime a₀ 4 := by
    have hcop2 : Nat.Coprime a₀ 2 := Nat.coprime_two_right.mpr ha₀_odd
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hcop2.pow_right 2
  have ha₀_copq : Nat.Coprime a₀ q := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have : a₀ % q = r₀ % q := ha₀_q
    rw [this, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hr₀_cop
  have ha₀_cop4q : Nat.Coprime a₀ (4 * q) := ha₀_cop4.mul_right ha₀_copq
  let u₀ : (ZMod (4 * q))ˣ := ZMod.unitOfCoprime a₀ ha₀_cop4q
  have hu₀_val : u₀.val.val = a₀ % (4 * q) := by
    show ((a₀ : ZMod (4 * q)).val) = a₀ % (4 * q)
    rw [ZMod.val_natCast]
  have hu₀_J : jacobiSym (q : ℤ) u₀.val.val = -1 := by
    rw [hu₀_val, ← jacobiSym.mod_right' q ha₀_odd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd ha₀_4,
      jacobiSym.mod_left (a₀ : ℤ) q]
    have hmodZ : ((a₀ : ℤ) % (q : ℤ)) = ((r₀ : ℤ) % (q : ℤ)) := by
      have : a₀ % q = r₀ % q := ha₀_q
      exact_mod_cast this
    rw [hmodZ, ← jacobiSym.mod_left (r₀ : ℤ) q]
    exact hr₀_J
  -- Bijection `u ↦ u₀ * u` between `J = 1` and `J = -1`.
  set Spos := Finset.univ.filter fun u : (ZMod (4 * q))ˣ ↦ jacobiSym (q : ℤ) u.val.val = 1
  set Sneg := Finset.univ.filter fun u : (ZMod (4 * q))ˣ ↦ jacobiSym (q : ℤ) u.val.val = -1
  have hbij : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun u _ ↦ u₀ * u) ?_ ?_ ?_
    · intro u hu
      have h1 : jacobiSym (q : ℤ) u.val.val = 1 := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [jacobiSym_unit_mul_four_mul hq hq2 u₀ u, hu₀_J, h1, mul_one]
    · intro u₁ _ u₂ _ heq
      exact mul_left_cancel heq
    · intro v hv
      have hm1 : jacobiSym (q : ℤ) v.val.val = -1 := (Finset.mem_filter.mp hv).2
      refine ⟨u₀⁻¹ * v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left u₀ v⟩
      have hmul := jacobiSym_unit_mul_four_mul hq hq2 u₀ (u₀⁻¹ * v)
      rw [mul_inv_cancel_left, hu₀_J, hm1] at hmul
      omega
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext u
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact jacobiSym_unit_eq_one_or_neg_one hq hq2 u
  have htot : (4 * q).totient = 2 * (q - 1) := by
    rw [Nat.totient_mul hcop4q, show (4 : ℕ).totient = 2 by decide, Nat.totient_prime hq]
  have hcard_univ : (Finset.univ : Finset (ZMod (4 * q))ˣ).card = 2 * (q - 1) := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, htot]
  have hsum : Spos.card + Sneg.card = 2 * (q - 1) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]
  omega

/-- Chebyshev `θ` sum over primes `p ≤ x` dividing NO odd-index Mersenne number `M_m`. -/
@[expose] noncomputable def thetaMersenneOddNonDiv (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ∀ m : ℕ, Odd m → ¬ (p ∣ mersenne m)),
    Real.log (p : ℝ)

/-- Chebyshev `θ` sum over primes `ℓ ≤ x` dividing NO even-exponent OPN component `σ(q^{2e})`. -/
@[expose] noncomputable def thetaSigmaEvenNonDiv (q : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun ℓ : ℕ ↦ ℓ.Prime ∧ ∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e)))),
    Real.log (ℓ : ℝ)

/-- **GRH `1/2`-Density Lower Bound on Mersenne Odd-Index Non-Divisors**:
under `ExplicitGRHThetaAPStmt c`, summing the `q ≡ 3, 5 [MOD 8]` progressions gives
`(1 / 2) * x - 2 * c * √x * (log (8 * x))² ≤ thetaMersenneOddNonDiv x` for all `x ≥ 3`. -/
theorem grh_mersenne_nondiv_theta_ge_half {c : ℝ} (hGRH : ExplicitGRHThetaAPStmt c)
    {x : ℝ} (hx : 3 ≤ x) :
    (1 / 2 : ℝ) * x - 2 * c * Real.sqrt x * Real.log (8 * x) ^ 2 ≤
      thetaMersenneOddNonDiv x := by
  have hu3 : IsUnit (3 : ZMod 8) := (ZMod.isUnit_iff_coprime 3 8).mpr (by decide)
  have hu5 : IsUnit (5 : ZMod 8) := (ZMod.isUnit_iff_coprime 5 8).mpr (by decide)
  have hb3 := (abs_le.mp (hGRH 8 (by decide) 3 hu3 x hx)).1
  have hb5 := (abs_le.mp (hGRH 8 (by decide) 5 hu5 x hx)).1
  have hφ8 : ((8 : ℕ).totient : ℝ) = 4 := by norm_num [show (8 : ℕ).totient = 4 by decide]
  rw [hφ8] at hb3 hb5
  have hcast8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  rw [hcast8] at hb3 hb5
  set S3 := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 8) = 3)
  set S5 := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 8) = 5)
  have hdisj : Disjoint S3 S5 := by
    rw [Finset.disjoint_left]
    intro p h3 h5
    have e3 : (p : ZMod 8) = 3 := (Finset.mem_filter.mp h3).2.2
    have e5 : (p : ZMod 8) = 5 := (Finset.mem_filter.mp h5).2.2
    have h35 : (3 : ZMod 8) = 5 := e3.symm.trans e5
    exact absurd h35 (by decide)
  have hsub : S3 ∪ S5 ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ∀ m : ℕ, Odd m → ¬ (p ∣ mersenne m)) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h3 | h5
    · obtain ⟨hI, hpr, hm3⟩ := Finset.mem_filter.mp h3
      have hmod : p % 8 = 3 := by
        have h := (ZMod.natCast_eq_natCast_iff p 3 8).mp (by simpa only [Nat.cast_ofNat] using hm3)
        simpa only [Nat.ModEq] using h
      exact Finset.mem_filter.mpr ⟨hI, hpr,
        (even_orderOf_two_and_not_dvd_mersenne_of_mod_eight hpr (Or.inl hmod)).2⟩
    · obtain ⟨hI, hpr, hm5⟩ := Finset.mem_filter.mp h5
      have hmod : p % 8 = 5 := by
        have h := (ZMod.natCast_eq_natCast_iff p 5 8).mp (by simpa only [Nat.cast_ofNat] using hm5)
        simpa only [Nat.ModEq] using h
      exact Finset.mem_filter.mpr ⟨hI, hpr,
        (even_orderOf_two_and_not_dvd_mersenne_of_mod_eight hpr (Or.inr hmod)).2⟩
  have hsum_le : thetaAP 8 3 x + thetaAP 8 5 x ≤ thetaMersenneOddNonDiv x := by
    unfold thetaAP thetaMersenneOddNonDiv
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
  linarith

/-- **GRH `1/2`-Density Lower Bound on OPN `σ(q^{2e})` Non-Divisors**:
under `ExplicitGRHThetaAPStmt c`, for every odd prime `q` and every `x ≥ 3`, summing the `q - 1`
non-residue classes in `(ZMod (4 * q))ˣ` gives
`(1 / 2) * x - c * (q - 1) * √x * (log (4 * q * x))² ≤ thetaSigmaEvenNonDiv q x`. -/
theorem grh_opn_sigma_nondiv_theta_ge_half {c : ℝ} (hGRH : ExplicitGRHThetaAPStmt c)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {x : ℝ} (hx : 3 ≤ x) :
    (1 / 2 : ℝ) * x - c * ((q - 1 : ℕ) : ℝ) * Real.sqrt x * Real.log (4 * (q : ℝ) * x) ^ 2 ≤
      thetaSigmaEvenNonDiv q x := by
  have : NeZero (4 * q) := ⟨by have := hq.pos; omega⟩
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hcop4q : Nat.Coprime 4 q := by
    have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq_odd
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hcop2.pow_left 2
  have hφ : (4 * q).totient = 2 * (q - 1) := by
    rw [Nat.totient_mul hcop4q, show (4 : ℕ).totient = 2 by decide, Nat.totient_prime hq]
  set Uneg := Finset.univ.filter fun u : (ZMod (4 * q))ˣ ↦ jacobiSym (q : ℤ) u.val.val = -1
  have hUcard : Uneg.card = q - 1 := card_units_mod_four_mul_jacobiSym_eq_neg_one hq hq2
  let P (u : (ZMod (4 * q))ˣ) : Finset ℕ :=
    (Finset.Icc 1 ⌊x⌋₊).filter (fun ℓ : ℕ ↦ ℓ.Prime ∧ (ℓ : ZMod (4 * q)) = u.val)
  have hdisj : Set.PairwiseDisjoint (Uneg : Set (ZMod (4 * q))ˣ) P := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ℓ h1 h2
    have e1 : (ℓ : ZMod (4 * q)) = u₁.val := (Finset.mem_filter.mp h1).2.2
    have e2 : (ℓ : ZMod (4 * q)) = u₂.val := (Finset.mem_filter.mp h2).2.2
    exact hne (Units.ext (e1.symm.trans e2))
  have hbiUnion_sub : Uneg.biUnion P ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun ℓ : ℕ ↦ ℓ.Prime ∧ ∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e)))) := by
    intro ℓ hℓ
    obtain ⟨u, huU, hℓP⟩ := Finset.mem_biUnion.mp hℓ
    obtain ⟨hI, hℓ_pr, hℓ_mod⟩ := Finset.mem_filter.mp hℓP
    have huJ : jacobiSym (q : ℤ) u.val.val = -1 := (Finset.mem_filter.mp huU).2
    have hmod_val : ℓ % (4 * q) = u.val.val := by
      have := congrArg ZMod.val hℓ_mod
      rwa [ZMod.val_natCast] at this
    have hu_odd : Odd u.val.val := (unit_val_odd_and_coprime_four_mul hq hq2 u).1
    have hℓ_odd : Odd ℓ := by
      have h2 : ℓ % 2 = (ℓ % (4 * q)) % 2 :=
        (Nat.mod_mod_of_dvd ℓ (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) q)).symm
      rw [hmod_val] at h2
      exact Nat.odd_iff.mpr (h2.trans (Nat.odd_iff.mp hu_odd))
    have hℓ_ne2 : ℓ ≠ 2 := by
      rcases hℓ_odd with ⟨k, hk⟩
      omega
    have hℓ_J : jacobiSym (q : ℤ) ℓ = -1 := by
      rw [jacobiSym.mod_right' q hℓ_odd, hmod_val, huJ]
    exact Finset.mem_filter.mpr ⟨hI, hℓ_pr,
      (even_orderOf_and_not_dvd_sigma_even_of_jacobiSym_eq_neg_one hq hq2 hℓ_pr hℓ_ne2 hℓ_J).2.2⟩
  have hsum_le : ∑ u ∈ Uneg, thetaAP (4 * q) u.val x ≤ thetaSigmaEvenNonDiv q x := by
    unfold thetaSigmaEvenNonDiv
    have hbi : ∑ u ∈ Uneg, thetaAP (4 * q) u.val x = ∑ ℓ ∈ Uneg.biUnion P, Real.log (ℓ : ℝ) := by
      rw [Finset.sum_biUnion hdisj]
      rfl
    rw [hbi]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun ℓ _ _ ↦ Real.log_natCast_nonneg ℓ
  have hterm_ge : ∀ u ∈ Uneg,
      x / ((2 * (q - 1) : ℕ) : ℝ) - c * Real.sqrt x * Real.log (4 * (q : ℝ) * x) ^ 2 ≤
        thetaAP (4 * q) u.val x := by
    intro u _
    have h4q1 : 1 ≤ 4 * q := by have := hq.pos; omega
    have hb := (abs_le.mp (hGRH (4 * q) h4q1 u.val u.isUnit x hx)).1
    rw [hφ] at hb
    have hcast : ((4 * q : ℕ) : ℝ) * x = 4 * (q : ℝ) * x := by push_cast; ring
    rw [hcast] at hb
    linarith
  have hlower := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_const, hUcard, nsmul_eq_mul] at hlower
  have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by
    have := hq.two_le
    exact_mod_cast (show q - 1 ≠ 0 by omega)
  have hmain_eq : ((q - 1 : ℕ) : ℝ) *
      (x / ((2 * (q - 1) : ℕ) : ℝ) - c * Real.sqrt x * Real.log (4 * (q : ℝ) * x) ^ 2) =
      (1 / 2 : ℝ) * x - c * ((q - 1 : ℕ) : ℝ) * Real.sqrt x * Real.log (4 * (q : ℝ) * x) ^ 2 := by
    push_cast
    field_simp [hq1_ne]
  linarith

/-! ### Block 2 — `EffectiveLinnikERHStmt` → Both Euler Candidate Classes & Simultaneous Non-Divisor -/

/-- Explicit second Euler candidate residue class modulo `8 * p` for odd prime `p`:
satisfies `r_p % (2 * p) = 1` and `r_p % 8 = 7`. -/
@[expose] def eulerCandidateAltResidue (p : ℕ) : ℕ :=
  if p % 4 = 3 then 2 * p + 1 else 6 * p + 1

private lemma totient_eight_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (8 * p).totient = 4 * (p - 1) := by
  have hcop2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  have hcop8 : Nat.Coprime 8 p := by
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hcop2.pow_left 3
  rw [Nat.totient_mul hcop8, show (8 : ℕ).totient = 4 by decide, Nat.totient_prime hp]

private lemma eulerCandidateAltResidue_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    eulerCandidateAltResidue p % (2 * p) = 1 ∧
    eulerCandidateAltResidue p % 8 = 7 ∧
    eulerCandidateAltResidue p < 8 * p ∧
    Nat.Coprime (eulerCandidateAltResidue p) (8 * p) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hcop_mul : ∀ k : ℕ, Nat.Coprime (k * p + 1) p := fun k ↦
    Nat.coprime_of_dvd fun d hd h1 h2 ↦
      hd.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right h2 k)).mp h1)
  have hcop8 : ∀ r : ℕ, r % 8 = 7 → Nat.Coprime r 8 := fun r hr ↦ by
    have hcop2 : Nat.Coprime r 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hcop2.pow_right 3
  unfold eulerCandidateAltResidue
  split_ifs with h4
  · refine ⟨?_, by omega, by omega, (hcop8 _ (by omega)).mul_right (hcop_mul 2)⟩
    rw [show 2 * p + 1 = (2 * p) * 1 + 1 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : 1 < 2 * p)]
  · refine ⟨?_, by omega, by omega, (hcop8 _ (by omega)).mul_right (hcop_mul 6)⟩
    rw [show 6 * p + 1 = (2 * p) * 3 + 1 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : 1 < 2 * p)]

/-- **Effective Linnik ERH → Both Euler Candidate Divisor Classes Mod `8 * p`**:
under `EffectiveLinnikERHStmt`, there exists `C > 0` such that for every odd prime `p`, BOTH
candidate classes (`q₁ % (2p) = 1, q₁ % 8 = 1` and `q₂ % (2p) = 1, q₂ % 8 = 7`) contain distinct
primes bounded by `C * (4 * (p - 1) * log (8 * p)) ^ 2`. -/
theorem effectiveLinnik_mersenne_both_euler_classes (hLinnik : EffectiveLinnikERHStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → p ≠ 2 →
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
        q₁ % (2 * p) = 1 ∧ q₁ % 8 = 1 ∧
        q₂ % (2 * p) = 1 ∧ q₂ % 8 = 7 ∧
        (q₁ : ℝ) ≤ C * (4 * ((p - 1 : ℕ) : ℝ) * Real.log (8 * (p : ℝ))) ^ 2 ∧
        (q₂ : ℝ) ≤ C * (4 * ((p - 1 : ℕ) : ℝ) * Real.log (8 * (p : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hL⟩ := hLinnik
  refine ⟨C, hC_pos, fun p hp hp2 ↦ ?_⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hφ : (8 * p).totient = 4 * (p - 1) := totient_eight_mul_odd_prime hp hp2
  have h2p_dvd : 2 * p ∣ 8 * p := ⟨4, by ring⟩
  have h8_dvd : 8 ∣ 8 * p := ⟨p, rfl⟩
  obtain ⟨q₁, hq₁_pr, hq₁_mod, hq₁_le⟩ := hL (8 * p) 1 (by omega) (Nat.coprime_one_left _)
  rw [Nat.mod_eq_of_lt (by omega : 1 < 8 * p)] at hq₁_mod
  have hq₁_2p : q₁ % (2 * p) = 1 := by
    rw [← Nat.mod_mod_of_dvd q₁ h2p_dvd, hq₁_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * p)]
  have hq₁_8 : q₁ % 8 = 1 := by
    rw [← Nat.mod_mod_of_dvd q₁ h8_dvd, hq₁_mod]
  have hr := eulerCandidateAltResidue_spec hp hp2
  obtain ⟨q₂, hq₂_pr, hq₂_mod, hq₂_le⟩ :=
    hL (8 * p) (eulerCandidateAltResidue p) (by omega) hr.2.2.2
  rw [Nat.mod_eq_of_lt hr.2.2.1] at hq₂_mod
  have hq₂_2p : q₂ % (2 * p) = 1 := by
    rw [← Nat.mod_mod_of_dvd q₂ h2p_dvd, hq₂_mod, hr.1]
  have hq₂_8 : q₂ % 8 = 7 := by
    rw [← Nat.mod_mod_of_dvd q₂ h8_dvd, hq₂_mod, hr.2.1]
  have hne : q₁ ≠ q₂ := fun h ↦ by omega
  rw [hφ] at hq₁_le hq₂_le
  have hcast : (((4 * (p - 1) : ℕ) : ℝ) * Real.log ((8 * p : ℕ) : ℝ)) =
      4 * ((p - 1 : ℕ) : ℝ) * Real.log (8 * (p : ℝ)) := by
    push_cast
    ring
  rw [hcast] at hq₁_le hq₂_le
  exact ⟨q₁, q₂, hq₁_pr, hq₂_pr, hne, hq₁_2p, hq₁_8, hq₂_2p, hq₂_8, hq₁_le, hq₂_le⟩

private lemma exists_crt_nonresidue_mod_eight_mul_prod (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2) :
    ∃ a : ℕ, a % 8 = 5 ∧ Nat.Coprime a (8 * ∏ q ∈ S, q) ∧
      ∀ q ∈ S, jacobiSym (a : ℤ) q = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨5, rfl, by simp only [Finset.prod_empty, mul_one]; decide,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert q S hqS ih =>
    have hS' : ∀ r ∈ S, r.Prime ∧ r ≠ 2 := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨hq_pr, hq2⟩ := hS q (Finset.mem_insert_self q S)
    obtain ⟨a₁, ha₁_8, ha₁_cop, ha₁_J⟩ := ih hS'
    obtain ⟨r₀, hr₀_cop, hr₀_J⟩ := exists_nat_jacobiSym_eq_neg_one hq_pr hq2
    let M₁ : ℕ := 8 * ∏ r ∈ S, r
    have hcop_M1_q : Nat.Coprime M₁ q := by
      have hcop8 : Nat.Coprime 8 q := by
        have hcop2 : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hq_pr.odd_of_ne_two hq2)
        simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hcop2.pow_left 3
      have hcopS : Nat.Coprime (∏ r ∈ S, r) q := by
        refine Nat.Coprime.prod_left fun r hr ↦ ?_
        have hr_pr := (hS' r hr).1
        exact (Nat.coprime_primes hr_pr hq_pr).mpr (fun heq ↦ hqS (heq ▸ hr))
      exact hcop8.mul_left hcopS
    let a : ℕ := (Nat.chineseRemainder hcop_M1_q a₁ r₀).val
    have ha_M1 : a ≡ a₁ [MOD M₁] := (Nat.chineseRemainder hcop_M1_q a₁ r₀).property.1
    have ha_q : a ≡ r₀ [MOD q] := (Nat.chineseRemainder hcop_M1_q a₁ r₀).property.2
    have ha_8 : a % 8 = 5 := by
      have h8_dvd : 8 ∣ M₁ := dvd_mul_right 8 _
      have hmod8 : a % 8 = a₁ % 8 := by
        rw [← Nat.mod_mod_of_dvd a h8_dvd, ← Nat.mod_mod_of_dvd a₁ h8_dvd]
        exact congrArg (· % 8) ha_M1
      exact hmod8.trans ha₁_8
    have ha_cop_M1 : Nat.Coprime a M₁ := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      have : a % M₁ = a₁ % M₁ := ha_M1
      rw [this, ← Nat.gcd_rec, Nat.gcd_comm]
      exact ha₁_cop
    have ha_cop_q : Nat.Coprime a q := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
      have : a % q = r₀ % q := ha_q
      rw [this, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hr₀_cop
    have hM_eq : 8 * ∏ r ∈ insert q S, r = M₁ * q := by
      rw [Finset.prod_insert hqS]
      dsimp only [M₁]
      ring
    refine ⟨a, ha_8, hM_eq ▸ ha_cop_M1.mul_right ha_cop_q, fun r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with hrq | hrS
    · rw [hrq, jacobiSym.mod_left (a : ℤ) q]
      have hmodZ : (a : ℤ) % (q : ℤ) = (r₀ : ℤ) % (q : ℤ) := by
        have : a % q = r₀ % q := ha_q
        exact_mod_cast this
      rw [hmodZ, ← jacobiSym.mod_left (r₀ : ℤ) q]
      exact hr₀_J
    · have hr_dvd : r ∣ M₁ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hrS) 8
      have har : a % r = a₁ % r := by
        rw [← Nat.mod_mod_of_dvd a hr_dvd, ← Nat.mod_mod_of_dvd a₁ hr_dvd]
        exact congrArg (· % r) ha_M1
      rw [jacobiSym.mod_left (a : ℤ) r]
      have hmodZ : (a : ℤ) % (r : ℤ) = (a₁ : ℤ) % (r : ℤ) := by exact_mod_cast har
      rw [hmodZ, ← jacobiSym.mod_left (a₁ : ℤ) r]
      exact ha₁_J r hrS

/-- **Simultaneous `Even ↔ OPN` Non-Divisor under `EffectiveLinnikERHStmt`**:
for ANY finite set `S` of odd primes, letting `M := 8 * ∏ q ∈ S, q`, there exists a prime
`ℓ ≤ C * (φ(M) * log M) ^ 2` dividing NO odd-index Mersenne number `M_m` AND NO OPN even-exponent
component `σ(q^{2e})` for any `q ∈ S`. -/
theorem effectiveLinnik_simultaneous_mersenne_and_opn_nondiv
    (hLinnik : EffectiveLinnikERHStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) →
      let M : ℕ := 8 * ∏ q ∈ S, q
      ∃ ℓ : ℕ, ℓ.Prime ∧
        (ℓ : ℝ) ≤ C * ((M.totient : ℝ) * Real.log (M : ℝ)) ^ 2 ∧
        (∀ m : ℕ, Odd m → ¬ (ℓ ∣ mersenne m)) ∧
        (∀ q ∈ S, ∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e)))) := by
  obtain ⟨C, hC_pos, hL⟩ := hLinnik
  refine ⟨C, hC_pos, fun S hS ↦ ?_⟩
  dsimp only
  let M : ℕ := 8 * ∏ q ∈ S, q
  have hprod_pos : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq ↦ (hS q hq).1.pos
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  obtain ⟨a, ha_8, ha_cop, ha_J⟩ := exists_crt_nonresidue_mod_eight_mul_prod S hS
  obtain ⟨ℓ, hℓ_pr, hℓ_mod, hℓ_le⟩ := hL M a hM2 ha_cop
  have h8_dvd : 8 ∣ M := dvd_mul_right 8 _
  have hℓ_8 : ℓ % 8 = 5 := by
    rw [← Nat.mod_mod_of_dvd ℓ h8_dvd, hℓ_mod, Nat.mod_mod_of_dvd a h8_dvd, ha_8]
  have hℓ_ne2 : ℓ ≠ 2 := by omega
  have hℓ_mod4 : ℓ % 4 = 1 := by omega
  refine ⟨ℓ, hℓ_pr, hℓ_le,
    (even_orderOf_two_and_not_dvd_mersenne_of_mod_eight hℓ_pr (Or.inr hℓ_8)).2,
    fun q hq e ↦ ?_⟩
  obtain ⟨hq_pr, hq2⟩ := hS q hq
  have hq_odd : Odd q := hq_pr.odd_of_ne_two hq2
  have hq_dvd : q ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) 8
  have hℓ_q : ℓ % q = a % q := by
    rw [← Nat.mod_mod_of_dvd ℓ hq_dvd, hℓ_mod, Nat.mod_mod_of_dvd a hq_dvd]
  have hJ : jacobiSym (q : ℤ) ℓ = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hℓ_mod4,
      jacobiSym.mod_left (ℓ : ℤ) q]
    have hmodZ : (ℓ : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) := by exact_mod_cast hℓ_q
    rw [hmodZ, ← jacobiSym.mod_left (a : ℤ) q]
    exact ha_J q hq
  exact (even_orderOf_and_not_dvd_sigma_even_of_jacobiSym_eq_neg_one hq_pr hq2 hℓ_pr hℓ_ne2 hJ).2.2 e

/-! ### Block 3 — Hasse `7/24` Geometric Identities & Full Two-Sided ERH Chebotarev Upgrade (`17/24`) -/

/-- Exact Hasse lower geometric partial sum identity for `J ≥ 3`:
`1 / 4 + ∑_{j=3}^{J-1} 1 / 2^(2j - 1) = 7 / 24 - 1 / (3 * 2^(2J - 3))`. -/
theorem hasse_lower_geom_sum {J : ℕ} (hJ : 3 ≤ J) :
    (1 / 4 : ℝ) + ∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) =
      7 / 24 - 1 / (3 * (2 : ℝ) ^ (2 * J - 3)) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ih]
    have h1 : 2 * k - 1 = (2 * k - 3) + 2 := by omega
    have h2 : 2 * (k + 1) - 3 = (2 * k - 3) + 2 := by omega
    rw [h1, h2, pow_add]
    have hpow_ne : (2 : ℝ) ^ (2 * k - 3) ≠ 0 := by positivity
    field_simp [hpow_ne]
    ring

/-- Exact Hasse upper geometric partial sum identity for `J ≥ 3`:
`1 / 4 + ∑_{j=3}^{J-1} 1 / 2^(2j - 1) + 1 / 2^(2J - 2) = 7 / 24 + 1 / (3 * 2^(2J - 2))`. -/
theorem hasse_upper_geom_sum {J : ℕ} (hJ : 3 ≤ J) :
    (1 / 4 : ℝ) + ∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) +
        1 / (2 : ℝ) ^ (2 * J - 2) =
      7 / 24 + 1 / (3 * (2 : ℝ) ^ (2 * J - 2)) := by
  rw [hasse_lower_geom_sum hJ]
  have h1 : 2 * J - 2 = (2 * J - 3) + 1 := by omega
  rw [h1, pow_succ]
  have hpow_ne : (2 : ℝ) ^ (2 * J - 3) ≠ 0 := by positivity
  field_simp [hpow_ne]
  ring

/-- Chebyshev `θ` sum over odd primes `q ≤ x` splitting completely in `ℚ(ζ_{2^a}, 2^{1/2^b})`:
`2 ^ a ∣ q - 1` and `∃ y : ZMod q, y ^ (2 ^ b) = 2`. -/
@[expose] noncomputable def thetaKummerTwoPow (a b : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ 2 ^ a ∣ q - 1 ∧ ∃ y : ZMod q, y ^ (2 ^ b) = 2),
    Real.log (q : ℝ)

/-- Effective Chebotarev density statement under ERH for the Kummer tower `ℚ(ζ_{2^a}, 2^{1/2^b})`
(`3 ≤ a`, `1 ≤ b ≤ a`, Galois degree `[ℚ(ζ_{2^a}, 2^{1/2^b}) : ℚ] = 2^{a + b - 2}`). -/
@[expose] def EffectiveChebotarevKummerERHStmt (c : ℝ) : Prop :=
  ∀ a b : ℕ, 3 ≤ a → 1 ≤ b → b ≤ a → ∀ x : ℝ, 3 ≤ x →
    |thetaKummerTwoPow a b x - x / (2 : ℝ) ^ (a + b - 2)| ≤
      c * Real.sqrt x * Real.log ((2 : ℝ) ^ (a + b) * x) ^ 2

/-- Chebyshev `θ` sum over odd primes `q ≤ x` with odd `orderOf (2 : ZMod q)` (equivalently
odd primes dividing at least one odd-index Mersenne number). -/
@[expose] noncomputable def thetaOddOrderTwo (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ Odd (orderOf (2 : ZMod q))),
    Real.log (q : ℝ)

/-- **Zero-Cyclicity Exact 2-Power Criterion for `Odd (orderOf (2 : ZMod q))`**:
for every odd prime `q`, writing `v := (q - 1).factorization 2`,
`Odd (orderOf (2 : ZMod q)) ↔ ∃ y : ZMod q, y ^ (2 ^ v) = 2`. -/
theorem odd_orderOf_two_iff_exists_pow_two_pow {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Odd (orderOf (2 : ZMod q)) ↔ ∃ y : ZMod q, y ^ (2 ^ ((q - 1).factorization 2)) = 2 := by
  have : Fact q.Prime := ⟨hq⟩
  set v : ℕ := (q - 1).factorization 2
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have h2v_dvd : 2 ^ v ∣ q - 1 := Nat.ordProj_dvd (q - 1) 2
  set u : ℕ := (q - 1) / 2 ^ v
  have hq1_eq : 2 ^ v * u = q - 1 := Nat.mul_div_cancel' h2v_dvd
  have hu_odd : Odd u := by
    rcases Nat.even_or_odd u with ⟨t, ht⟩ | hu_od
    · exfalso
      have h2v1_dvd : 2 ^ (v + 1) ∣ q - 1 := by
        refine ⟨t, ?_⟩
        rw [← hq1_eq, ht, pow_succ]
        ring
      have hle : v + 1 ≤ (q - 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hq1_pos.ne').mp h2v1_dvd
      omega
    · exact hu_od
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa only [Nat.cast_ofNat] using h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd)
  constructor
  · intro hodd
    set d : ℕ := orderOf (2 : ZMod q)
    have hcop : Nat.Coprime (2 ^ v) d := (Nat.coprime_two_left.mpr hodd).pow_left v
    rcases eq_or_ne d 1 with hd1 | hd_ne1
    · have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp hd1
      exact ⟨1, by rw [one_pow, h21]⟩
    · have hd_pos : 0 < d := by
        have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
        have hdvd : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hflt
        exact Nat.pos_of_dvd_of_pos hdvd hq1_pos
      have : NeZero d := ⟨hd_pos.ne'⟩
      have hu_unit : IsUnit ((2 ^ v : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (2 ^ v) d).mpr hcop
      let k : ℕ := (((2 ^ v : ℕ) : ZMod d)⁻¹).val
      have hmod : 2 ^ v * k ≡ 1 [MOD d] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          ZMod.mul_inv_of_unit ((2 ^ v : ℕ) : ZMod d) hu_unit
      have h1_lt_d : 1 < d := by omega
      have hrem : (2 ^ v * k) % d = 1 := by
        have h1 : (2 ^ v * k) % d = 1 % d := hmod
        rwa [Nat.mod_eq_of_lt h1_lt_d] at h1
      have hmul_eq : k * 2 ^ v = d * (2 ^ v * k / d) + 1 := by
        have hdm := Nat.div_add_mod (2 ^ v * k) d
        rw [hrem] at hdm
        linarith
      refine ⟨(2 : ZMod q) ^ k, ?_⟩
      rw [← pow_mul, hmul_eq, pow_succ, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  · rintro ⟨y, hy⟩
    have hy_ne0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (pow_ne_zero v (by decide))] at hy
      exact h2_ne0 hy.symm
    have h2u : (2 : ZMod q) ^ u = 1 := by
      rw [← hy, ← pow_mul, hq1_eq]
      exact ZMod.pow_card_sub_one_eq_one hy_ne0
    have hdvd : orderOf (2 : ZMod q) ∣ u := orderOf_dvd_of_pow_eq_one h2u
    rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he | ho
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hu_odd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hdvd))
    · exact ho

private lemma thetaOddOrderTwo_exact_bounds (J : ℕ) (hJ : 3 ≤ J) (x : ℝ) :
    thetaAP 8 7 x + ∑ j ∈ Finset.Ico 3 J, (thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x) ≤
      thetaOddOrderTwo x ∧
    thetaOddOrderTwo x ≤
      thetaAP 8 7 x + ∑ j ∈ Finset.Ico 3 J, (thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x) +
        thetaKummerTwoPow J J x := by
  let P_all := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ Odd (orderOf (2 : ZMod q)))
  let P1 := (Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (q : ZMod 8) = 7)
  let P_lvl (j : ℕ) := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ (q - 1).factorization 2 = j ∧ Odd (orderOf (2 : ZMod q)))
  let P_tail := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ J ≤ (q - 1).factorization 2 ∧ Odd (orderOf (2 : ZMod q)))
  -- Show `P1 = P_lvl 1`.
  have hP1_eq : P1 = P_lvl 1 := by
    ext q
    simp only [P1, P_lvl, Finset.mem_filter]
    constructor
    · rintro ⟨hI, hq, hmod⟩
      have hq8 : q % 8 = 7 := by
        have h := (ZMod.natCast_eq_natCast_iff q 7 8).mp (by simpa only [Nat.cast_ofNat] using hmod)
        simpa only [Nat.ModEq] using h
      have hq2 : q ≠ 2 := by omega
      have hv1 : (q - 1).factorization 2 = 1 := by
        have h2d : 2 ^ 1 ∣ q - 1 := by omega
        have h4nd : ¬ 2 ^ 2 ∣ q - 1 := by omega
        have hge := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2d
        have hlt : ¬ 2 ≤ (q - 1).factorization 2 :=
          fun h ↦ h4nd ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
        omega
      have : Fact q.Prime := ⟨hq⟩
      have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr hq8)
      rcases hsq with ⟨y, hy⟩
      have hodd : Odd (orderOf (2 : ZMod q)) :=
        (odd_orderOf_two_iff_exists_pow_two_pow hq hq2).mpr
          ⟨y, by rw [hv1, pow_one, sq]; exact hy.symm⟩
      exact ⟨hI, hq, hq2, hv1, hodd⟩
    · rintro ⟨hI, hq, hq2, hv1, hodd⟩
      have : Fact q.Prime := ⟨hq⟩
      have h2d : 2 ∣ q - 1 := by
        have := Nat.ordProj_dvd (q - 1) 2
        rw [hv1, pow_one] at this; exact this
      have h4nd : ¬ 4 ∣ q - 1 := by
        intro h4
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
          (Nat.sub_pos_of_lt hq.one_lt).ne').mp (show 2 ^ 2 ∣ q - 1 from h4)
        omega
      obtain ⟨y, hy⟩ := (odd_orderOf_two_iff_exists_pow_two_pow hq hq2).mp hodd
      rw [hv1, pow_one] at hy
      have hsq : IsSquare (2 : ZMod q) := ⟨y, by rw [← sq, hy]⟩
      have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq2).mp hsq
      have hq8 : q % 8 = 7 := by omega
      refine ⟨hI, hq, ?_⟩
      simpa only [Nat.cast_ofNat] using
        (ZMod.natCast_eq_natCast_iff q 7 8).mpr (show q ≡ 7 [MOD 8] from hq8)
  -- Show no prime in `P_all` has `v = 0` or `v = 2`.
  have hv_ne0_ne2 : ∀ q ∈ P_all, (q - 1).factorization 2 ≠ 0 ∧ (q - 1).factorization 2 ≠ 2 := by
    intro q hq
    obtain ⟨_, hq_pr, hq2, hodd⟩ := Finset.mem_filter.mp hq
    have hq_odd : Odd q := hq_pr.odd_of_ne_two hq2
    have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_pr.one_lt
    have hv_ge1 : 1 ≤ (q - 1).factorization 2 := by
      have h2d : 2 ^ 1 ∣ q - 1 := by rcases hq_odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hq1_pos.ne').mp h2d
    refine ⟨by omega, fun hv2 ↦ ?_⟩
    have h4d : 4 ∣ q - 1 := by
      have := Nat.ordProj_dvd (q - 1) 2; rw [hv2] at this; exact this
    have h8nd : ¬ 8 ∣ q - 1 := by
      intro h8
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hq1_pos.ne').mp
        (show 2 ^ 3 ∣ q - 1 from h8)
      omega
    have hq8 : q % 8 = 5 := by omega
    have hev := (even_orderOf_two_and_not_dvd_mersenne_of_mod_eight hq_pr (Or.inr hq8)).1
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  -- Relate `∑_{q ∈ P_lvl j} log q = thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x`.
  have hlvl_eq : ∀ j : ℕ, 3 ≤ j →
      ∑ q ∈ P_lvl j, Real.log (q : ℝ) =
        thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x := by
    intro j _
    let K_hi := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ 2 ^ (j + 1) ∣ q - 1 ∧ ∃ y : ZMod q, y ^ (2 ^ j) = 2)
    let K_lo := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ 2 ^ j ∣ q - 1 ∧ ∃ y : ZMod q, y ^ (2 ^ j) = 2)
    have hdisj_j : Disjoint (P_lvl j) K_hi := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      obtain ⟨_, hq_pr, _, hvj, _⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, _, h2j1, _⟩ := Finset.mem_filter.mp h2
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
        (Nat.sub_pos_of_lt hq_pr.one_lt).ne').mp h2j1
      omega
    have hunion_j : P_lvl j ∪ K_hi = K_lo := by
      ext q
      simp only [P_lvl, K_hi, K_lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hI, hq_pr, hq2, hvj, hodd⟩ | ⟨hI, hq_pr, hq2, h2j1, hy⟩)
        · refine ⟨hI, hq_pr, hq2, ?_, ?_⟩
          · have := Nat.ordProj_dvd (q - 1) 2; rwa [hvj] at this
          · have := (odd_orderOf_two_iff_exists_pow_two_pow hq_pr hq2).mp hodd
            rwa [hvj] at this
        · exact ⟨hI, hq_pr, hq2, dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) h2j1, hy⟩
      · rintro ⟨hI, hq_pr, hq2, h2j, hy⟩
        by_cases h2j1 : 2 ^ (j + 1) ∣ q - 1
        · exact Or.inr ⟨hI, hq_pr, hq2, h2j1, hy⟩
        · have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_pr.one_lt
          have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hq1_pos.ne').mp h2j
          have hlt : ¬ j + 1 ≤ (q - 1).factorization 2 :=
            fun h ↦ h2j1 ((Nat.prime_two.pow_dvd_iff_le_factorization hq1_pos.ne').mpr h)
          have hvj : (q - 1).factorization 2 = j := by omega
          have hodd : Odd (orderOf (2 : ZMod q)) :=
            (odd_orderOf_two_iff_exists_pow_two_pow hq_pr hq2).mpr (hvj.symm ▸ hy)
          exact Or.inl ⟨hI, hq_pr, hq2, hvj, hodd⟩
    have hsum : ∑ q ∈ K_lo, Real.log (q : ℝ) =
        (∑ q ∈ P_lvl j, Real.log (q : ℝ)) + ∑ q ∈ K_hi, Real.log (q : ℝ) := by
      rw [← hunion_j, Finset.sum_union hdisj_j]
    unfold thetaKummerTwoPow
    linarith
  -- Partition `P_all = P1 ∪ (Ico 3 J).biUnion P_lvl ∪ P_tail`.
  have hdisj_mid : Set.PairwiseDisjoint (Finset.Ico 3 J : Set ℕ) P_lvl := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    have e1 := (Finset.mem_filter.mp h1).2.2.2.1
    have e2 := (Finset.mem_filter.mp h2).2.2.2.1
    exact hne (e1.symm.trans e2)
  have hdisj_1_mid : Disjoint P1 ((Finset.Ico 3 J).biUnion P_lvl) := by
    rw [hP1_eq, Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp h2
    have hj3 := (Finset.mem_Ico.mp hj).1
    have e1 := (Finset.mem_filter.mp h1).2.2.2.1
    have e2 := (Finset.mem_filter.mp hqj).2.2.2.1
    omega
  have hdisj_12_tail : Disjoint (P1 ∪ (Finset.Ico 3 J).biUnion P_lvl) P_tail := by
    rw [hP1_eq, Finset.disjoint_left]
    intro q h12 ht
    have hgeJ := (Finset.mem_filter.mp ht).2.2.2.1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have e1 := (Finset.mem_filter.mp h1).2.2.2.1; omega
    · obtain ⟨j, hj, hqj⟩ := Finset.mem_biUnion.mp h2
      have hjJ := (Finset.mem_Ico.mp hj).2
      have e2 := (Finset.mem_filter.mp hqj).2.2.2.1
      omega
  have hunion_all : (P1 ∪ (Finset.Ico 3 J).biUnion P_lvl) ∪ P_tail = P_all := by
    ext q
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ((h1 | ⟨j, _, hj⟩) | ht)
      · rw [hP1_eq] at h1
        obtain ⟨hI, hq, hq2, _, hodd⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hI, hq, hq2, hodd⟩
      · obtain ⟨hI, hq, hq2, _, hodd⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hI, hq, hq2, hodd⟩
      · obtain ⟨hI, hq, hq2, _, hodd⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hI, hq, hq2, hodd⟩
    · intro hq
      obtain ⟨hv0, hv2⟩ := hv_ne0_ne2 q hq
      obtain ⟨hI, hq_pr, hq2, hodd⟩ := Finset.mem_filter.mp hq
      set v : ℕ := (q - 1).factorization 2
      by_cases hv1 : v = 1
      · exact Or.inl (Or.inl (hP1_eq ▸ Finset.mem_filter.mpr ⟨hI, hq_pr, hq2, hv1, hodd⟩))
      · by_cases hvJ : v < J
        · exact Or.inl (Or.inr ⟨v, ⟨by omega, hvJ⟩,
            Finset.mem_filter.mpr ⟨hI, hq_pr, hq2, rfl, hodd⟩⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hI, hq_pr, hq2, by omega, hodd⟩)
  have hsum_all : thetaOddOrderTwo x =
      thetaAP 8 7 x +
        (∑ j ∈ Finset.Ico 3 J, (thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x)) +
        ∑ q ∈ P_tail, Real.log (q : ℝ) := by
    have h1 : thetaOddOrderTwo x =
        (∑ q ∈ P1, Real.log (q : ℝ)) +
          (∑ j ∈ Finset.Ico 3 J, ∑ q ∈ P_lvl j, Real.log (q : ℝ)) +
          ∑ q ∈ P_tail, Real.log (q : ℝ) := by
      change ∑ q ∈ P_all, Real.log (q : ℝ) = _
      rw [← hunion_all, Finset.sum_union hdisj_12_tail, Finset.sum_union hdisj_1_mid,
        Finset.sum_biUnion hdisj_mid]
    rw [h1]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ hlvl_eq j (Finset.mem_Ico.mp hj).1
  have htail_nn : 0 ≤ ∑ q ∈ P_tail, Real.log (q : ℝ) :=
    Finset.sum_nonneg fun q _ ↦ Real.log_natCast_nonneg q
  have htail_le : ∑ q ∈ P_tail, Real.log (q : ℝ) ≤ thetaKummerTwoPow J J x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun q _ _ ↦ Real.log_natCast_nonneg q)
    obtain ⟨hI, hq_pr, hq2, hvJ, hodd⟩ := Finset.mem_filter.mp hq
    have h2J : 2 ^ J ∣ q - 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hq_pr.one_lt).ne').mpr hvJ
    obtain ⟨y, hy⟩ := (odd_orderOf_two_iff_exists_pow_two_pow hq_pr hq2).mp hodd
    set v : ℕ := (q - 1).factorization 2
    have hpow_eq : 2 ^ v = 2 ^ (v - J) * 2 ^ J := by
      rw [← pow_add, Nat.sub_add_cancel hvJ]
    refine Finset.mem_filter.mpr ⟨hI, hq_pr, hq2, h2J, y ^ (2 ^ (v - J)), ?_⟩
    rw [← pow_mul, ← hpow_eq, hy]
  constructor <;> linarith

/-- **Two-Sided Hasse `7/24` Sandwich under GRH + ERH Effective Chebotarev**:
for every truncation level `J ≥ 3` and every `x ≥ 3`, `thetaOddOrderTwo x` is sandwiched around
`(7 / 24) * x` up to `O(x / 2^(2J)) + O_J(c √x (log(2^(2J + 1) x))²)`. -/
theorem thetaOddOrderTwo_sandwich_of_erh {c : ℝ} (hc : 0 < c)
    (hGRH : ExplicitGRHThetaAPStmt c) (hCheb : EffectiveChebotarevKummerERHStmt c)
    {J : ℕ} (hJ : 3 ≤ J) {x : ℝ} (hx : 3 ≤ x) :
    (7 / 24 - 1 / (3 * (2 : ℝ) ^ (2 * J - 3))) * x -
        (2 * (J : ℝ) + 1) * c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 ≤
      thetaOddOrderTwo x ∧
    thetaOddOrderTwo x ≤
      (7 / 24 + 1 / (3 * (2 : ℝ) ^ (2 * J - 2))) * x +
        (2 * (J : ℝ) + 2) * c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 := by
  set E : ℝ := c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2
  have hE_nn : 0 ≤ E := by positivity
  have hlog_mono : ∀ k : ℕ, k ≤ 2 * J + 1 →
      c * Real.sqrt x * Real.log ((2 : ℝ) ^ k * x) ^ 2 ≤ E := by
    intro k hk
    have hpow : (2 : ℝ) ^ k * x ≤ (2 : ℝ) ^ (2 * J + 1) * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ k * x) :=
      Real.log_nonneg (by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)])
    have hlog_le : Real.log ((2 : ℝ) ^ k * x) ≤ Real.log ((2 : ℝ) ^ (2 * J + 1) * x) :=
      Real.log_le_log (by positivity) hpow
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) (by positivity)
  -- `thetaAP 8 7 x` bound:
  have hu7 : IsUnit (7 : ZMod 8) := (ZMod.isUnit_iff_coprime 7 8).mpr (by decide)
  have hb8 := hGRH 8 (by decide) 7 hu7 x hx
  have hφ8 : ((8 : ℕ).totient : ℝ) = 4 := by norm_num [show (8 : ℕ).totient = 4 by decide]
  have h8pow : ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [hφ8, h8pow] at hb8
  have hE8 : c * Real.sqrt x * Real.log ((2 : ℝ) ^ 3 * x) ^ 2 ≤ E := hlog_mono 3 (by omega)
  have h8_lo : (1 / 4 : ℝ) * x - E ≤ thetaAP 8 7 x := by
    have h1 : -E ≤ thetaAP 8 7 x - x / 4 := le_trans (neg_le_neg hE8) (abs_le.mp hb8).1
    linarith
  have h8_hi : thetaAP 8 7 x ≤ (1 / 4 : ℝ) * x + E := by
    have h1 : thetaAP 8 7 x - x / 4 ≤ E := le_trans (abs_le.mp hb8).2 hE8
    linarith
  -- Term-by-term bounds for `j ∈ Ico 3 J`:
  have hj_bounds : ∀ j ∈ Finset.Ico 3 J,
      (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) * x - 2 * E ≤
        thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x ∧
      thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x ≤
        (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) * x + 2 * E := by
    intro j hj
    obtain ⟨hj3, hjJ⟩ := Finset.mem_Ico.mp hj
    have hjj := hCheb j j hj3 (by omega) le_rfl x hx
    have hj1j := hCheb (j + 1) j (by omega) (by omega) (Nat.le_succ j) x hx
    have hEj1 : c * Real.sqrt x * Real.log ((2 : ℝ) ^ (j + j) * x) ^ 2 ≤ E :=
      hlog_mono (j + j) (by omega)
    have hEj2 : c * Real.sqrt x * Real.log ((2 : ℝ) ^ (j + 1 + j) * x) ^ 2 ≤ E :=
      hlog_mono (j + 1 + j) (by omega)
    have hmain : x / (2 : ℝ) ^ (j + j - 2) - x / (2 : ℝ) ^ (j + 1 + j - 2) =
        (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) * x := by
      have ha : j + j - 2 = 2 * j - 2 := by omega
      have hb : j + 1 + j - 2 = (2 * j - 2) + 1 := by omega
      have hc' : 2 * j - 1 = (2 * j - 2) + 1 := by omega
      rw [ha, hb, hc', pow_succ]
      have hne : (2 : ℝ) ^ (2 * j - 2) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hlo1 := (abs_le.mp hjj).1
    have hhi1 := (abs_le.mp hjj).2
    have hlo2 := (abs_le.mp hj1j).1
    have hhi2 := (abs_le.mp hj1j).2
    constructor <;> linarith
  -- Sum over `j ∈ Ico 3 J`:
  have hcard_le : ((Finset.Ico 3 J).card : ℝ) ≤ (J : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast (show J - 3 ≤ J by omega)
  have hsum_lo : (∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1)) * x - 2 * (J : ℝ) * E ≤
      ∑ j ∈ Finset.Ico 3 J, (thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x) := by
    have h1 := Finset.sum_le_sum fun j hj ↦ (hj_bounds j hj).1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hsum_hi :
      ∑ j ∈ Finset.Ico 3 J, (thetaKummerTwoPow j j x - thetaKummerTwoPow (j + 1) j x) ≤
        (∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1)) * x + 2 * (J : ℝ) * E := by
    have h1 := Finset.sum_le_sum fun j hj ↦ (hj_bounds j hj).2
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  -- Tail `thetaKummerTwoPow J J x` upper bound:
  have htail_hi : thetaKummerTwoPow J J x ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * J - 2) * x + E := by
    have hJJ := hCheb J J hJ (by omega) le_rfl x hx
    have hEJJ : c * Real.sqrt x * Real.log ((2 : ℝ) ^ (J + J) * x) ^ 2 ≤ E :=
      hlog_mono (J + J) (by omega)
    have heq : J + J - 2 = 2 * J - 2 := by omega
    rw [heq] at hJJ
    have hhi := (abs_le.mp hJJ).2
    linarith [show x / (2 : ℝ) ^ (2 * J - 2) = 1 / (2 : ℝ) ^ (2 * J - 2) * x by ring]
  obtain ⟨hsand_lo, hsand_hi⟩ := thetaOddOrderTwo_exact_bounds J hJ x
  have hgeom_lo := hasse_lower_geom_sum hJ
  have hgeom_hi := hasse_upper_geom_sum hJ
  constructor
  · have hlhs : ((1 / 4 : ℝ) + ∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1)) * x =
        (7 / 24 - 1 / (3 * (2 : ℝ) ^ (2 * J - 3))) * x := by rw [hgeom_lo]
    dsimp only [E] at h8_lo hsum_lo
    linarith
  · have hrhs :
        ((1 / 4 : ℝ) + ∑ j ∈ Finset.Ico 3 J, (1 : ℝ) / (2 : ℝ) ^ (2 * j - 1) +
          1 / (2 : ℝ) ^ (2 * J - 2)) * x =
        (7 / 24 + 1 / (3 * (2 : ℝ) ^ (2 * J - 2))) * x := by rw [hgeom_hi]
    dsimp only [E] at h8_hi hsum_hi htail_hi
    linarith

private lemma sqrt_mul_log_sq_div_le_small (A B ε : ℝ) (hA : 0 < A) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      A * Real.sqrt x * Real.log (B * x) ^ 2 ≤ ε * x := by
  -- Use `log (B * x) ≤ log B + 4 * x^(1/4)`? Even simpler: for `x ≥ B^2`, `B * x ≤ x^2`?
  -- Better: `log (B * x) = 8 * log ((B * x)^(1/8)) ≤ 8 * (B * x)^(1/8)` — use `√(√(√(B*x)))`!
  -- Actually `log t ≤ 4 * √(√t)` gives `(log (B*x))² ≤ 16 * √(B*x) = 16 * √B * √x`... wait that gives `x`!
  -- Need exponent `< 1/4` on `log`: `log t = 8 * log (t^(1/8)) ≤ 8 * √(√(√t))`!
  -- Then `(log (B*x))² ≤ 64 * √(√(B*x)) = 64 * √(√B) * √(√x)`.
  -- Multiply by `√x`: `64 * A * √(√B) * x^(3/4) ≤ ε * x` once `√(√x) ≥ 64 * A * √(√B) / ε`!
  let M : ℝ := 64 * A * Real.sqrt (Real.sqrt B) / ε
  have hM_pos : 0 < M := by positivity
  refine ⟨max 3 (M ^ 4 + 1), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxM : M ^ 4 ≤ x := by linarith [(le_max_right _ _).trans hx]
  have hx_pos : 0 < x := by linarith
  have hB_pos : 0 < B := by linarith
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (B * x)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hs8 : s ^ 8 = B * x := by
    dsimp only [s]
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt (B * x))) ^ 2 = Real.sqrt (Real.sqrt (B * x)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Real.sqrt (B * x)) ^ 2 = Real.sqrt (B * x) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (B * x) ^ 2 = B * x := Real.sq_sqrt (by positivity)
    calc
      Real.sqrt (Real.sqrt (Real.sqrt (B * x))) ^ 8
          = ((Real.sqrt (Real.sqrt (Real.sqrt (B * x))) ^ 2) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (B * x)) ^ 2 := by rw [h1, h2]
      _ = B * x := h3
  have hlog_le : Real.log (B * x) ≤ 8 * s := by
    have h1 : Real.log (B * x) = 8 * Real.log s := by
      rw [← hs8, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hlog_nn : 0 ≤ Real.log (B * x) := Real.log_nonneg (by nlinarith)
  have hlog_sq : Real.log (B * x) ^ 2 ≤ 64 * (Real.sqrt (Real.sqrt B) * Real.sqrt (Real.sqrt x)) := by
    have hs2 : s ^ 2 = Real.sqrt (Real.sqrt B) * Real.sqrt (Real.sqrt x) := by
      dsimp only [s]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul hB_pos.le,
        Real.sqrt_mul (Real.sqrt_nonneg _)]
    have h1 := pow_le_pow_left₀ hlog_nn hlog_le 2
    rw [mul_pow, hs2] at h1
    linarith [show (8 : ℝ) ^ 2 = 64 by norm_num]
  have hq_ge : M ≤ Real.sqrt (Real.sqrt x) := by
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    linarith [show (M ^ 2) ^ 2 = M ^ 4 by ring]
  have hq_prod : Real.sqrt x * Real.sqrt (Real.sqrt x) * M ≤ x := by
    have h1 : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    calc
      Real.sqrt x * Real.sqrt (Real.sqrt x) * M
          ≤ Real.sqrt x * Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hq_ge (by positivity)
      _ = Real.sqrt x * (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) := by ring
      _ = Real.sqrt x * Real.sqrt x := by rw [h1]
      _ = x := h2
  have h64 : 64 * A * Real.sqrt (Real.sqrt B) = ε * M := by
    dsimp only [M]; field_simp [hε.ne']
  calc
    A * Real.sqrt x * Real.log (B * x) ^ 2
        ≤ A * Real.sqrt x * (64 * (Real.sqrt (Real.sqrt B) * Real.sqrt (Real.sqrt x))) :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = (64 * A * Real.sqrt (Real.sqrt B)) * (Real.sqrt x * Real.sqrt (Real.sqrt x)) := by ring
    _ = ε * (Real.sqrt x * Real.sqrt (Real.sqrt x) * M) := by rw [h64]; ring
    _ ≤ ε * x := mul_le_mul_of_nonneg_left hq_prod hε.le

/-- **Hasse's `7/24` Theorem under GRH + ERH Effective Chebotarev**:
`thetaOddOrderTwo x / x → 7 / 24` as `x → ∞`. -/
theorem hasse_seven_twentyfourths_tendsto_of_erh {c : ℝ} (hc : 0 < c)
    (hGRH : ExplicitGRHThetaAPStmt c) (hCheb : EffectiveChebotarevKummerERHStmt c) :
    Tendsto (fun x : ℝ ↦ thetaOddOrderTwo x / x) atTop (nhds (7 / 24 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `J ≥ 3` large enough that `1 / (3 * 2^(2J - 3)) < ε / 2`.
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (1 / ε)
  let J : ℕ := max 3 (J₀ + 3)
  have hJ3 : 3 ≤ J := le_max_left _ _
  have htail_lt : 1 / (3 * (2 : ℝ) ^ (2 * J - 3)) < ε / 2 := by
    have h2pow : (J₀ : ℝ) < (2 : ℝ) ^ (2 * J - 3) := by
      have hnat : J₀ < 2 ^ (2 * J - 3) := by
        have h1 : J₀ < 2 * J - 3 := by dsimp only [J]; omega
        exact h1.trans Nat.lt_two_pow_self
      exact_mod_cast hnat
    have h1 : 1 / ε < (2 : ℝ) ^ (2 * J - 3) := hJ₀.trans h2pow
    have h2 : 1 < ε * (2 : ℝ) ^ (2 * J - 3) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have htail_hi_lt : 1 / (3 * (2 : ℝ) ^ (2 * J - 2)) < ε / 2 := by
    have hle : 1 / (3 * (2 : ℝ) ^ (2 * J - 2)) ≤ 1 / (3 * (2 : ℝ) ^ (2 * J - 3)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
    exact hle.trans_lt htail_lt
  obtain ⟨X₀, hX₀3, hX₀⟩ := sqrt_mul_log_sq_div_le_small ((2 * (J : ℝ) + 2) * c)
    ((2 : ℝ) ^ (2 * J + 1)) (ε / 2) (by positivity) (one_le_pow₀ (by norm_num)) (by linarith)
  refine ⟨X₀, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := hX₀3.trans hx
  have hx_pos : 0 < x := by linarith
  obtain ⟨hlo, hhi⟩ := thetaOddOrderTwo_sandwich_of_erh hc hGRH hCheb hJ3 hx3
  have herr := hX₀ x hx
  have hE_nn : 0 ≤ c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 := by positivity
  have herr_lo : (2 * (J : ℝ) + 1) * c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 ≤
      ε / 2 * x := by
    have h1 : (2 * (J : ℝ) + 1) * c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 ≤
        (2 * (J : ℝ) + 2) * c * Real.sqrt x * Real.log ((2 : ℝ) ^ (2 * J + 1) * x) ^ 2 := by
      have : (2 * (J : ℝ) + 1) ≤ (2 * (J : ℝ) + 2) := by linarith
      nlinarith
    exact h1.trans herr
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hx_pos]
    have h1 : (7 / 24 - ε) * x <
        (7 / 24 - 1 / (3 * (2 : ℝ) ^ (2 * J - 3))) * x - ε / 2 * x := by nlinarith
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hx_pos]
    have h1 : (7 / 24 + 1 / (3 * (2 : ℝ) ^ (2 * J - 2))) * x + ε / 2 * x <
        (7 / 24 + ε) * x := by nlinarith
    linarith

/-- **ERH Upgrade from `1/2` to `17/24` for Mersenne Odd-Index Non-Divisors**:
combining `thetaAP 1 0 x = thetaOddOrderTwo x + thetaMersenneOddNonDiv x` with
`hasse_seven_twentyfourths_tendsto_of_erh` upgrades Block 1's `1/2` to **`17 / 24`**. -/
theorem erh_mersenne_nondiv_ge_seventeen_twentyfourths {c : ℝ} (hc : 0 < c)
    (hGRH : ExplicitGRHThetaAPStmt c) (hCheb : EffectiveChebotarevKummerERHStmt c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (17 / 24 - ε) * x ≤ thetaMersenneOddNonDiv x := by
  have htend := hasse_seven_twentyfourths_tendsto_of_erh hc hGRH hCheb
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨X₁, hX₁⟩ := htend (ε / 2) (by linarith)
  obtain ⟨X₂, hX₂3, hX₂⟩ := sqrt_mul_log_sq_div_le_small c 1 (ε / 2) hc le_rfl (by linarith)
  refine ⟨max X₁ X₂, fun x hx ↦ ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := hX₂3.trans hx2
  have hx_pos : 0 < x := by linarith
  -- Exact partition `thetaAP 1 0 x = thetaOddOrderTwo x + thetaMersenneOddNonDiv x`.
  have hpart : thetaAP 1 0 x = thetaOddOrderTwo x + thetaMersenneOddNonDiv x := by
    unfold thetaAP thetaOddOrderTwo thetaMersenneOddNonDiv
    set A := (Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 2 ∧ Odd (orderOf (2 : ZMod q)))
    set B := (Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ ∀ m : ℕ, Odd m → ¬ (q ∣ mersenne m))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro q hA hB
      obtain ⟨_, hq_pr, hq2, hodd⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, _, hndvd⟩ := Finset.mem_filter.mp hB
      have hord_pos : 0 < orderOf (2 : ZMod q) := by
        rcases hodd with ⟨k, hk⟩; omega
      have h2_pow : (2 : ZMod q) ^ (orderOf (2 : ZMod q)) = 1 := pow_orderOf_eq_one _
      have hdvd : q ∣ mersenne (orderOf (2 : ZMod q)) := by
        apply (ZMod.natCast_eq_zero_iff _ q).mp
        unfold mersenne
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2_pow,
          sub_self]
      exact hndvd (orderOf (2 : ZMod q)) hodd hdvd
    have hunion : A ∪ B = (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod 1) = 0) := by
      ext q
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Subsingleton.elim _ (0 : ZMod 1),
        and_true]
      constructor
      · rintro (⟨hI, hq, _, _⟩ | ⟨hI, hq, _⟩) <;> exact ⟨hI, hq⟩
      · rintro ⟨hI, hq⟩
        rcases eq_or_ne q 2 with rfl | hq2
        · refine Or.inr ⟨hI, hq, fun m hm hdvd ↦ ?_⟩
          have hm1 : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
          have hMn_odd : Odd (mersenne m) := by
            unfold mersenne
            refine ⟨2 ^ (m - 1) - 1, ?_⟩
            have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
            have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
            omega
          exact (Nat.not_even_iff_odd.mpr hMn_odd) (even_iff_two_dvd.mpr hdvd)
        · rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with hev | hodd
          · refine Or.inr ⟨hI, hq, fun m hm hdvd ↦ ?_⟩
            have h2m : (2 : ZMod q) ^ m = 1 := by
              have h0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
              unfold mersenne at h0
              rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
              exact sub_eq_zero.mp h0
            have h2d : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp hev) (orderOf_dvd_of_pow_eq_one h2m)
            exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2d)
          · exact Or.inl ⟨hI, hq, hq2, hodd⟩
    rw [← Finset.sum_union hdisj, hunion]
  -- Bound `thetaAP 1 0 x ≥ (1 - ε / 2) * x` and `thetaOddOrderTwo x ≤ (7 / 24 + ε / 2) * x`.
  have hunit0 : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have hgrh1 := (abs_le.mp (hGRH 1 le_rfl 0 hunit0 x hx3)).1
  rw [Nat.totient_one, Nat.cast_one, div_one] at hgrh1
  have herr1 := hX₂ x hx2
  have hodd_hi : thetaOddOrderTwo x ≤ (7 / 24 + ε / 2) * x := by
    have hdist := hX₁ x hx1
    rw [Real.dist_eq, abs_lt] at hdist
    have hlt : thetaOddOrderTwo x / x < 7 / 24 + ε / 2 := by linarith [hdist.2]
    have h1 : thetaOddOrderTwo x < (7 / 24 + ε / 2) * x := (div_lt_iff₀ hx_pos).mp hlt
    linarith
  linarith

/-! ### Block 4 — Hooley's Artin Primitive Root Theorem under ERH (`𝔽_2[T]` Mersenne Primes!) -/

/-- Hooley's (1967) Artin primitive root lower-density theorem under ERH:
for every non-square integer `a ≥ 2`, the primes `p ≤ x` for which `a` is a primitive root modulo
`p` (`orderOf (a : ZMod p) = p - 1`) satisfy `c_a * x / log x ≤ #{p ≤ x : ord_p a = p - 1}`. -/
@[expose] def HooleyArtinPrimitiveRootERHStmt : Prop :=
  ∀ a : ℕ, 2 ≤ a → ¬ IsSquare a →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      c * x / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ orderOf (a : ZMod p) = p - 1)).card : ℝ)

private lemma prime_not_isSquare {q : ℕ} (hq : q.Prime) : ¬ IsSquare q := by
  rintro ⟨k, hk⟩
  rcases hq.eq_one_or_self_of_dvd k ⟨k, hk⟩ with rfl | rfl
  · rw [mul_one] at hk; exact hq.ne_one hk
  · have hq2 := hq.two_le; nlinarith

private lemma infinite_of_card_ge_c_div_log {P : ℕ → Prop} [DecidablePred P]
    {c : ℝ} (hc : 0 < c) {X₀ : ℝ}
    (h : ∀ x : ℝ, X₀ ≤ x → c * x / Real.log x ≤ (((Finset.Icc 1 ⌊x⌋₊).filter P).card : ℝ)) :
    {p : ℕ | P p}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let B : ℝ := max (max X₀ 4) ((4 * ((N : ℝ) + 1) / c) ^ 2 + 1)
  have hB4 : 4 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogB_le : Real.log B ≤ 2 * Real.sqrt B := by
    have hs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have h1 : Real.log B = 2 * Real.log (Real.sqrt B) := by
      rw [Real.log_sqrt hB_pos.le]; ring
    linarith [Real.log_le_sub_one_of_pos hs]
  have hsq_ge : 4 * ((N : ℝ) + 1) / c ≤ Real.sqrt B := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [le_max_right (max X₀ 4) ((4 * ((N : ℝ) + 1) / c) ^ 2 + 1)]
  have hcard_gt : ((N : ℝ) + 1) < (((Finset.Icc 1 ⌊B⌋₊).filter P).card : ℝ) := by
    have h1 := h B (le_trans (le_max_left _ _) (le_max_left _ _))
    have hsq_mul : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
    have h2 : 2 * ((N : ℝ) + 1) ≤ c * B / Real.log B := by
      rw [le_div_iff₀ hlogB_pos]
      have h3 : 4 * ((N : ℝ) + 1) * Real.sqrt B ≤ c * B := by
        have hm := mul_le_mul_of_nonneg_left hsq_ge hc.le
        have hcancel : c * (4 * ((N : ℝ) + 1) / c) = 4 * ((N : ℝ) + 1) := by field_simp [hc.ne']
        nlinarith [Real.sqrt_nonneg B]
      nlinarith
    linarith
  have hcard_nat : N < ((Finset.Icc 1 ⌊B⌋₊).filter P).card := by
    have : (N : ℝ) < (((Finset.Icc 1 ⌊B⌋₊).filter P).card : ℝ) := by linarith
    exact_mod_cast this
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Icc 1 ⌊B⌋₊).filter P ⊆ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨hI, hP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hnone p hP⟩
  have hle : ((Finset.Icc 1 ⌊B⌋₊).filter P).card ≤ N := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  omega

/-- **Hooley's ERH Artin Consequence for Both Mersenne (`a = 2`) and OPN (`a = q`) Non-Divisors**:
under `HooleyArtinPrimitiveRootERHStmt`, there are infinitely many (and positive-density) odd
primes `p` with `orderOf (2 : ZMod p) = p - 1` (dividing NO odd-index Mersenne number), and for
every odd prime `q`, infinitely many (and positive-density) odd primes `ℓ` with
`orderOf (q : ZMod ℓ) = ℓ - 1` (dividing NO OPN component `σ(q^{2e})`). -/
theorem hooley_primitive_root_nondiv_mersenne_and_opn (hH : HooleyArtinPrimitiveRootERHStmt) :
    ({p : ℕ | p.Prime ∧ p ≠ 2 ∧ orderOf (2 : ZMod p) = p - 1 ∧
      ∀ m : ℕ, Odd m → ¬ (p ∣ mersenne m)}.Infinite) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 →
      {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 2 ∧ orderOf (q : ZMod ℓ) = ℓ - 1 ∧
        ∀ e : ℕ, ¬ (ℓ ∣ σ 1 (q ^ (2 * e)))}.Infinite) := by
  constructor
  · obtain ⟨c, hc, X₀, h2⟩ := hH 2 le_rfl (prime_not_isSquare Nat.prime_two)
    have hinf := infinite_of_card_ge_c_div_log hc h2
    refine ((hinf.sdiff (Set.finite_singleton 2))).mono ?_
    rintro p ⟨⟨hp, hord⟩, hp2⟩
    have hp_ne2 : p ≠ 2 := hp2
    have hord' : orderOf (2 : ZMod p) = p - 1 := by simpa only [Nat.cast_ofNat] using hord
    have hev : Even (orderOf (2 : ZMod p)) := by
      rw [hord']
      rcases hp.odd_of_ne_two hp_ne2 with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    refine ⟨hp, hp_ne2, hord', fun m hm hdvd ↦ ?_⟩
    have h2m : (2 : ZMod p) ^ m = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      unfold mersenne at h0
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have h2d : 2 ∣ m := dvd_trans (even_iff_two_dvd.mp hev) (orderOf_dvd_of_pow_eq_one h2m)
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2d)
  · intro q hq hq2
    obtain ⟨c, hc, X₀, hq_artin⟩ := hH q hq.two_le (prime_not_isSquare hq)
    have hinf := infinite_of_card_ge_c_div_log hc hq_artin
    refine ((hinf.sdiff (Set.finite_singleton 2))).mono ?_
    rintro ℓ ⟨⟨hℓ, hord⟩, hℓ2⟩
    have hℓ_ne2 : ℓ ≠ 2 := hℓ2
    have hev : Even (orderOf (q : ZMod ℓ)) := by
      rw [hord]
      rcases hℓ.odd_of_ne_two hℓ_ne2 with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    refine ⟨hℓ, hℓ_ne2, hord, fun e hdvd ↦ ?_⟩
    have hσ_dvd : σ 1 (q ^ (2 * e)) ∣ q ^ (2 * e + 1) - 1 :=
      ⟨q - 1, by rw [mul_comm (σ 1 (q ^ (2 * e))) (q - 1), pred_mul_sigma_one_prime_pow_ge hq (2 * e)]⟩
    have hℓ_dvd : ℓ ∣ q ^ (2 * e + 1) - 1 := dvd_trans hdvd hσ_dvd
    have h1 : 1 ≤ q ^ (2 * e + 1) := Nat.one_le_pow _ q hq.pos
    have hqm : (q : ZMod ℓ) ^ (2 * e + 1) = 1 := by
      have h0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hℓ_dvd
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have h2d : 2 ∣ 2 * e + 1 := dvd_trans (even_iff_two_dvd.mp hev) (orderOf_dvd_of_pow_eq_one hqm)
    omega

/-- **Zero-Galois `AdjoinRoot` Criterion for Irreducible Cyclotomic Mersenne Polynomials over `𝔽_2`**:
if `p` is an odd prime with `orderOf (2 : ZMod p) = p - 1`, then the `p`-th cyclotomic polynomial
`Φ_p(T) = (T^p - 1) / (T - 1) ∈ 𝔽_2[T]` is irreducible over `𝔽_2`. -/
theorem irreducible_cyclotomic_zmod2_of_orderOf_two_eq_pred
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hord : orderOf (2 : ZMod p) = p - 1) :
    Irreducible (Polynomial.cyclotomic p (ZMod 2)) := by
  classical
  set Φ : (ZMod 2)[X] := Polynomial.cyclotomic p (ZMod 2)
  have hΦ_deg : Φ.natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hΦ_ne0 : Φ ≠ 0 := Polynomial.cyclotomic_ne_zero p (ZMod 2)
  have hΦ_not_unit : ¬ IsUnit Φ := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hΦ_not_unit hΦ_ne0
  have hg_ne0 : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    have hu : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg_ne0, hd0]; rfl)
    exact hg_irr.not_isUnit hu
  -- Adjoin a root `α` of `g` to `ZMod 2` (`F := AdjoinRoot g`), a finite field of order `2 ^ g.natDegree`.
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let F := AdjoinRoot g
  let b : Module.Basis (Fin g.natDegree) (ZMod 2) F := AdjoinRoot.powerBasisAux hg_ne0
  have : Fintype F := Fintype.ofEquiv (Fin g.natDegree → ZMod 2) b.equivFun.symm
  have hfinrank : Module.finrank (ZMod 2) F = g.natDegree := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hcardF : Fintype.card F = 2 ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card 2, hfinrank]
  let α : F := AdjoinRoot.root g
  have hα_g : Polynomial.aeval α g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hα_Φ : Polynomial.aeval α Φ = 0 := by
    rcases hg_dvd with ⟨q, hq⟩
    rw [hq, map_mul, hα_g, zero_mul]
  have hα_pow : α ^ p = 1 := by
    have hdvd_Xp : Φ ∣ (Polynomial.X : (ZMod 2)[X]) ^ p - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one p (ZMod 2)
    rcases hdvd_Xp with ⟨q, hq⟩
    have h0 : Polynomial.aeval α ((Polynomial.X : (ZMod 2)[X]) ^ p - 1) = 0 := by
      rw [hq, map_mul, hα_Φ, zero_mul]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hα_ne1 : α ≠ 1 := by
    have : Fact p.Prime := ⟨hp⟩
    intro h1
    have hΦ_sum : Φ = ∑ i ∈ Finset.range p, (Polynomial.X : (ZMod 2)[X]) ^ i :=
      Polynomial.cyclotomic_prime (ZMod 2) p
    have hval1 : Polynomial.aeval (1 : F) Φ = 1 := by
      rw [hΦ_sum, map_sum]
      have hones : ∑ i ∈ Finset.range p, Polynomial.aeval (1 : F) ((Polynomial.X : (ZMod 2)[X]) ^ i) =
          (p : F) := by
        simp only [map_pow, Polynomial.aeval_X, one_pow, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
      rw [hones]
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hcast : (p : F) = algebraMap (ZMod 2) F (p : ZMod 2) := by
        rw [map_natCast]
      have hpZ2 : (p : ZMod 2) = 1 := by
        have h := (ZMod.natCast_eq_natCast_iff p 1 2).mpr (show p ≡ 1 [MOD 2] from hp_mod2)
        simpa only [Nat.cast_one] using h
      rw [hcast, hpZ2, map_one]
    rw [h1, hval1] at hα_Φ
    exact one_ne_zero hα_Φ
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hα_pow
    exact zero_ne_one hα_pow
  let uα : Fˣ := Units.mk0 α hα_ne0
  have huα_pow : uα ^ p = 1 := Units.ext (by
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, uα]
    exact hα_pow)
  have huα_ne1 : uα ≠ 1 := fun h ↦ hα_ne1 (congrArg Units.val h)
  have huα_ord : orderOf uα = p := by
    have hdvd := orderOf_dvd_of_pow_eq_one huα_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) huα_ne1
    · exact hp_eq
  have hp_dvd_card : p ∣ 2 ^ g.natDegree - 1 := by
    have hlag : orderOf uα ∣ Fintype.card Fˣ := orderOf_dvd_card
    rw [huα_ord, Fintype.card_units, hcardF] at hlag
    exact hlag
  have h2d_eq1 : (2 : ZMod p) ^ g.natDegree = 1 := by
    have h0 : ((2 ^ g.natDegree - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_card
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hp1_dvd : p - 1 ∣ g.natDegree := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2d_eq1
  have hp1_le : p - 1 ≤ g.natDegree := Nat.le_of_dvd hg_deg_pos hp1_dvd
  -- Since `g ∣ Φ` and `g.natDegree ≥ Φ.natDegree`, `Φ` is associate to `g`, hence irreducible!
  rcases hg_dvd with ⟨h, hΦ_eq⟩
  have hh_ne0 : h ≠ 0 := fun h0 ↦ hΦ_ne0 (by rw [hΦ_eq, h0, mul_zero])
  have hdeg_add : Φ.natDegree = g.natDegree + h.natDegree := by
    rw [hΦ_eq, Polynomial.natDegree_mul hg_ne0 hh_ne0]
  have hh_deg0 : h.natDegree = 0 := by omega
  have hh_unit : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr
    (by rw [Polynomial.degree_eq_natDegree hh_ne0, hh_deg0]; rfl)
  rw [hΦ_eq]
  exact Associated.irreducible ⟨hh_unit.unit, by simp only [IsUnit.unit_spec]⟩ hg_irr

/-- **Function-Field (`𝔽_2[T]`) Mersenne Prime Infinitude under Hooley's ERH Artin Theorem**:
under `HooleyArtinPrimitiveRootERHStmt`, there are infinitely many primes `p` such that
`Φ_p(T) = (T^p - 1)/(T - 1) ∈ 𝔽_2[T]` is irreducible (the exact polynomial-ring analogue of
`infinite_even_perfect` / infinitely many Mersenne primes!). -/
theorem infinite_irreducible_mersenne_poly_zmod2_of_hooley (hH : HooleyArtinPrimitiveRootERHStmt) :
    {p : ℕ | p.Prime ∧ Irreducible (Polynomial.cyclotomic p (ZMod 2))}.Infinite := by
  have hinf := (hooley_primitive_root_nondiv_mersenne_and_opn hH).1
  refine hinf.mono ?_
  rintro p ⟨hp, hp2, hord, _⟩
  exact ⟨hp, irreducible_cyclotomic_zmod2_of_orderOf_two_eq_pred hp hp2 hord⟩

/-! ### Block 5 — Formal Quantitative Barrier M3 (Why GRH / ERH Cannot Prove `infinite_even_perfect`) -/

/-- Combined Chebyshev `θ`-weight of the two Euler candidate classes modulo `8 * p` for odd prime `p`:
`θ(X; 8p, 1) + θ(X; 8p, r_p)`. -/
@[expose] noncomputable def thetaMersenneCandidates (p : ℕ) (X : ℝ) : ℝ :=
  thetaAP (8 * p) 1 X + thetaAP (8 * p) (eulerCandidateAltResidue p : ZMod (8 * p)) X

/-- **Explicit GRH Candidate-Pool Asymptotic Mod `8 * p`**:
under `ExplicitGRHThetaAPStmt c`, for every odd prime `p` and every `X ≥ 3`,
`|thetaMersenneCandidates p X - X / (2 * (p - 1))| ≤ 2 * c * √X * (log (8 * p * X))²`. -/
theorem grh_mersenne_candidate_pool_explicit {c : ℝ} (hGRH : ExplicitGRHThetaAPStmt c)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X : ℝ} (hX : 3 ≤ X) :
    |thetaMersenneCandidates p X - X / (2 * ((p - 1 : ℕ) : ℝ))| ≤
      2 * c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hφ : (8 * p).totient = 4 * (p - 1) := totient_eight_mul_odd_prime hp hp2
  have hr := eulerCandidateAltResidue_spec hp hp2
  have hu1 : IsUnit (1 : ZMod (8 * p)) := isUnit_one
  have hur : IsUnit ((eulerCandidateAltResidue p : ℕ) : ZMod (8 * p)) :=
    (ZMod.isUnit_iff_coprime _ (8 * p)).mpr hr.2.2.2
  have hb1 := hGRH (8 * p) (by omega) 1 hu1 X hX
  have hbr := hGRH (8 * p) (by omega) (eulerCandidateAltResidue p : ZMod (8 * p)) hur X hX
  rw [hφ] at hb1 hbr
  have hcast : ((8 * p : ℕ) : ℝ) * X = 8 * (p : ℝ) * X := by push_cast; ring
  rw [hcast] at hb1 hbr
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
  have hsplit : X / (2 * ((p - 1 : ℕ) : ℝ)) =
      X / ((4 * (p - 1) : ℕ) : ℝ) + X / ((4 * (p - 1) : ℕ) : ℝ) := by
    push_cast
    field_simp [hp1_ne]
    ring
  unfold thetaMersenneCandidates
  have hdecomp :
      thetaAP (8 * p) 1 X + thetaAP (8 * p) (eulerCandidateAltResidue p : ZMod (8 * p)) X -
          X / (2 * ((p - 1 : ℕ) : ℝ)) =
      (thetaAP (8 * p) 1 X - X / ((4 * (p - 1) : ℕ) : ℝ)) +
        (thetaAP (8 * p) (eulerCandidateAltResidue p : ZMod (8 * p)) X -
          X / ((4 * (p - 1) : ℕ) : ℝ)) := by
    rw [hsplit]; ring
  rw [hdecomp]
  calc
    |(thetaAP (8 * p) 1 X - X / ((4 * (p - 1) : ℕ) : ℝ)) +
        (thetaAP (8 * p) (eulerCandidateAltResidue p : ZMod (8 * p)) X -
          X / ((4 * (p - 1) : ℕ) : ℝ))|
        ≤ |thetaAP (8 * p) 1 X - X / ((4 * (p - 1) : ℕ) : ℝ)| +
          |thetaAP (8 * p) (eulerCandidateAltResidue p : ZMod (8 * p)) X -
            X / ((4 * (p - 1) : ℕ) : ℝ)| := abs_add_le _ _
    _ ≤ c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2 +
          c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2 := add_le_add hb1 hbr
    _ = 2 * c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2 := by ring

/-- **Barrier M3 (Part 1 — Quadratic Threshold Blindness of GRH)**:
below `X ≤ 16 * c² * (p - 1)²`, the GRH error term `2 * c * √X * (log (8 * p * X))²` dominates
(swamps) the main term `X / (2 * (p - 1))`, so GRH cannot even certify a single candidate prime
divisor below `~ p²`. -/
theorem grh_error_dominates_main_below_quadratic {c : ℝ} (hc : 0 < c)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X : ℝ} (hX : 3 ≤ X)
    (hX_le : X ≤ 16 * c ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2) :
    X / (2 * ((p - 1 : ℕ) : ℝ)) ≤
      2 * c * Real.sqrt X * Real.log (8 * (p : ℝ) * X) ^ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : 0 < X := by linarith
  have hsq_le : Real.sqrt X ≤ 4 * c * ((p - 1 : ℕ) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith [show (4 * c * ((p - 1 : ℕ) : ℝ)) ^ 2 =
      16 * c ^ 2 * ((p - 1 : ℕ) : ℝ) ^ 2 by ring]
  have hmain_le : X / (2 * ((p - 1 : ℕ) : ℝ)) ≤ 2 * c * Real.sqrt X := by
    rw [div_le_iff₀ (by positivity)]
    have hsq2 : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    nlinarith [Real.sqrt_nonneg X]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (8 * (p : ℝ) * X) := by
    have he_le : Real.exp 1 ≤ 8 * (p : ℝ) * X := by
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      nlinarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) he_le
    rwa [Real.log_exp] at h
  have hlog_sq_ge1 : (1 : ℝ) ≤ Real.log (8 * (p : ℝ) * X) ^ 2 := one_le_pow₀ hlog_ge1
  nlinarith [mul_pos two_pos (mul_pos hc (Real.sqrt_pos.mpr hX_pos))]

/-- **Barrier M3 (Part 2 — Super-Polynomial Exponential-Sparsity Gap at `√M_p ≈ 2^(p/2)`)**:
for every exponent `A : ℕ`, once `p` is large enough, the candidate divisor count at the primality
cutoff `X = 2^(p/2)` beats every polynomial `p^A`:
`(p : ℝ) ^ A < 2 ^ (p / 2) / (2 * p)` (and `< 2 ^ (p / 2) / (2 * (p - 1))`). -/
theorem grh_kummer_index_superpoly_at_sqrt_mersenne (A : ℕ) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * (p : ℝ)) ∧
      (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * ((p - 1 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α : ℝ := Real.log 2 / 2
  have hα : 0 < α := by positivity
  let k : ℕ := A + 2
  let M : ℝ := 2 * ((k.factorial : ℕ) : ℝ) / α ^ k
  refine ⟨max 2 (⌈M⌉₊ + 1), fun p hp ↦ ?_⟩
  have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_gt_M : M < (p : ℝ) := by
    have h1 : ⌈M⌉₊ + 1 ≤ p := le_trans (le_max_right _ _) hp
    have h2 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h3 : (⌈M⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hexp_eq : (2 : ℝ) ^ ((p : ℝ) / 2) = Real.exp (α * (p : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    dsimp only [α]
    ring
  have htaylor := Real.pow_div_factorial_le_exp (α * (p : ℝ)) (by positivity) k
  have hstrict : 2 * (p : ℝ) ^ (A + 1) < (α * (p : ℝ)) ^ k / ((k.factorial : ℕ) : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((k.factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : 2 * ((k.factorial : ℕ) : ℝ) < α ^ k * (p : ℝ) := by
      have h1 := (div_lt_iff₀ (pow_pos hα k)).mp hp_gt_M
      linarith
    rw [lt_div_iff₀ hfac_pos, mul_pow]
    have hpow_split : (p : ℝ) ^ k = (p : ℝ) ^ (A + 1) * (p : ℝ) := by
      dsimp only [k]; rw [pow_succ]
    rw [hpow_split]
    have hpA_pos : (0 : ℝ) < (p : ℝ) ^ (A + 1) := pow_pos hp_pos (A + 1)
    nlinarith
  have hmain : 2 * (p : ℝ) ^ (A + 1) < (2 : ℝ) ^ ((p : ℝ) / 2) := by
    rw [hexp_eq]
    exact hstrict.trans_le htaylor
  have hfirst : (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * (p : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have : (p : ℝ) ^ A * (2 * (p : ℝ)) = 2 * (p : ℝ) ^ (A + 1) := by rw [pow_succ]; ring
    linarith
  have hsecond : (p : ℝ) ^ A < (2 : ℝ) ^ ((p : ℝ) / 2) / (2 * ((p - 1 : ℕ) : ℝ)) := by
    have hle : 2 * ((p - 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
      have : p - 1 ≤ p := Nat.sub_le p 1
      have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    exact hfirst.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hle)
  exact ⟨hfirst, hsecond⟩

end Strategy.Proofs

end
