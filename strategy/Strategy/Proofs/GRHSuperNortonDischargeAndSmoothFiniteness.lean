module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.CyclotomicResidueDensity
public import Strategy.Proofs.RestrainedBigOmega
public import Strategy.Proofs.SuperNortonPastenCoupling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.MinFacMod210
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SubTwoTotientSylvesterGapAndExponentBarrier
import Strategy.Proofs.TierCThreeFourthsHighOmegaAndPinch
import Strategy.Proofs.UniformAndBoundedExpFiniteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GRH Super-Norton Discharge, Smooth-Exponent Finiteness, and Unconditional Non-Tier-C Wall

100% pure Mathlib `v4.37.0` formalization (ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`,
ZERO new global `instance` [`IMP-06`], ZERO `MeasureTheory` integrals):

- **Block 1**: Smooth-exponent cyclotomic residue classes `allowedClassesSmooth`, CRT density upper
  bound `card_allowedClassesSmooth_div_totient_le`, and OPN membership
  `opn_smooth_mem_allowedClasses` (for both Euler and non-Euler primes).
- **Block 2**: Zero-integral GRH dyadic Euler product collapse `grh_ap_euler_prod_lt` and
  geometric-slab prime reciprocal sum bound `grh_slab_prime_recip_sum_le` using
  `log_le_eight_mul_rpow_one_eighth` (guarded with `2 ≤ k₀` and no `2 r ≤ X` shortcut).
- **Block 3**: Generalized GRH Super-Norton for unbounded `PS`-smooth exponents
  `explicit_grh_smooth_super_norton`, complete discharge of ALL three Super-Norton bridges
  (`explicit_grh_super_norton_bridge_exists`, `super_norton_concentration_of_grh`,
  `super_norton_high_exp_count_of_grh`), and GRH finiteness corollaries
  (`finite_opn_of_grh_poly_omega_and_smooth_exp`, `finite_opn_of_grh_sharp_quadratic_spread`,
  `finite_opn_of_grh_spread_lt_two`).
- **Block 4**: 100% unconditional pure-`ℕ` Non-Tier-C super-exponential Euler-prime wall
  (`opn_non_tierC_superexp_euler_prime_unconditional`, `n.minFac ≤ 356 ∧ omega n ≤ 1554`) +
  finiteness corollary, Regime II polynomial-spread minimal-exponent tightening
  (`opn_poly_spread_regime_two_forces_small_emin`), and Descartes anti-spoof filter
  (`descartes_grh_super_norton_anti_spoof`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — `allowedClassesSmooth` & CRT Density -/

/-- The reduced residue classes `a ∈ (ZMod (primorialOdd L))ˣ` avoiding all roots of `Φ_r` modulo
every odd prime `ℓ ≤ L` for at least one prime `r ∈ PS`. -/
@[expose] def allowedClassesSmooth (PS : Finset ℕ) (L : ℕ) : Finset (ZMod (primorialOdd L))ˣ :=
  letI : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  @Finset.filter (ZMod (primorialOdd L))ˣ _
    (fun a ↦ (inferInstance : Decidable (∃ r ∈ PS, ∀ ℓ ∈ oddPrimesUpTo L,
      (∑ i ∈ Finset.range r, (a : ZMod (primorialOdd L)).val ^ i) % ℓ ≠ 0)))
    Finset.univ

theorem mem_allowedClassesSmooth {PS : Finset ℕ} {L : ℕ} {a : (ZMod (primorialOdd L))ˣ} :
    a ∈ allowedClassesSmooth PS L ↔
      ∃ r ∈ PS, ∀ ℓ ∈ oddPrimesUpTo L,
        (∑ i ∈ Finset.range r, (a : ZMod (primorialOdd L)).val ^ i) % ℓ ≠ 0 := by
  unfold allowedClassesSmooth
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_allowedClassesSmooth_iff_castHom {PS : Finset ℕ} {L : ℕ}
    {a : (ZMod (primorialOdd L))ˣ} :
    a ∈ allowedClassesSmooth PS L ↔
      ∃ r ∈ PS, ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
        (∑ i ∈ Finset.range r,
          (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
            (a : ZMod (primorialOdd L))) ^ i) ≠ 0 := by
  have : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  rw [mem_allowedClassesSmooth]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ forall₂_congr fun ℓ hℓ ↦ ?_
  have hcast :
      ((∑ i ∈ Finset.range r, (a : ZMod (primorialOdd L)).val ^ i : ℕ) : ZMod ℓ) =
        ∑ i ∈ Finset.range r,
          (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
            (a : ZMod (primorialOdd L))) ^ i := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← map_natCast (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)),
      ZMod.natCast_zmod_val]
  rw [← hcast, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem geom_sum_mul_eq_grh {R : Type*} [CommSemiring R] (x : R) (r m : ℕ) :
    (∑ i ∈ Finset.range r, x ^ i) * (∑ t ∈ Finset.range m, x ^ (r * t)) =
      ∑ i ∈ Finset.range (r * m), x ^ i := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]

private theorem natCard_units_mul_grh {m n : ℕ} (hcop : m.Coprime n)
    (Pm : (ZMod m)ˣ → Prop) (Pn : (ZMod n)ˣ → Prop) :
    Nat.card { a : (ZMod (m * n))ˣ //
      Pm (ZMod.unitsMap (dvd_mul_right m n) a) ∧
      Pn (ZMod.unitsMap (dvd_mul_left n m) a) } =
    Nat.card { b : (ZMod m)ˣ // Pm b } * Nat.card { c : (ZMod n)ˣ // Pn c } := by
  let e : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he1 : ∀ a : (ZMod (m * n))ˣ, (e a).1 = ZMod.unitsMap (dvd_mul_right m n) a := fun a ↦ by
    apply Units.ext
    change (ZMod.chineseRemainder hcop (a : ZMod (m * n))).1 =
      ((ZMod.unitsMap (dvd_mul_right m n) a : (ZMod m)ˣ) : ZMod m)
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
    change (ZMod.castHom (Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m))
      (ZMod m × ZMod n) (a : ZMod (m * n))).1 = ZMod.cast (a : ZMod (m * n))
    rw [ZMod.castHom_apply, Prod.fst_zmod_cast]
  have he2 : ∀ a : (ZMod (m * n))ˣ, (e a).2 = ZMod.unitsMap (dvd_mul_left n m) a := fun a ↦ by
    apply Units.ext
    change (ZMod.chineseRemainder hcop (a : ZMod (m * n))).2 =
      ((ZMod.unitsMap (dvd_mul_left n m) a : (ZMod n)ˣ) : ZMod n)
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
    change (ZMod.castHom (Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m))
      (ZMod m × ZMod n) (a : ZMod (m * n))).2 = ZMod.cast (a : ZMod (m * n))
    rw [ZMod.castHom_apply, Prod.snd_zmod_cast]
  let eSub : { a : (ZMod (m * n))ˣ //
      Pm (ZMod.unitsMap (dvd_mul_right m n) a) ∧
      Pn (ZMod.unitsMap (dvd_mul_left n m) a) } ≃
      { b : (ZMod m)ˣ // Pm b } × { c : (ZMod n)ˣ // Pn c } :=
    { toFun := fun ⟨a, ha1, ha2⟩ ↦ (⟨(e a).1, he1 a ▸ ha1⟩, ⟨(e a).2, he2 a ▸ ha2⟩)
      invFun := fun ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ ↦
        ⟨e.symm (b, c),
          by rw [← he1, e.apply_symm_apply]; exact hb,
          by rw [← he2, e.apply_symm_apply]; exact hc⟩
      left_inv := fun ⟨a, _, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp only [e.apply_symm_apply] }
  rw [Nat.card_congr eSub, Nat.card_prod]

private theorem natCard_units_prod_primes_grh (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (P : ∀ ℓ, (ZMod ℓ)ˣ → Prop) (M : ℕ) (hM : M = ∏ ℓ ∈ S, ℓ)
    (hdvd : ∀ ℓ ∈ S, ℓ ∣ M) :
    Nat.card { a : (ZMod M)ˣ //
      ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a) } =
    ∏ ℓ ∈ S, Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    simp only [Finset.prod_empty] at hM ⊢; subst hM
    let e1 : { a : (ZMod 1)ˣ //
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ (∅ : Finset ℕ)), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a) } ≃ (ZMod 1)ˣ :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, fun _ hℓ ↦ absurd hℓ (Finset.notMem_empty _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_one]
  | insert p S hp ih =>
    rw [Finset.prod_insert hp] at hM; subst hM
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set N := ∏ ℓ ∈ S, ℓ
    have hcop : Nat.Coprime p N := Nat.Coprime.prod_right fun ℓ hℓ ↦
      (Nat.coprime_primes hp_pr (hS_pr ℓ hℓ)).mpr fun h ↦ hp (h ▸ hℓ)
    have hdvd_S : ∀ ℓ ∈ S, ℓ ∣ N := fun ℓ hℓ ↦ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ
    have hiff : ∀ a : (ZMod (p * N))ˣ,
        (∀ (ℓ : ℕ) (hℓ : ℓ ∈ insert p S), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a)) ↔
        (P p (ZMod.unitsMap (dvd_mul_right p N) a) ∧
          ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S),
            P ℓ (ZMod.unitsMap (hdvd_S ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N p) a))) := fun a ↦ by
      constructor
      · intro h
        refine ⟨h p (Finset.mem_insert_self p S), fun ℓ hℓ ↦ ?_⟩
        have hcomp :
            ZMod.unitsMap (hdvd_S ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N p) a) =
            ZMod.unitsMap (hdvd ℓ (Finset.mem_insert_of_mem hℓ)) a :=
          DFunLike.congr_fun (ZMod.unitsMap_comp (hdvd_S ℓ hℓ) (dvd_mul_left N p)) a
        rw [hcomp]
        exact h ℓ (Finset.mem_insert_of_mem hℓ)
      · rintro ⟨hpP, hSP⟩ ℓ hℓ
        rcases Finset.mem_insert.mp hℓ with rfl | hℓS
        · exact hpP
        · have hcomp :
              ZMod.unitsMap (hdvd ℓ hℓ) a =
              ZMod.unitsMap (hdvd_S ℓ hℓS) (ZMod.unitsMap (dvd_mul_left N p) a) :=
            (DFunLike.congr_fun (ZMod.unitsMap_comp (hdvd_S ℓ hℓS) (dvd_mul_left N p)) a).symm
          rw [hcomp]
          exact hSP ℓ hℓS
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
      natCard_units_mul_grh hcop (P p)
        (fun c : (ZMod N)ˣ ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S), P ℓ (ZMod.unitsMap (hdvd_S ℓ hℓ) c)),
      ih hS_pr N rfl hdvd_S, Finset.prod_insert hp]

/-- **CRT density upper bound** for `allowedClassesSmooth PS L`:
`|allowedClassesSmooth PS L| / φ(primorialOdd L) ≤ ∑_{r ∈ PS} ∏_{ℓ ≤ L, ℓ ≡ 1 [r]} (1 - (r - 1)/(ℓ - 1))`. -/
theorem card_allowedClassesSmooth_div_totient_le (PS : Finset ℕ)
    (hPS : ∀ r ∈ PS, r.Prime) (L : ℕ) :
    ((allowedClassesSmooth PS L).card : ℝ) / ((primorialOdd L).totient : ℝ) ≤
      ∑ r ∈ PS,
        ∏ ℓ ∈ (oddPrimesUpTo L).filter (fun ℓ ↦ ℓ % r = 1),
          (1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1)) := by
  classical
  have : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  have hφ_pos : (0 : ℝ) < ((primorialOdd L).totient : ℝ) :=
    Nat.cast_pos.mpr (primorialOdd_totient_pos L)
  let S : ℕ → Finset (ZMod (primorialOdd L))ˣ := fun r ↦
    Finset.univ.filter fun a ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
      (∑ i ∈ Finset.range r,
        (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
          (a : ZMod (primorialOdd L))) ^ i) ≠ 0
  have hsub : allowedClassesSmooth PS L ⊆ PS.biUnion S := by
    intro a ha
    rw [mem_allowedClassesSmooth_iff_castHom] at ha
    rcases ha with ⟨r, hr, hcond⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hcond⟩⟩
  have hdiv_union :
      ((allowedClassesSmooth PS L).card : ℝ) / ((primorialOdd L).totient : ℝ) ≤
        ∑ r ∈ PS, ((S r).card : ℝ) / ((primorialOdd L).totient : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le) hφ_pos.le
  refine hdiv_union.trans (Finset.sum_le_sum fun r hr ↦ ?_)
  have hr_pr : r.Prime := hPS r hr
  let P : ∀ ℓ, (ZMod ℓ)ˣ → Prop := fun ℓ b ↦
    ℓ % r = 1 → (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) ≠ 0
  let Rr : Finset (ZMod (primorialOdd L))ˣ :=
    Finset.univ.filter fun a ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
      P ℓ (ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a)
  have hS_sub_R : S r ⊆ Rr := by
    intro a ha
    have ha_cond := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun ℓ hℓ _ hsum0 ↦ ?_⟩
    have hval_eq :
        ((ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a : (ZMod ℓ)ˣ) : ZMod ℓ) =
          ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ) (a : ZMod (primorialOdd L)) := by
      rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
    rw [hval_eq] at hsum0
    exact ha_cond ℓ hℓ hsum0
  have hRr_card : Rr.card = ∏ ℓ ∈ oddPrimesUpTo L, Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } := by
    have h1 : Rr.card = Nat.card { a : (ZMod (primorialOdd L))ˣ //
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
          P ℓ (ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a) } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    exact natCard_units_prod_primes_grh (oddPrimesUpTo L)
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2) P (primorialOdd L) rfl
      (fun _ hℓ ↦ dvd_primorialOdd_of_mem hℓ)
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card hS_sub_R)) hφ_pos.le).trans (le_of_eq ?_)
  rw [hRr_card, primorialOdd_totient]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hfactor : ∀ ℓ ∈ oddPrimesUpTo L,
      (Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } : ℝ) / ((ℓ - 1 : ℕ) : ℝ) =
        if ℓ % r = 1 then 1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) else 1 := by
    intro ℓ hℓ
    have hℓ_pr : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
    have : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pr.two_le
      linarith
    rw [Nat.cast_sub hℓ_pr.one_le, Nat.cast_one]
    split_ifs with hmod
    · have hmodEq : ℓ ≡ 1 [MOD r] := by rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr_pr.one_lt]
      have hroots := card_roots_phi_prime_zmod hr_pr hℓ_pr hmodEq
      have hcard_P : Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } = (ℓ - 1) - (r - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦ P ℓ b) =
            Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦
              ¬ (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) = 0) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hmod, true_imp_iff]
        rw [hEq]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod ℓ)ˣ))
          (fun b : (ZMod ℓ)ˣ ↦ (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) = 0)
        rw [Finset.card_univ, ZMod.card_units, hroots] at hsum; omega
      have hr_le_ℓ : r ≤ ℓ := by
        have hdiv : ℓ = r * (ℓ / r) + 1 := by have := Nat.div_add_mod ℓ r; omega
        rcases Nat.eq_zero_or_pos (ℓ / r) with h0 | hpos
        · rw [h0, mul_zero, zero_add] at hdiv; have := hℓ_pr.two_le; omega
        · nlinarith
      rw [hcard_P, Nat.cast_sub (by omega), Nat.cast_sub hℓ_pr.one_le,
        Nat.cast_sub hr_pr.one_le, Nat.cast_one]
      field_simp [hℓ_sub_pos.ne']
    · have hcard_P : Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } = ℓ - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦ P ℓ b) = Finset.univ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hmod, false_implies]
        rw [hEq, Finset.card_univ, ZMod.card_units]
      rw [hcard_P, Nat.cast_sub hℓ_pr.one_le, Nat.cast_one]
      exact div_self hℓ_sub_pos.ne'
  rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- **OPN smooth-exponent residue membership** (works for BOTH Euler and non-Euler primes `q ∣ n`):
whenever `L < n.minFac` and `q ∈ n.primeFactors` satisfies `∃ r ∈ PS, r ∣ n.factorization q + 1`,
the unit residue class of `q` modulo `primorialOdd L` lies in `allowedClassesSmooth PS L`. -/
theorem opn_smooth_mem_allowedClasses {n L q : ℕ} {PS : Finset ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n) (hmin : L < n.minFac)
    (hq : q ∈ n.primeFactors) (hsmooth : ∃ r ∈ PS, r ∣ n.factorization q + 1) :
    ∃ hcop : Nat.Coprime q (primorialOdd L),
      ZMod.unitOfCoprime q hcop ∈ allowedClassesSmooth PS L := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ge : n.minFac ≤ q :=
    Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hq)
  have hcop : Nat.Coprime q (primorialOdd L) := coprime_primorialOdd_of_lt hq_pr (by omega)
  refine ⟨hcop, ?_⟩
  rw [mem_allowedClassesSmooth_iff_castHom]
  rcases hsmooth with ⟨r, hrPS, hr_dvd⟩
  refine ⟨r, hrPS, fun ℓ hℓ hsum0 ↦ ?_⟩
  have hℓ_m := Finset.mem_filter.mp hℓ
  have hℓ_pr : ℓ.Prime := hℓ_m.2
  have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_m.1).1
  have hℓL : ℓ ≤ L := (Finset.mem_Icc.mp hℓ_m.1).2
  have hcast :
      ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
        ((ZMod.unitOfCoprime q hcop : (ZMod (primorialOdd L))ˣ) : ZMod (primorialOdd L)) =
      (q : ZMod ℓ) := by
    rw [ZMod.coe_unitOfCoprime, map_natCast]
  simp_rw [hcast] at hsum0
  have hℓ_dvd_sum : ℓ ∣ ∑ i ∈ Finset.range r, q ^ i :=
    (ZMod.natCast_eq_zero_iff _ ℓ).mp (by push_cast; exact hsum0)
  rcases hr_dvd with ⟨m, hm⟩
  have hsum_dvd_σ : (∑ i ∈ Finset.range r, q ^ i) ∣ σ 1 (q ^ n.factorization q) := by
    rw [sigma_one_prime_pow hq_pr, hm]
    exact ⟨∑ t ∈ Finset.range m, q ^ (r * t), (geom_sum_mul_eq_grh q r m).symm⟩
  have hσ_dvd_2n : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne]
    exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hq
  have hℓ_dvd_n : ℓ ∣ n :=
    (hℓ_pr.dvd_mul.mp (dvd_trans hℓ_dvd_sum (dvd_trans hsum_dvd_σ hσ_dvd_2n))).resolve_left
      fun h2 ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
  have hmin_le : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ_pr.two_le hℓ_dvd_n
  omega

/-! ### Block 2 — Zero-Integral GRH Dyadic Euler Product & Geometric-Slab Reciprocal Sum -/

/-- Elementary `1/8`-power log bound (avoids any `2 r ≤ X` shortcut): `log t ≤ 8 * t ^ (1/8)`. -/
theorem log_le_eight_mul_rpow_one_eighth {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 8 * t ^ ((1 : ℝ) / 8) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ((1 : ℝ) / 8))
  rw [Real.log_rpow ht] at h1
  linarith

private lemma log_le_twentyfour_rpow_grh {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 24 * t ^ ((1 : ℝ) / 24) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ((1 : ℝ) / 24))
  rw [Real.log_rpow ht] at h1
  linarith

private lemma one_lt_log_three_grh : (1 : ℝ) < Real.log 3 := by
  have h := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3)
  rwa [Real.log_exp] at h

private lemma thetaAP_err_rpow_three_fourths {c : ℝ} (hc : 0 < c)
    (hθ : ExplicitGRHThetaAPStmt c) {q : ℕ} (hq : 1 ≤ q) {a : ZMod q} (ha : IsUnit a)
    {x : ℝ} (hx : 3 ≤ x) :
    |thetaAP q a x - x / (q.totient : ℝ)| ≤
      64 * c * (q : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hqx_ge1 : (1 : ℝ) ≤ (q : ℝ) * x := by nlinarith
  have hlog_le : Real.log ((q : ℝ) * x) ≤ 8 * ((q : ℝ) * x) ^ ((1 : ℝ) / 8) :=
    log_le_eight_mul_rpow_one_eighth (mul_pos hq_pos hx_pos)
  have hlog_sq : Real.log ((q : ℝ) * x) ^ 2 ≤ 64 * ((q : ℝ) * x) ^ ((1 : ℝ) / 4) := by
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hqx_ge1) hlog_le 2
    have hrpow : (((q : ℝ) * x) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = ((q : ℝ) * x) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc Real.log ((q : ℝ) * x) ^ 2
        ≤ (8 * ((q : ℝ) * x) ^ ((1 : ℝ) / 8)) ^ 2 := hsq
      _ = 64 * (((q : ℝ) * x) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) := by ring
      _ = 64 * ((q : ℝ) * x) ^ ((1 : ℝ) / 4) := by rw [hrpow]
  have hmul_id : Real.sqrt x * (64 * ((q : ℝ) * x) ^ ((1 : ℝ) / 4)) =
      64 * (q : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hq_pos.le hx_pos.le]
    have hx34 : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    calc x ^ ((1 : ℝ) / 2) * (64 * ((q : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)))
        = 64 * (q : ℝ) ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * (q : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by rw [hx34]
  calc |thetaAP q a x - x / (q.totient : ℝ)|
      ≤ c * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2 := hθ q hq a ha x hx
    _ ≤ c * Real.sqrt x * (64 * ((q : ℝ) * x) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = c * (Real.sqrt x * (64 * ((q : ℝ) * x) ^ ((1 : ℝ) / 4))) := by ring
    _ = 64 * c * (q : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by rw [hmul_id]; ring

private lemma thetaAP_sub_eq_Ioc_grh {q : ℕ} {a : ZMod q} {x y : ℝ} (hxy : x ≤ y) :
    thetaAP q a y - thetaAP q a x =
      ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a),
        Real.log (p : ℝ) := by
  have hfl : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hunion : Finset.Icc 1 ⌊y⌋₊ = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  unfold thetaAP
  rw [hunion, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
  ring

private lemma sum_biUnion_le_grh {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

private lemma sum_range_sub_grh (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (j + 1) - f j) = f n - f 0 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_Ico_sub_grh (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private lemma geom_sum_le_inv_one_sub_grh {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 / (1 - ρ) := by
  have hmul : (1 - ρ) * ∑ j ∈ Finset.range N, ρ ^ j = 1 - ρ ^ N := by
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h1 : (1 - ρ) * ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg hρ0 N]
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma grh_ap_euler_prod_lt_uniform {c : ℝ} (hc : 0 < c)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ExplicitGRHThetaAPStmt c →
      ((allowedClassesSmooth PS L).card : ℝ) / ((primorialOdd L).totient : ℝ) < δ := by
  by_cases hPS_empty : PS = ∅
  · subst hPS_empty
    refine ⟨0, fun _ ↦ ?_⟩
    have h := card_allowedClassesSmooth_div_totient_le ∅ (fun r hr ↦ (hPS r hr).1) 0
    rw [Finset.sum_empty] at h
    linarith
  · have hPS_ne : PS.Nonempty := Finset.ne_empty_iff_nonempty.mp hPS_empty
    set R : ℕ := PS.sup id
    set c1 : ℝ := max 1 c
    have hc1_ge1 : (1 : ℝ) ≤ c1 := le_max_left 1 c
    have hc_le_c1 : c ≤ c1 := le_max_right 1 c
    set k₀ : ℕ := max 2 ⌈(400 * c1 * (R : ℝ) ^ 2) ^ 4⌉₊
    have hk₀_ge2 : 2 ≤ k₀ := le_max_left _ _
    set M_exp : ℝ := 4 * Real.log (max 1 ((PS.card : ℝ) / δ)) + 1
    set K : ℕ := max k₀ ⌈((k₀ : ℝ) + 1) * Real.exp M_exp⌉₊
    have hk₀_le_K : k₀ ≤ K := le_max_left _ _
    refine ⟨2 ^ K, fun hθ ↦ ?_⟩
    have hcrt := card_allowedClassesSmooth_div_totient_le PS (fun r hr ↦ (hPS r hr).1) (2 ^ K)
    refine hcrt.trans_lt ?_
    have hcard_pos : (0 : ℝ) < (PS.card : ℝ) := Nat.cast_pos.mpr hPS_ne.card_pos
    have hsum_eq : ∑ _r ∈ PS, δ / (PS.card : ℝ) = δ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    rw [← hsum_eq]
    refine Finset.sum_lt_sum_of_nonempty hPS_ne fun r hr ↦ ?_
    have hr_pr : r.Prime := (hPS r hr).1
    have hr_odd : Odd r := (hPS r hr).2
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_le_R : r ≤ R := Finset.le_sup (f := id) hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    set Sr := (oddPrimesUpTo (2 ^ K)).filter (fun ℓ ↦ ℓ % r = 1)
    have hprod_exp :
        ∏ ℓ ∈ Sr, (1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1)) ≤
          Real.exp (-(∑ ℓ ∈ Sr, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1))) := by
      calc ∏ ℓ ∈ Sr, (1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1))
          ≤ ∏ ℓ ∈ Sr, Real.exp (-(((r : ℝ) - 1) / ((ℓ : ℝ) - 1))) := by
            refine Finset.prod_le_prod₀ (fun ℓ hℓ ↦ ?_) (fun ℓ _ ↦ ?_)
            · have hℓ_m := Finset.mem_filter.mp hℓ
              have hℓ_pr : ℓ.Prime := (Finset.mem_filter.mp hℓ_m.1).2
              have hℓ_gt_r : r < ℓ := by
                have hdiv : ℓ = r * (ℓ / r) + 1 := by
                  have := Nat.div_add_mod ℓ r; have := hℓ_m.2; omega
                rcases Nat.eq_zero_or_pos (ℓ / r) with h0 | hpos
                · rw [h0, mul_zero, zero_add] at hdiv; have := hℓ_pr.two_le; omega
                · nlinarith
              have hle1 : ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) ≤ 1 := by
                have hltR : (r : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_gt_r
                rw [div_le_one (by linarith)]; linarith
              linarith
            · linarith [Real.add_one_le_exp (-(((r : ℝ) - 1) / ((ℓ : ℝ) - 1)))]
        _ = Real.exp (∑ ℓ ∈ Sr, -(((r : ℝ) - 1) / ((ℓ : ℝ) - 1))) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(∑ ℓ ∈ Sr, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1))) := by rw [Finset.sum_neg_distrib]
    let B : ℕ → Finset ℕ := fun k ↦
      (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1)
    have hdisj_B : Set.PairwiseDisjoint (↑(Finset.Ico k₀ K)) B := by
      intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_
      have hI1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
      have hI2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have hle : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hsub_Sr : (Finset.Ico k₀ K).biUnion B ⊆ Sr := by
      intro ℓ hℓ
      rcases Finset.mem_biUnion.mp hℓ with ⟨k, hk, hℓB⟩
      have hk_m := Finset.mem_Ico.mp hk
      have hℓ_m := Finset.mem_filter.mp hℓB
      have hI := Finset.mem_Ioc.mp hℓ_m.1
      have h4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hK_le : 2 ^ (k + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hℓ_m.2.1⟩, hℓ_m.2.2⟩
    have hblock_lb : ∀ k ∈ Finset.Ico k₀ K,
        1 / (4 * ((k : ℝ) + 1)) ≤ ∑ ℓ ∈ B k, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) := by
      intro k hk
      have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
      set X : ℝ := ((2 ^ k : ℕ) : ℝ)
      have hX4 : (4 : ℝ) ≤ X := by
        have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        dsimp only [X]; exact_mod_cast this
      have hX_pos : 0 < X := by linarith
      have h2X_eq : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * X := by
        dsimp only [X]; rw [pow_succ']; push_cast; ring
      have hBk_eq : B k = (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ZMod r) = (1 : ZMod r)) := by
        ext ℓ
        have hfl1 : ⌊X⌋₊ = 2 ^ k := Nat.floor_natCast (2 ^ k)
        have hfl2 : ⌊2 * X⌋₊ = 2 ^ (k + 1) := by rw [← h2X_eq]; exact Nat.floor_natCast _
        simp only [B, Finset.mem_filter, hfl1, hfl2]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        rw [show (1 : ZMod r) = ((1 : ℕ) : ZMod r) by norm_num, ZMod.natCast_eq_natCast_iff]
        change ℓ % r = 1 ↔ ℓ % r = 1 % r
        rw [Nat.mod_eq_of_lt hr_pr.one_lt]
      have hθ_diff : ∑ ℓ ∈ B k, Real.log (ℓ : ℝ) = thetaAP r 1 (2 * X) - thetaAP r 1 X := by
        rw [hBk_eq, thetaAP_sub_eq_Ioc_grh (by linarith)]
      have herr1 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ (by omega)
        (isUnit_one : IsUnit (1 : ZMod r)) (by linarith : 3 ≤ X))).2
      have herr2 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ (by omega)
        (isUnit_one : IsUnit (1 : ZMod r)) (by linarith : 3 ≤ 2 * X))).1
      have hφr : (r.totient : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.totient_prime hr_pr, Nat.cast_sub hr_pr.one_le, Nat.cast_one]
      rw [hφr] at herr1 herr2
      have h2_34 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hsum_34 : (2 * X) ^ ((3 : ℝ) / 4) + X ^ ((3 : ℝ) / 4) ≤ 3 * X ^ ((3 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le]
        nlinarith [Real.rpow_nonneg hX_pos.le ((3 : ℝ) / 4)]
      have hX_big : (400 * c1 * (R : ℝ) ^ 2) ^ 4 ≤ X := by
        have h1 : (400 * c1 * (R : ℝ) ^ 2) ^ 4 ≤ (k₀ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
        have h2 : (k₀ : ℝ) ≤ X := by
          have : k₀ ≤ 2 ^ k := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) hk_ge)
          dsimp only [X]; exact_mod_cast this
        linarith
      have hX14 : 400 * c1 * (R : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 4) := by
        have hpow := Real.rpow_le_rpow (by positivity) hX_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (400 * c1 * (R : ℝ) ^ 2) 4, ← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow; exact hpow
      have hr14_le : (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (r : ℝ) := by
        calc (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (r : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr_pr.one_le) (by norm_num)
          _ = (r : ℝ) := Real.rpow_one _
      have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hr_le_R
      have hcoef : 384 * c * ((r : ℝ) - 1) * (r : ℝ) ^ ((1 : ℝ) / 4) ≤ X ^ ((1 : ℝ) / 4) := by
        have h1 : ((r : ℝ) - 1) * (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) ^ 2 := by
          have : (r : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) := hr14_le.trans hrR
          have : (r : ℝ) - 1 ≤ (R : ℝ) := by linarith
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ r by positivity) ((1 : ℝ) / 4)]
        nlinarith [show (0 : ℝ) ≤ (R : ℝ) ^ 2 by positivity]
      have herr_le : 192 * c * (r : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) ≤
          X / (2 * ((r : ℝ) - 1)) := by
        have hmul := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hX_pos.le ((3 : ℝ) / 4))
        have hx1 : X ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) = X := by
          rw [← Real.rpow_add hX_pos]; norm_num
        rw [hx1] at hmul
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hsum_log_lb : X / (2 * ((r : ℝ) - 1)) ≤ ∑ ℓ ∈ B k, Real.log (ℓ : ℝ) := by
        rw [hθ_diff]
        have h1 : 2 * X / ((r : ℝ) - 1) - X / ((r : ℝ) - 1) = X / ((r : ℝ) - 1) := by ring
        have h2 : 64 * c * (r : ℝ) ^ ((1 : ℝ) / 4) * ((2 * X) ^ ((3 : ℝ) / 4) + X ^ ((3 : ℝ) / 4)) ≤
            192 * c * (r : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) := by
          have hnn : 0 ≤ 64 * c * (r : ℝ) ^ ((1 : ℝ) / 4) := by positivity
          have := mul_le_mul_of_nonneg_left hsum_34 hnn
          linarith
        have h3 : X / ((r : ℝ) - 1) - X / (2 * ((r : ℝ) - 1)) = X / (2 * ((r : ℝ) - 1)) := by
          field_simp [hr1_pos.ne']; ring
        linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hterm : ∀ ℓ ∈ B k,
          ((r : ℝ) - 1) / (2 * X * ((k : ℝ) + 1)) * Real.log (ℓ : ℝ) ≤
            ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) := by
        intro ℓ hℓ
        have hℓ_m := Finset.mem_filter.mp hℓ
        have hI := Finset.mem_Ioc.mp hℓ_m.1
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_m.2.1.pos
        have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_m.2.1.two_le
          linarith
        have hℓ_le_2X : (ℓ : ℝ) ≤ 2 * X := by rw [← h2X_eq]; exact_mod_cast hI.2
        have hlog_ℓ : Real.log (ℓ : ℝ) ≤ (k : ℝ) + 1 := by
          calc Real.log (ℓ : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
                Real.log_le_log hℓ_pos (by exact_mod_cast hI.2)
            _ = ((k : ℝ) + 1) * Real.log 2 := by push_cast; rw [Real.log_pow]; push_cast; ring
            _ ≤ ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hk1_pos.le
            _ = (k : ℝ) + 1 := mul_one _
        have hdiv_le : Real.log (ℓ : ℝ) / (2 * X * ((k : ℝ) + 1)) ≤ 1 / ((ℓ : ℝ) - 1) := by
          rw [div_le_div_iff₀ (by positivity) hℓ_sub_pos]
          have h1 : Real.log (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ ((k : ℝ) + 1) * (2 * X) :=
            mul_le_mul hlog_ℓ (by linarith) hℓ_sub_pos.le hk1_pos.le
          linarith
        have := mul_le_mul_of_nonneg_left hdiv_le hr1_pos.le
        calc ((r : ℝ) - 1) / (2 * X * ((k : ℝ) + 1)) * Real.log (ℓ : ℝ)
            = ((r : ℝ) - 1) * (Real.log (ℓ : ℝ) / (2 * X * ((k : ℝ) + 1))) := by ring
          _ ≤ ((r : ℝ) - 1) * (1 / ((ℓ : ℝ) - 1)) := this
          _ = ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) := by ring
      calc 1 / (4 * ((k : ℝ) + 1))
          = ((r : ℝ) - 1) / (2 * X * ((k : ℝ) + 1)) * (X / (2 * ((r : ℝ) - 1))) := by
            field_simp [hX_pos.ne', hr1_pos.ne', hk1_pos.ne']; ring
        _ ≤ ((r : ℝ) - 1) / (2 * X * ((k : ℝ) + 1)) * ∑ ℓ ∈ B k, Real.log (ℓ : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_log_lb (by positivity)
        _ = ∑ ℓ ∈ B k, ((r : ℝ) - 1) / (2 * X * ((k : ℝ) + 1)) * Real.log (ℓ : ℝ) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ ℓ ∈ B k, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) := Finset.sum_le_sum hterm
    have hsum_Sr_lb : (1 / 4 : ℝ) * (Real.log ((K : ℝ) + 1) - Real.log ((k₀ : ℝ) + 1)) ≤
        ∑ ℓ ∈ Sr, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) := by
      have hstep : ∀ k ∈ Finset.Ico k₀ K,
          Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        intro k _
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
        rw [Real.log_div hk2.ne' hk1.ne'] at h
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
          push_cast; field_simp [hk1.ne']; ring
        linarith
      calc (1 / 4 : ℝ) * (Real.log ((K : ℝ) + 1) - Real.log ((k₀ : ℝ) + 1))
          = (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico k₀ K,
              (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1)) := by
            rw [sum_Ico_sub_grh (fun j ↦ Real.log ((j : ℝ) + 1)) hk₀_le_K]
        _ ≤ (1 / 4 : ℝ) * ∑ k ∈ Finset.Ico k₀ K, (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by norm_num)
        _ = ∑ k ∈ Finset.Ico k₀ K, 1 / (4 * ((k : ℝ) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [one_div_mul_one_div]
        _ ≤ ∑ k ∈ Finset.Ico k₀ K, ∑ ℓ ∈ B k, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) :=
            Finset.sum_le_sum hblock_lb
        _ = ∑ ℓ ∈ (Finset.Ico k₀ K).biUnion B, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) :=
            (Finset.sum_biUnion hdisj_B).symm
        _ ≤ ∑ ℓ ∈ Sr, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Sr fun ℓ hℓ _ ↦ by
              have hℓ_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
              have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_pr.two_le
              exact div_nonneg hr1_pos.le (by linarith)
    have hK_log : Real.log ((PS.card : ℝ) / δ) <
        (1 / 4 : ℝ) * (Real.log ((K : ℝ) + 1) - Real.log ((k₀ : ℝ) + 1)) := by
      have hK_gt : ((k₀ : ℝ) + 1) * Real.exp M_exp < (K : ℝ) + 1 := by
        have h1 : ((k₀ : ℝ) + 1) * Real.exp M_exp ≤ (K : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right k₀ _))
        linarith
      have hlog_lt := Real.log_lt_log (by positivity) hK_gt
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_lt
      have hlog_le : Real.log ((PS.card : ℝ) / δ) ≤ Real.log (max 1 ((PS.card : ℝ) / δ)) :=
        Real.log_le_log (div_pos hcard_pos hδ) (le_max_right _ _)
      dsimp only [M_exp] at hlog_lt
      linarith
    calc ∏ ℓ ∈ Sr, (1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1))
        ≤ Real.exp (-(∑ ℓ ∈ Sr, ((r : ℝ) - 1) / ((ℓ : ℝ) - 1))) := hprod_exp
      _ < Real.exp (-Real.log ((PS.card : ℝ) / δ)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = δ / (PS.card : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ), inv_div]

/-- **Zero-integral GRH dyadic Euler product collapse**: under `ExplicitGRHThetaAPStmt c` (`0 < c`),
for every finite set `PS` of odd primes and `δ > 0`, there exists `L` such that
`|allowedClassesSmooth PS L| / φ(primorialOdd L) < δ`. -/
theorem grh_ap_euler_prod_lt {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ((allowedClassesSmooth PS L).card : ℝ) / ((primorialOdd L).totient : ℝ) < δ :=
  let ⟨L, hL⟩ := grh_ap_euler_prod_lt_uniform hc PS hPS hδ
  ⟨L, hL hθ⟩

/-- **Zero-integral geometric-slab GRH prime reciprocal sum upper bound**: for ANY `M ≥ 1`,
`U : Finset (ZMod M)ˣ`, `0 < η ≤ 1/2`, and `3 ≤ a < b`, using `⌈log(b/a)/log(1+η)⌉` geometric
slabs `(a (1+η)^j, a (1+η)^{j+1}]`,
`∑_{p ∈ (a, b], p prime, p mod M ∈ U} 1/p ≤ (|U|/φ(M)) ((1+η) log(log b / log a) + η / log a) + 960 c |U| M^(1/4) / (η a^(1/4))`. -/
theorem grh_slab_prime_recip_sum_le
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {M : ℕ} (hM : 1 ≤ M) (U : Finset (ZMod M)ˣ)
    {η a b : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (ha : 3 ≤ a) (hab : a < b) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ U, (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ) ≤
      ((U.card : ℝ) / (M.totient : ℝ)) *
        ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
      960 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / (η * a ^ ((1 : ℝ) / 4)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hloga_gt1 : 1 < Real.log a :=
    one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) ha)
  have hloga_pos : 0 < Real.log a := by linarith
  have hlogb_gt : Real.log a < Real.log b := Real.log_lt_log ha_pos hab
  have hlogb_pos : 0 < Real.log b := by linarith
  have h1η_gt1 : 1 < 1 + η := by linarith
  have hlog1η_pos : 0 < Real.log (1 + η) := Real.log_pos h1η_gt1
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  set N : ℕ := ⌈Real.log (b / a) / Real.log (1 + η)⌉₊
  have hN_pos : 1 ≤ N := by
    have hpos : 0 < Real.log (b / a) / Real.log (1 + η) :=
      div_pos (Real.log_pos ((one_lt_div ha_pos).mpr hab)) hlog1η_pos
    exact Nat.ceil_pos.mpr hpos
  let x : ℕ → ℝ := fun j ↦ a * (1 + η) ^ j
  have hx_ge3 : ∀ j, 3 ≤ x j := fun j ↦ by
    dsimp only [x]
    have h1 : (1 : ℝ) ≤ (1 + η) ^ j := one_le_pow₀ h1η_gt1.le
    nlinarith
  have hx_mono : ∀ j, x j ≤ x (j + 1) := fun j ↦ by
    dsimp only [x]; rw [pow_succ]
    have hpos : 0 < a * (1 + η) ^ j := mul_pos ha_pos (pow_pos (by linarith) j)
    nlinarith
  have hb_le_xN : b ≤ x N := by
    have h1 : Real.log (b / a) ≤ (N : ℝ) * Real.log (1 + η) :=
      (div_le_iff₀ hlog1η_pos).mp (Nat.le_ceil _)
    have h2 : Real.log b ≤ Real.log (x N) := by
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
      dsimp only [x]
      rw [Real.log_mul ha_pos.ne' (pow_ne_zero N (by linarith)), Real.log_pow]
      linarith
    exact (Real.log_le_log_iff hb_pos (by linarith [hx_ge3 N])).mp h2
  have hIoc_cov : ∀ m : ℕ, Finset.Ioc ⌊x 0⌋₊ ⌊x m⌋₊ ⊆
      (Finset.range m).biUnion (fun j ↦ Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊) := by
    intro m
    induction m with
    | zero => intro p hp; simp only [Finset.mem_Ioc] at hp; omega
    | succ m ih =>
      intro p hp
      rcases Finset.mem_Ioc.mp hp with ⟨hlo, hhi⟩
      by_cases hle : p ≤ ⌊x m⌋₊
      · have hm := ih (Finset.mem_Ioc.mpr ⟨hlo, hle⟩)
        rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hpj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hpj⟩
      · exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
          Finset.mem_Ioc.mpr ⟨by omega, hhi⟩⟩
  have hS_sub_U :
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ U, (p : ZMod M) = (u : ZMod M)) ⊆
        U.biUnion (fun u ↦ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, u, hu, hmod⟩
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hI, hpr, hmod⟩⟩
  have hper_u : ∀ u ∈ U,
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)),
        (1 : ℝ) / (p : ℝ) ≤
      (1 / (M.totient : ℝ)) * ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
      960 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (η * a ^ ((1 : ℝ) / 4)) := by
    intro u _
    have hcov_u :
        (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)) ⊆
          (Finset.range N).biUnion (fun j ↦ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hmod⟩
      have hx0 : x 0 = a := by dsimp only [x]; simp only [pow_zero, mul_one]
      have hI' : p ∈ Finset.Ioc ⌊x 0⌋₊ ⌊x N⌋₊ := by
        rcases Finset.mem_Ioc.mp hI with ⟨h1, h2⟩
        exact Finset.mem_Ioc.mpr ⟨hx0.symm ▸ h1, h2.trans (Nat.floor_mono hb_le_xN)⟩
      rcases Finset.mem_biUnion.mp (hIoc_cov N hI') with ⟨j, hj, hpj⟩
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hpj, hpr, hmod⟩⟩
    have hslab : ∀ j ∈ Finset.range N,
        ∑ p ∈ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ) ≤
          (1 / (M.totient : ℝ)) * (η / Real.log (x j)) +
            160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (x j) ^ ((1 : ℝ) / 4) := by
      intro j _
      have hxj3 := hx_ge3 j
      have hxj_pos : 0 < x j := by linarith
      have hlogxj_gt1 : 1 < Real.log (x j) :=
        one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) hxj3)
      have hlogxj_pos : 0 < Real.log (x j) := by linarith
      have hxj1_eq : x (j + 1) = (1 + η) * x j := by dsimp only [x]; rw [pow_succ]; ring
      have hterm_le : ∀ p ∈ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)),
          (1 : ℝ) / (p : ℝ) ≤ (1 / (x j * Real.log (x j))) * Real.log (p : ℝ) := by
        intro p hp
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hxp : x j < (p : ℝ) := (Nat.floor_lt hxj_pos.le).mp hI.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hlogp : Real.log (x j) ≤ Real.log (p : ℝ) := Real.log_le_log hxj_pos hxp.le
        rw [one_div_mul_eq_div, div_le_div_iff₀ hp_pos (mul_pos hxj_pos hlogxj_pos)]
        nlinarith
      have hθ_ub : thetaAP M (u : ZMod M) (x (j + 1)) - thetaAP M (u : ZMod M) (x j) ≤
          η * x j / (M.totient : ℝ) + 160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) * (x j) ^ ((3 : ℝ) / 4) := by
        have he1 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ hM u.isUnit hxj3)).1
        have he2 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ hM u.isUnit (hx_ge3 (j + 1)))).2
        have h1η34 : (1 + η) ^ ((3 : ℝ) / 4) ≤ 3 / 2 := by
          calc (1 + η) ^ ((3 : ℝ) / 4) ≤ (1 + η) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1η_gt1.le (by norm_num)
            _ = 1 + η := Real.rpow_one _
            _ ≤ 3 / 2 := by linarith
        have hsum34 : (x (j + 1)) ^ ((3 : ℝ) / 4) + (x j) ^ ((3 : ℝ) / 4) ≤
            (5 / 2 : ℝ) * (x j) ^ ((3 : ℝ) / 4) := by
          rw [hxj1_eq, Real.mul_rpow (by linarith) hxj_pos.le]
          nlinarith [Real.rpow_nonneg hxj_pos.le ((3 : ℝ) / 4)]
        have hdiff_main : x (j + 1) / (M.totient : ℝ) - x j / (M.totient : ℝ) =
            η * x j / (M.totient : ℝ) := by rw [hxj1_eq]; ring
        have herr_mul := mul_le_mul_of_nonneg_left hsum34
          (show 0 ≤ 64 * c * (M : ℝ) ^ ((1 : ℝ) / 4) by positivity)
        linarith
      have hstep1 :
          ∑ p ∈ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ) ≤
            (1 / (x j * Real.log (x j))) *
              (η * x j / (M.totient : ℝ) +
                160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) * (x j) ^ ((3 : ℝ) / 4)) := by
        calc _ ≤ ∑ p ∈ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
                (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)),
              (1 / (x j * Real.log (x j))) * Real.log (p : ℝ) := Finset.sum_le_sum hterm_le
          _ = (1 / (x j * Real.log (x j))) *
                (thetaAP M (u : ZMod M) (x (j + 1)) - thetaAP M (u : ZMod M) (x j)) := by
              rw [← Finset.mul_sum, thetaAP_sub_eq_Ioc_grh (hx_mono j)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hθ_ub (by positivity)
      have hterm1 : (1 / (x j * Real.log (x j))) * (η * x j / (M.totient : ℝ)) =
          (1 / (M.totient : ℝ)) * (η / Real.log (x j)) := by
        field_simp [hxj_pos.ne', hlogxj_pos.ne', hφ_pos.ne']
      have hterm2 : (1 / (x j * Real.log (x j))) *
            (160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) * (x j) ^ ((3 : ℝ) / 4)) ≤
          160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (x j) ^ ((1 : ℝ) / 4) := by
        have hx_split : (x j) ^ ((1 : ℝ) / 4) * (x j) ^ ((3 : ℝ) / 4) = x j := by
          rw [← Real.rpow_add hxj_pos]; norm_num
        have hEq : (1 / (x j * Real.log (x j))) *
              (160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) * (x j) ^ ((3 : ℝ) / 4)) =
            (160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (x j) ^ ((1 : ℝ) / 4)) / Real.log (x j) := by
          have h14_ne : (x j) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hxj_pos _).ne'
          field_simp [hxj_pos.ne', hlogxj_pos.ne', h14_ne]
          rw [mul_comm, hx_split]
        rw [hEq]
        exact div_le_self (by positivity) hlogxj_gt1.le
      rw [mul_add, hterm1] at hstep1
      linarith
    have hmain_sum : ∑ j ∈ Finset.range N, η / Real.log (x j) ≤
        (1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a := by
      have hN_eq : N = (N - 1) + 1 := by omega
      rw [hN_eq, Finset.sum_range_succ']
      have hx0 : x 0 = a := by dsimp only [x]; simp only [pow_zero, mul_one]
      rw [hx0]
      have hη_log : η ≤ (1 + η) * Real.log (1 + η) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 + η) by positivity)
        rw [one_div, Real.log_inv] at h
        have h1 : (1 + η)⁻¹ - 1 = -(η / (1 + η)) := by field_simp [show 1 + η ≠ 0 by linarith]; ring
        rw [h1] at h
        have h2 : η / (1 + η) ≤ Real.log (1 + η) := by linarith
        linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < 1 + η)).mp h2]
      have hstep : ∀ j ∈ Finset.range (N - 1),
          η / Real.log (x (j + 1)) ≤
            (1 + η) * (Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j))) := by
        intro j _
        have hLj : 0 < Real.log (x j) :=
          lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (hx_ge3 j)))
        have hLj1 : 0 < Real.log (x (j + 1)) :=
          lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (hx_ge3 (j + 1))))
        have hLdiff : Real.log (x (j + 1)) = Real.log (x j) + Real.log (1 + η) := by
          dsimp only [x]; rw [pow_succ, show a * ((1 + η) ^ j * (1 + η)) = (a * (1 + η) ^ j) * (1 + η) by ring,
            Real.log_mul (by positivity) (by linarith)]
        have hlog_step : Real.log (1 + η) / Real.log (x (j + 1)) ≤
            Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hLj hLj1)
          rw [Real.log_div hLj.ne' hLj1.ne'] at h
          have h1 : Real.log (x j) / Real.log (x (j + 1)) - 1 =
              -(Real.log (1 + η) / Real.log (x (j + 1))) := by
            rw [hLdiff]; field_simp [hLj1.ne']; ring
          linarith
        calc η / Real.log (x (j + 1))
            ≤ (1 + η) * Real.log (1 + η) / Real.log (x (j + 1)) :=
              div_le_div_of_nonneg_right hη_log hLj1.le
          _ = (1 + η) * (Real.log (1 + η) / Real.log (x (j + 1))) := by ring
          _ ≤ (1 + η) * (Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j))) :=
              mul_le_mul_of_nonneg_left hlog_step (by linarith)
      have hxNm1_le_b : Real.log (x (N - 1)) ≤ Real.log b := by
        have hlt : ((N - 1 : ℕ) : ℝ) < Real.log (b / a) / Real.log (1 + η) := by
          have hce := Nat.ceil_lt_add_one (div_nonneg
            (Real.log_nonneg ((one_le_div ha_pos).mpr hab.le)) hlog1η_pos.le)
          have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
            rw [Nat.cast_sub hN_pos, Nat.cast_one]; ring
          dsimp only [N] at hce ⊢; linarith
        have hmul := (lt_div_iff₀ hlog1η_pos).mp hlt
        rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hmul
        dsimp only [x]
        rw [Real.log_mul ha_pos.ne' (pow_ne_zero _ (by linarith)), Real.log_pow]
        linarith
      have htele : ∑ j ∈ Finset.range (N - 1),
            (Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j))) ≤
          Real.log (Real.log b / Real.log a) := by
        rw [sum_range_sub_grh (fun j ↦ Real.log (Real.log (x j))) (N - 1), hx0,
          ← Real.log_div (lt_of_lt_of_le (by linarith [one_lt_log_three_grh]) (Real.log_le_log (by norm_num) (hx_ge3 (N - 1)))).ne' hloga_pos.ne']
        exact Real.log_le_log
          (div_pos (by linarith [one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (hx_ge3 (N - 1)))]) hloga_pos)
          (div_le_div_of_nonneg_right hxNm1_le_b hloga_pos.le)
      have hsum_le : ∑ j ∈ Finset.range (N - 1), η / Real.log (x (j + 1)) ≤
          (1 + η) * Real.log (Real.log b / Real.log a) := by
        calc _ ≤ ∑ j ∈ Finset.range (N - 1),
              (1 + η) * (Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j))) :=
              Finset.sum_le_sum hstep
          _ = (1 + η) * ∑ j ∈ Finset.range (N - 1),
              (Real.log (Real.log (x (j + 1))) - Real.log (Real.log (x j))) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1 + η) * Real.log (Real.log b / Real.log a) :=
              mul_le_mul_of_nonneg_left htele (by linarith)
      linarith
    have herr_sum : ∑ j ∈ Finset.range N, (1 : ℝ) / (x j) ^ ((1 : ℝ) / 4) ≤
        6 / (η * a ^ ((1 : ℝ) / 4)) := by
      set w : ℝ := (1 + η) ^ ((1 : ℝ) / 4)
      have hw_gt1 : 1 < w := Real.one_lt_rpow h1η_gt1 (by norm_num)
      have hw_pos : 0 < w := by linarith
      have hw4 : w ^ 4 = 1 + η := by
        dsimp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      set ρ : ℝ := w⁻¹
      have hρ0 : 0 ≤ ρ := inv_nonneg.mpr hw_pos.le
      have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
      have hterm_eq : ∀ j : ℕ, (1 : ℝ) / (x j) ^ ((1 : ℝ) / 4) =
          (1 / a ^ ((1 : ℝ) / 4)) * ρ ^ j := by
        intro j
        dsimp only [x, ρ, w]
        rw [Real.mul_rpow ha_pos.le (pow_nonneg (by linarith) j), ← Real.rpow_natCast (1 + η) j,
          ← Real.rpow_mul (by linarith), mul_comm (j : ℝ) ((1 : ℝ) / 4),
          Real.rpow_mul (by linarith), Real.rpow_natCast, inv_pow]
        ring
      have h1_sub_ρ : 1 / (1 - ρ) ≤ 6 / η := by
        have hfactor : (w - 1) * (w ^ 3 + w ^ 2 + w + 1) = η := by nlinarith [hw4]
        have hpoly_le : w * (w ^ 3 + w ^ 2 + w + 1) ≤ 6 := by
          have hw_le : w ≤ w ^ 4 := by
            calc w = w ^ 1 := (pow_one w).symm
              _ ≤ w ^ 4 := pow_le_pow_right₀ hw_gt1.le (by decide)
          have hw2_le : w ^ 2 ≤ w ^ 4 := pow_le_pow_right₀ hw_gt1.le (by decide)
          have hw3_le : w ^ 3 ≤ w ^ 4 := pow_le_pow_right₀ hw_gt1.le (by decide)
          have : w * (w ^ 3 + w ^ 2 + w + 1) = w ^ 4 + w ^ 3 + w ^ 2 + w := by ring
          linarith
        have hden : 1 - ρ = (w - 1) / w := by dsimp only [ρ]; field_simp [hw_pos.ne']
        rw [hden, one_div_div, div_le_div_iff₀ (by linarith) hη0]
        nlinarith [hfactor, hpoly_le]
      calc ∑ j ∈ Finset.range N, (1 : ℝ) / (x j) ^ ((1 : ℝ) / 4)
          = ∑ j ∈ Finset.range N, (1 / a ^ ((1 : ℝ) / 4)) * ρ ^ j :=
            Finset.sum_congr rfl fun j _ ↦ hterm_eq j
        _ = (1 / a ^ ((1 : ℝ) / 4)) * ∑ j ∈ Finset.range N, ρ ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / a ^ ((1 : ℝ) / 4)) * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub_grh hρ0 hρ1 N) (by positivity)
        _ ≤ (1 / a ^ ((1 : ℝ) / 4)) * (6 / η) :=
            mul_le_mul_of_nonneg_left h1_sub_ρ (by positivity)
        _ = 6 / (η * a ^ ((1 : ℝ) / 4)) := by ring
    calc ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range N).biUnion (fun j ↦ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))), (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_u fun _ _ _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range N, ∑ p ∈ (Finset.Ioc ⌊x j⌋₊ ⌊x (j + 1)⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ) :=
            sum_biUnion_le_grh _ _ _ fun _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range N, ((1 / (M.totient : ℝ)) * (η / Real.log (x j)) +
              160 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (x j) ^ ((1 : ℝ) / 4)) :=
            Finset.sum_le_sum hslab
      _ = (1 / (M.totient : ℝ)) * (∑ j ∈ Finset.range N, η / Real.log (x j)) +
            (160 * c * (M : ℝ) ^ ((1 : ℝ) / 4)) *
              (∑ j ∈ Finset.range N, (1 : ℝ) / (x j) ^ ((1 : ℝ) / 4)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (1 / (M.totient : ℝ)) * ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
            (160 * c * (M : ℝ) ^ ((1 : ℝ) / 4)) * (6 / (η * a ^ ((1 : ℝ) / 4))) :=
            add_le_add (mul_le_mul_of_nonneg_left hmain_sum (by positivity))
              (mul_le_mul_of_nonneg_left herr_sum (by positivity))
      _ = (1 / (M.totient : ℝ)) * ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
            960 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (η * a ^ ((1 : ℝ) / 4)) := by ring
  calc ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ U, (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ U.biUnion (fun u ↦ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub_U fun _ _ _ ↦ by positivity
    _ ≤ ∑ u ∈ U, ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M)), (1 : ℝ) / (p : ℝ) :=
          sum_biUnion_le_grh _ _ _ fun _ ↦ by positivity
    _ ≤ ∑ _u ∈ U, ((1 / (M.totient : ℝ)) *
            ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
          960 * c * (M : ℝ) ^ ((1 : ℝ) / 4) / (η * a ^ ((1 : ℝ) / 4))) :=
          Finset.sum_le_sum hper_u
    _ = ((U.card : ℝ) / (M.totient : ℝ)) *
          ((1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a) +
        960 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / (η * a ^ ((1 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Block 3 — Generalized GRH Super-Norton & Complete Discharge of All 3 Bridges -/

private lemma opn_abundancy_log_grh {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n.minFac ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1) ∧
    Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
  have hn_ne1 : n ≠ 1 := by
    intro h1; rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hmf3 : 3 ≤ n.minFac := by
    have h2 : n.minFac ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h2 ▸ Nat.minFac_dvd n))
    have := hmf_pr.two_le; omega
  have hq_all : ∀ q ∈ n.primeFactors, q.Prime ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 :=
    fun q hq ↦ ⟨Nat.prime_of_mem_primeFactors hq,
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq),
      le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_le_P1 : n.minFac ≤ nthLargestPrimeFactor n 1 :=
    (hq_all n.minFac ((Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr
      ⟨hmf_pr, Nat.minFac_dvd n⟩)).2.2
  have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) <
      ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
  push_cast at hreal
  have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun q hq ↦ by
      exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_mul (by norm_num) hprod_pos.ne',
    Real.log_prod fun q hq ↦ by
      exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega),
    Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
  have hsum_log : Real.log 2 <
      ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
    refine lt_of_lt_of_le (by rw [Finset.sum_sub_distrib]; linarith :
      Real.log 2 < ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)))
      (Finset.sum_le_sum fun q hq ↦ ?_)
    have hq2 := (hq_all q hq).1.two_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos)
    rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1
    have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show q = (q - 1) + 1 by omega)
    have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 =
        1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by rw [hcast]; field_simp; ring
    linarith
  have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤
      1 / ((n.minFac : ℝ) - 1) := by
    have hIcc_tele : ∑ k ∈ Finset.Ico (n.minFac - 1) (nthLargestPrimeFactor n 1),
        (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
        1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) := by
      have h := sum_Ico_sub_grh (fun j ↦ -(1 / (j : ℝ))) (show n.minFac - 1 ≤ nthLargestPrimeFactor n 1 by omega)
      simp only [neg_sub_neg] at h; exact h
    have hIcc_eq : ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1),
        (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) := by
      rw [← hIcc_tele]
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
          by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩)
        (fun k₁ h1 k₂ h2 heq ↦ by
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega,
          by have := (Finset.mem_Ico.mp hj).2; omega⟩, by omega⟩)
        (fun k hk ↦ by
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [Nat.sub_add_cancel hk1])
    calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1),
            (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun q hq ↦ Finset.mem_Icc.mpr (hq_all q hq).2) fun k hk _ ↦
              sub_nonneg.mpr (one_div_le_one_div_of_le
                (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega))
                (by exact_mod_cast Nat.sub_le k 1))
      _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) := hIcc_eq
      _ ≤ 1 / ((n.minFac : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
  rw [Finset.sum_add_distrib] at hsum_log
  exact ⟨hmf3, hq_all, by linarith⟩

private lemma grh_slab_all_primes_le {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {η a b : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (ha : 3 ≤ a) (hab : a < b) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (1 + η) * Real.log (Real.log b / Real.log a) + η / Real.log a +
        960 * c / (η * a ^ ((1 : ℝ) / 4)) := by
  have h := grh_slab_prime_recip_sum_le hc hθ (M := 1) le_rfl (Finset.univ : Finset (ZMod 1)ˣ)
    hη0 hη1 ha hab
  have hfilt : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ (Finset.univ : Finset (ZMod 1)ˣ), (p : ZMod 1) = (u : ZMod 1)) =
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, 1, Subsingleton.elim _ _⟩⟩
  rw [hfilt, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_one] at h
  norm_num at h
  simpa only [one_div] using h

private theorem explicit_grh_smooth_super_norton_uniform
    {c : ℝ} (hc : 0 < c) (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ExplicitGRHThetaAPStmt c →
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
          (n.minFac : ℝ) ^ β →
        (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) := by
  set γ : ℝ := (max 1 β + 2) / 2
  have hγ_gt1 : 1 < γ := by dsimp only [γ]; linarith [le_max_left 1 β]
  have hγ_lt2 : γ < 2 := by dsimp only [γ]; linarith [max_lt (by norm_num : (1 : ℝ) < 2) hβ]
  have hβ_lt_γ : β < γ := by dsimp only [γ]; linarith [le_max_right 1 β]
  set gap : ℝ := Real.log 2 - Real.log γ
  have hgap : 0 < gap := sub_pos.mpr (Real.log_lt_log (by linarith) hγ_lt2)
  set η₁ : ℝ := min (1 / 2) (gap / 8)
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₁_le : η₁ ≤ 1 / 2 := min_le_left _ _
  have hη₁_gap : η₁ ≤ gap / 8 := min_le_right _ _
  set C_A : ℝ := (3 / 2 : ℝ) * Real.log (A + 1) + 1 / 2
  have hC_A_pos : 0 < C_A := by
    have : 0 < Real.log (A + 1) := Real.log_pos (by linarith)
    dsimp only [C_A]; linarith
  set δ : ℝ := gap / (4 * C_A)
  have hδ : 0 < δ := by positivity
  obtain ⟨L, hL⟩ := grh_ap_euler_prod_lt_uniform hc PS hPS hδ
  set M : ℕ := primorialOdd L
  set U := allowedClassesSmooth PS L
  set P1 : ℕ := max (max (L + 1) 4)
    (max ⌈(8 / gap) ^ (1 / (γ - β))⌉₊ (⌈32 / gap⌉₊ + 2))
  set P2 : ℕ := max ⌈(7680 * c / (η₁ * gap)) ^ 4⌉₊
    ⌈(15360 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / gap) ^ 4⌉₊
  refine ⟨max P1 P2, fun hθ n hodd hperf hmin hbad_card ↦ ?_⟩
  have hU_dens : (U.card : ℝ) / (M.totient : ℝ) < δ := hL hθ
  by_contra hω_le
  push Not at hω_le
  obtain ⟨hmf3, hq_all, hab⟩ := opn_abundancy_log_grh hodd hperf
  set p₁ : ℕ := n.minFac
  have hp1_ge_P1 : P1 ≤ p₁ := (le_max_left P1 P2).trans hmin
  have hp1_ge_P2 : P2 ≤ p₁ := (le_max_right P1 P2).trans hmin
  have hL_lt : L < p₁ := by
    have : L + 1 ≤ p₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hp1_ge_P1); omega
  have hp1_ge4 : 4 ≤ p₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hp1_ge_P1)
  have hp1r : (4 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_ge4
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hlogp1_gt1 : 1 < Real.log (p₁ : ℝ) :=
    one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith))
  set Y : ℝ := (p₁ : ℝ) ^ γ
  set B : ℝ := (p₁ : ℝ) ^ (A + 1)
  have hp1_lt_Y : (p₁ : ℝ) < Y := by
    dsimp only [Y]; calc (p₁ : ℝ) = (p₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (p₁ : ℝ) ^ γ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hγ_gt1
  have hp1_lt_B : (p₁ : ℝ) < B := by
    dsimp only [B]; calc (p₁ : ℝ) = (p₁ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (p₁ : ℝ) ^ (A + 1) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  set Sbad := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
  set S1 := (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime
  set S2 := Sbad.filter (fun q ↦ ⌊Y⌋₊ < q)
  set S3 := (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊B⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ U, (p : ZMod M) = (u : ZMod M))
  set S4 := n.primeFactors.filter (fun q ↦ ⌊B⌋₊ < q)
  have hcov : n.primeFactors ⊆ {p₁} ∪ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases hqp1 : q = p₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl hqp1)))
    · have hq_gt : ⌊(p₁ : ℝ)⌋₊ < q := by
        rw [Nat.floor_natCast]; have := (hq_all q hq).2.1; omega
      by_cases hbad : q ∈ Sbad
      · by_cases hleY : q ≤ ⌊Y⌋₊
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hleY⟩, (hq_all q hq).1⟩))))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hbad, by omega⟩)))
      · by_cases hleB : q ≤ ⌊B⌋₊
        · have hsm : ∃ r ∈ PS, r ∣ n.factorization q + 1 := by
            by_contra hno; push Not at hno
            exact hbad (Finset.mem_filter.mpr ⟨hq, hno⟩)
          obtain ⟨hcop, hmemU⟩ := opn_smooth_mem_allowedClasses hodd hperf hL_lt hq hsm
          exact Or.inl (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hleB⟩, (hq_all q hq).1,
              ZMod.unitOfCoprime q hcop, hmemU, (ZMod.coe_unitOfCoprime q hcop).symm⟩))
        · exact Or.inr (Finset.mem_filter.mpr ⟨hq, by omega⟩)
  have hsplit_sum : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
      1 / (p₁ : ℝ) + (∑ q ∈ S1, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S2, (1 : ℝ) / (q : ℝ)) +
        (∑ q ∈ S3, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S4, (1 : ℝ) / (q : ℝ)) := by
    have hnn : ∀ s : Finset ℕ, 0 ≤ ∑ q ∈ s, (1 : ℝ) / (q : ℝ) :=
      fun s ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hcov fun _ _ _ ↦ by positivity
    have hu1 := Finset.sum_union_inter (s₁ := {p₁} ∪ S1 ∪ S2 ∪ S3) (s₂ := S4)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hu2 := Finset.sum_union_inter (s₁ := {p₁} ∪ S1 ∪ S2) (s₂ := S3)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hu3 := Finset.sum_union_inter (s₁ := {p₁} ∪ S1) (s₂ := S2)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hu4 := Finset.sum_union_inter (s₁ := {p₁}) (s₂ := S1)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    rw [Finset.sum_singleton] at hu4
    linarith [hnn (({p₁} ∪ S1 ∪ S2 ∪ S3) ∩ S4), hnn (({p₁} ∪ S1 ∪ S2) ∩ S3),
      hnn (({p₁} ∪ S1) ∩ S2), hnn ({p₁} ∩ S1)]
  -- Bound S1 via grh_slab_all_primes_le
  have hS1 : ∑ q ∈ S1, (1 : ℝ) / (q : ℝ) ≤ Real.log γ + gap / 4 + gap / 8 := by
    have h := grh_slab_all_primes_le hc hθ hη₁_pos hη₁_le (by linarith) hp1_lt_Y
    have hlogY : Real.log Y / Real.log (p₁ : ℝ) = γ := by
      dsimp only [Y]; rw [Real.log_rpow hp1_pos]; field_simp [hlogp1_gt1.ne']
    rw [hlogY] at h
    have hlogγ_lt1 : Real.log γ < 1 := by
      have : Real.log γ < Real.log 2 := Real.log_lt_log (by linarith) hγ_lt2
      linarith [Real.log_two_lt_d9]
    have hmain1 : (1 + η₁) * Real.log γ + η₁ / Real.log (p₁ : ℝ) ≤ Real.log γ + gap / 4 := by
      have hdiv1 : η₁ / Real.log (p₁ : ℝ) ≤ η₁ := div_le_self hη₁_pos.le hlogp1_gt1.le
      nlinarith [hη₁_gap, hlogγ_lt1]
    have herr1 : 960 * c / (η₁ * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) ≤ gap / 8 := by
      have hp_big : (7680 * c / (η₁ * gap)) ^ 4 ≤ (p₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hp1_ge_P2))
      have hpow := Real.rpow_le_rpow (by positivity) hp_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      rw [div_le_iff₀ (by positivity)] at hpow
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- Bound S2 (tail of Sbad above Y)
  have hS2 : ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) ≤ gap / 8 := by
    have h1 : ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) ≤ (Sbad.card : ℝ) / Y := by
      calc ∑ q ∈ S2, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S2, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦
            one_div_le_one_div_of_le (by linarith)
              (le_of_lt ((Nat.floor_lt (by linarith)).mp (Finset.mem_filter.mp hq).2))
        _ = (S2.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (Sbad.card : ℝ) / Y :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              (by linarith)
    have h2 : (Sbad.card : ℝ) / Y ≤ (p₁ : ℝ) ^ (β - γ) := by
      calc (Sbad.card : ℝ) / Y ≤ (p₁ : ℝ) ^ β / (p₁ : ℝ) ^ γ :=
            div_le_div_of_nonneg_right hbad_card (by linarith)
        _ = (p₁ : ℝ) ^ (β - γ) := (Real.rpow_sub hp1_pos β γ).symm
    have h3 : (p₁ : ℝ) ^ (β - γ) ≤ gap / 8 := by
      have hp_big : (8 / gap) ^ (1 / (γ - β)) ≤ (p₁ : ℝ) :=
        (Nat.le_ceil _).trans
          (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hp1_ge_P1)))
      have hpow := Real.rpow_le_rpow (by positivity) hp_big (show 0 ≤ γ - β by linarith)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : γ - β ≠ 0),
        Real.rpow_one] at hpow
      have hinv : (p₁ : ℝ) ^ (β - γ) = 1 / (p₁ : ℝ) ^ (γ - β) := by
        rw [show β - γ = -(γ - β) by ring, Real.rpow_neg hp1_pos.le, one_div]
      rw [hinv, div_le_div_iff₀ (Real.rpow_pos_of_pos hp1_pos _) (by norm_num)]
      have := (div_le_iff₀ hgap).mp hpow
      linarith
    linarith
  -- Bound S3 (allowed classes in (p₁, B] with η = 1/2)
  have hS3 : ∑ q ∈ S3, (1 : ℝ) / (q : ℝ) ≤ gap / 4 + gap / 8 := by
    have h := grh_slab_prime_recip_sum_le hc hθ (primorialOdd_pos L) U
      (η := 1 / 2) (by norm_num) le_rfl (by linarith) hp1_lt_B
    have hlogB : Real.log B / Real.log (p₁ : ℝ) = A + 1 := by
      dsimp only [B]; rw [Real.log_rpow hp1_pos]; field_simp [hlogp1_gt1.ne']
    rw [hlogB] at h
    have hmain3 : ((U.card : ℝ) / (M.totient : ℝ)) *
        ((1 + 1 / 2 : ℝ) * Real.log (A + 1) + (1 / 2 : ℝ) / Real.log (p₁ : ℝ)) ≤ gap / 4 := by
      have hbr : (1 + 1 / 2 : ℝ) * Real.log (A + 1) + (1 / 2 : ℝ) / Real.log (p₁ : ℝ) ≤ C_A := by
        have hdiv : (1 / 2 : ℝ) / Real.log (p₁ : ℝ) ≤ 1 / 2 :=
          div_le_self (by norm_num) hlogp1_gt1.le
        dsimp only [C_A]; linarith
      have hlogA1 : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
      calc ((U.card : ℝ) / (M.totient : ℝ)) *
            ((1 + 1 / 2 : ℝ) * Real.log (A + 1) + (1 / 2 : ℝ) / Real.log (p₁ : ℝ))
          ≤ δ * C_A := mul_le_mul hU_dens.le hbr (by positivity) hδ.le
        _ = gap / 4 := by dsimp only [δ]; field_simp [hC_A_pos.ne']
    have herr3 : 960 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) /
        ((1 / 2 : ℝ) * (p₁ : ℝ) ^ ((1 : ℝ) / 4)) ≤ gap / 8 := by
      by_cases hU0 : U.card = 0
      · rw [hU0]; simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]; positivity
      · have hp_big : (15360 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / gap) ^ 4 ≤ (p₁ : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hp1_ge_P2))
        have hpow := Real.rpow_le_rpow (by positivity) hp_big (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow
        rw [div_le_iff₀ hgap] at hpow
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
    linarith
  -- Bound S4 + 1/p₁ + 1/(p₁ - 1)
  have hS4_rem : 1 / (p₁ : ℝ) + (∑ q ∈ S4, (1 : ℝ) / (q : ℝ)) + 1 / ((p₁ : ℝ) - 1) ≤ gap / 8 := by
    have hS4 : ∑ q ∈ S4, (1 : ℝ) / (q : ℝ) ≤ 1 / (p₁ : ℝ) := by
      calc ∑ q ∈ S4, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S4, (1 : ℝ) / B := Finset.sum_le_sum fun q hq ↦
            one_div_le_one_div_of_le (by linarith)
              (le_of_lt ((Nat.floor_lt (by linarith)).mp (Finset.mem_filter.mp hq).2))
        _ = (S4.card : ℝ) / B := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (n.primeFactors.card : ℝ) / B :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              (by linarith)
        _ ≤ (p₁ : ℝ) ^ A / (p₁ : ℝ) ^ (A + 1) := div_le_div_of_nonneg_right hω_le (by linarith)
        _ = 1 / (p₁ : ℝ) := by
            rw [Real.rpow_add hp1_pos, Real.rpow_one,
              div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hp1_pos A).ne']
    have h32 : 32 / gap ≤ (p₁ : ℝ) - 1 := by
      have h1 : 32 / gap + 2 ≤ (p₁ : ℝ) := by
        have hce : (⌈32 / gap⌉₊ + 2 : ℕ) ≤ p₁ :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hp1_ge_P1)
        have : (⌈32 / gap⌉₊ : ℝ) + 2 ≤ (p₁ : ℝ) := by exact_mod_cast hce
        linarith [Nat.le_ceil (32 / gap)]
      linarith
    have h4le : 4 / ((p₁ : ℝ) - 1) ≤ gap / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have := (div_le_iff₀ hgap).mp h32
      linarith
    have hinv_le : 1 / (p₁ : ℝ) ≤ 1 / ((p₁ : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h34 : 3 * (1 / ((p₁ : ℝ) - 1)) ≤ 4 / ((p₁ : ℝ) - 1) := by
      rw [show (4 : ℝ) / ((p₁ : ℝ) - 1) = 4 * (1 / ((p₁ : ℝ) - 1)) by ring]
      linarith [div_pos (one_pos (α := ℝ)) (show (0 : ℝ) < (p₁ : ℝ) - 1 by linarith)]
    linarith
  have hcontra : (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((p₁ : ℝ) - 1) ≤
      Real.log γ + (7 / 8 : ℝ) * gap := by
    linarith
  dsimp only [gap] at hcontra
  linarith

/-- **Generalized GRH Super-Norton for unbounded `PS`-smooth exponents**: under
`ExplicitGRHThetaAPStmt c` (`0 < c`), for every finite set `PS` of odd primes, `β < 2`, and
`A > 0`, every odd perfect number with sufficiently large `n.minFac` and at most `p₁ ^ β`
prime factors avoiding all `r ∈ PS` (in `v_q(n) + 1`) satisfies `p₁ ^ A < ω(n)`. -/
theorem explicit_grh_smooth_super_norton
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) :=
  let ⟨P₀, hP₀⟩ := explicit_grh_smooth_super_norton_uniform hc PS hPS hβ hA
  ⟨P₀, hP₀ hθ⟩

private def psUpTo (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).image (fun j ↦ (2 * j + 1).minFac)

private lemma psUpTo_prime_odd (K : ℕ) : ∀ r ∈ psUpTo K, r.Prime ∧ Odd r := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hpr : (2 * j + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hodd : Odd (2 * j + 1).minFac :=
    Odd.of_dvd_nat ⟨j, by ring⟩ (Nat.minFac_dvd (2 * j + 1))
  exact ⟨hpr, hodd⟩

private lemma opn_non_psUpTo_subset {n K : ℕ} (P : OddPerfectParams n) :
    n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1)) ⊆
      insert P.p (n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)) := by
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqn, hno⟩
  rw [Finset.mem_insert]
  by_cases hqp : q = P.p
  · exact Or.inl hqp
  · right
    refine Finset.mem_filter.mpr ⟨hqn, ?_⟩
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
        congrArg (fun x ↦ x.factorization q) P.hn_eq
      rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_pos : 1 ≤ n.factorization q :=
      (Nat.prime_of_mem_primeFactors hqn).dvd_iff_one_le_factorization
        (by rw [P.hn_eq]; exact (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)).ne') |>.mp
        (Nat.dvd_of_mem_primeFactors hqn)
    by_contra hle
    have hj_mem : P.m.factorization q ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_mem : (2 * P.m.factorization q + 1).minFac ∈ psUpTo K :=
      Finset.mem_image.mpr ⟨P.m.factorization q, hj_mem, rfl⟩
    exact hno _ hr_mem (hfact_q ▸ Nat.minFac_dvd (2 * P.m.factorization q + 1))

/-- **Complete discharge of `ExplicitGRHSuperNortonBridgeStmt`**: constructs a threshold function
`P_grh : ℝ → ℕ → ℝ → ℝ → ℕ` witnessing `ExplicitGRHSuperNortonBridgeStmt P_grh`. -/
theorem explicit_grh_super_norton_bridge_exists :
    ∃ P_grh : ℝ → ℕ → ℝ → ℝ → ℕ, ExplicitGRHSuperNortonBridgeStmt P_grh := by
  have hex : ∀ (c : ℝ) (K : ℕ) (β A : ℝ), ∃ P₀ : ℕ,
      0 < c → ExplicitGRHThetaAPStmt c → 1 ≤ K → β < 2 → 0 < A →
        ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
          ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) ≤
            (n.minFac : ℝ) ^ β →
          (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) := by
    intro c K β A
    by_cases hcond : 0 < c ∧ 1 ≤ K ∧ β < 2 ∧ 0 < A
    · rcases hcond with ⟨hc, _, hβ, hA⟩
      set β' : ℝ := (max 1 β + 2) / 2
      have hβ'_gt1 : 1 < β' := by dsimp only [β']; linarith [le_max_left 1 β]
      have hβ'_lt2 : β' < 2 := by dsimp only [β']; linarith [max_lt (by norm_num : (1 : ℝ) < 2) hβ]
      have hβ_lt_β' : β < β' := by dsimp only [β']; linarith [le_max_right 1 β]
      obtain ⟨P₁, hP₁⟩ :=
        explicit_grh_smooth_super_norton_uniform hc (psUpTo K) (psUpTo_prime_odd K) hβ'_lt2 hA
      set P₂ : ℕ := max 3 ⌈(2 : ℝ) ^ (1 / (β' - max 0 β))⌉₊
      refine ⟨max P₁ P₂, fun _ hθ _ _ _ n hodd hperf hmin hH_ub ↦ ?_⟩
      obtain ⟨P⟩ := canonical_decomposition n hodd hperf
      have hcard_le :
          ((n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            (n.minFac : ℝ) ^ β' := by
        have hnat := (Finset.card_le_card (opn_non_psUpTo_subset (K := K) P)).trans
          (Finset.card_insert_le _ _)
        have hstep : ((n.primeFactors.filter
              (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            (n.minFac : ℝ) ^ β + 1 := by
          have : ((n.primeFactors.filter
                (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
              ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) + 1 := by
            exact_mod_cast hnat
          linarith
        have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
          exact_mod_cast (le_max_left 3 _).trans ((le_max_right P₁ P₂).trans hmin)
        have hgap_pos : 0 < β' - max 0 β := by
          have : max 0 β < β' := max_lt (by linarith) hβ_lt_β'; linarith
        have h2le : (2 : ℝ) ≤ (n.minFac : ℝ) ^ (β' - max 0 β) := by
          have hp_big : (2 : ℝ) ^ (1 / (β' - max 0 β)) ≤ (n.minFac : ℝ) :=
            (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans ((le_max_right P₁ P₂).trans hmin)))
          have hpow := Real.rpow_le_rpow (by positivity) hp_big hgap_pos.le
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hgap_pos.ne', Real.rpow_one] at hpow
          exact hpow
        have hpow_ge1 : (1 : ℝ) ≤ (n.minFac : ℝ) ^ max 0 β :=
          Real.one_le_rpow (by linarith) (le_max_left 0 β)
        have hβ_le_max : (n.minFac : ℝ) ^ β ≤ (n.minFac : ℝ) ^ max 0 β :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 β)
        have h2mul : (2 : ℝ) * (n.minFac : ℝ) ^ max 0 β ≤ (n.minFac : ℝ) ^ β' := by
          calc (2 : ℝ) * (n.minFac : ℝ) ^ max 0 β
              ≤ (n.minFac : ℝ) ^ (β' - max 0 β) * (n.minFac : ℝ) ^ max 0 β :=
                mul_le_mul_of_nonneg_right h2le (by positivity)
            _ = (n.minFac : ℝ) ^ β' := by
                rw [← Real.rpow_add (by linarith)]; ring_nf
        linarith
      exact hP₁ hθ n hodd hperf ((le_max_left P₁ P₂).trans hmin) hcard_le
    · refine ⟨0, fun hc _ hK hβ hA ↦ absurd ⟨hc, hK, hβ, hA⟩ hcond⟩
  choose P_grh hP_grh using hex
  exact ⟨P_grh, fun hc hθ K hK β A hβ hA ↦ hP_grh _ K β A hc hθ hK hβ hA⟩

/-- **Complete discharge of `SuperNortonConcentrationStmt` from GRH**. -/
theorem super_norton_concentration_of_grh {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c) :
    SuperNortonConcentrationStmt := by
  obtain ⟨P_grh, hBridge⟩ := explicit_grh_super_norton_bridge_exists
  exact fun K hK _ _ hβ hA ↦ ⟨P_grh c K _ _, hBridge hc hθ K hK hβ hA⟩

private lemma grh_quad_slab_eta_bound {c p ε κ : ℝ} (hc : 0 < c) (hp16 : 16 ≤ p)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 < κ) (hY_gt : p < (1 - ε) * p ^ 2)
    (h1 : Real.exp (2 / (κ * ε)) ≤ p) (h2 : (13271040 * c / (κ * ε)) ^ 8 ≤ p) :
    let Y := (1 - ε) * p ^ 2
    let η := 1 / Real.log p ^ 2
    (1 + η) * Real.log (Real.log Y / Real.log p) + η / Real.log p +
      960 * c / (η * p ^ ((1 : ℝ) / 4)) ≤
      Real.log 2 - (ε / 2) / Real.log p + (2 * κ * ε) / Real.log p := by
  dsimp only
  have hp_pos : 0 < p := by linarith
  have hlogp_gt2 : 2 < Real.log p := by
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h := Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hp16)
    rwa [Real.log_exp] at h
  have hlogp_pos : 0 < Real.log p := by linarith
  have hY_pos : 0 < (1 - ε) * p ^ 2 := by linarith
  have hlogY_pos : 0 < Real.log ((1 - ε) * p ^ 2) :=
    lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith)))
  have hlog_rat : Real.log (Real.log ((1 - ε) * p ^ 2) / Real.log p) ≤
      Real.log 2 - (ε / 2) / Real.log p := by
    have hlogY : Real.log ((1 - ε) * p ^ 2) ≤ 2 * Real.log p - ε := by
      rw [Real.log_mul (by linarith) (pow_ne_zero 2 hp_pos.ne'), Real.log_pow]
      push_cast; linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - ε by linarith)]
    have hrat_le : Real.log ((1 - ε) * p ^ 2) / Real.log p ≤ 2 - ε / Real.log p := by
      rw [div_le_iff₀ hlogp_pos]
      rw [show (2 - ε / Real.log p) * Real.log p = 2 * Real.log p - ε by field_simp [hlogp_pos.ne']]
      exact hlogY
    have h2u_pos : 0 < 2 - ε / Real.log p := by
      have : ε / Real.log p < 1 / 2 := by rw [div_lt_iff₀ hlogp_pos]; linarith
      linarith
    have ha := Real.log_le_log (div_pos hlogY_pos hlogp_pos) hrat_le
    have hb := Real.log_le_sub_one_of_pos (div_pos h2u_pos (by norm_num : (0 : ℝ) < 2))
    rw [Real.log_div h2u_pos.ne' (by norm_num)] at hb
    have h3 : (2 - ε / Real.log p) / 2 - 1 = -((ε / 2) / Real.log p) := by ring
    linarith
  have hmain : (1 + 1 / Real.log p ^ 2) * Real.log (Real.log ((1 - ε) * p ^ 2) / Real.log p) +
      (1 / Real.log p ^ 2) / Real.log p ≤
      Real.log 2 - (ε / 2) / Real.log p + (κ * ε) / Real.log p := by
    have hη_pos : 0 < 1 / Real.log p ^ 2 := by positivity
    have hlog_lt1 : Real.log (Real.log ((1 - ε) * p ^ 2) / Real.log p) ≤ 1 := by
      linarith [Real.log_two_lt_d9, show (0 : ℝ) < (ε / 2) / Real.log p by positivity]
    have hη_div : (1 / Real.log p ^ 2) / Real.log p ≤ 1 / Real.log p ^ 2 :=
      div_le_self hη_pos.le (by linarith)
    have hlog_ge : 2 / (κ * ε) ≤ Real.log p := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h2η : 2 * (1 / Real.log p ^ 2) ≤ (κ * ε) / Real.log p := by
      rw [show 2 * (1 / Real.log p ^ 2) = (2 / Real.log p) / Real.log p by ring]
      refine div_le_div_of_nonneg_right ?_ hlogp_pos.le
      rw [div_le_iff₀ hlogp_pos]
      have := (div_le_iff₀ (mul_pos hκ hε0)).mp hlog_ge; linarith
    nlinarith
  have herr : 960 * c / ((1 / Real.log p ^ 2) * p ^ ((1 : ℝ) / 4)) ≤ (κ * ε) / Real.log p := by
    have hlog3 : Real.log p ^ 3 ≤ 13824 * p ^ ((1 : ℝ) / 8) := by
      have ha := pow_le_pow_left₀ hlogp_pos.le (log_le_twentyfour_rpow_grh hp_pos) 3
      have hrp : (p ^ ((1 : ℝ) / 24)) ^ (3 : ℕ) = p ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      calc Real.log p ^ 3 ≤ (24 * p ^ ((1 : ℝ) / 24)) ^ 3 := ha
        _ = 13824 * (p ^ ((1 : ℝ) / 24)) ^ (3 : ℕ) := by ring
        _ = 13824 * p ^ ((1 : ℝ) / 8) := by rw [hrp]
    have h18 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)] at h18; norm_num at h18
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hκ hε0)).mp h18)
      (Real.rpow_nonneg hp_pos.le ((1 : ℝ) / 8))
    have h14 : p ^ ((1 : ℝ) / 8) * p ^ ((1 : ℝ) / 8) = p ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    have hmul' : 13271040 * c * p ^ ((1 : ℝ) / 8) ≤ (κ * ε) * p ^ ((1 : ℝ) / 4) := by
      rw [show p ^ ((1 : ℝ) / 8) * (κ * ε) * p ^ ((1 : ℝ) / 8) =
          (κ * ε) * (p ^ ((1 : ℝ) / 8) * p ^ ((1 : ℝ) / 8)) by ring, h14] at hmul
      linarith
    have hstep2 : 960 * c * Real.log p ^ 3 ≤ (κ * ε) * p ^ ((1 : ℝ) / 4) := by
      have := mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ 960 * c by positivity)
      linarith
    rw [div_le_div_iff₀ (by positivity) hlogp_pos]
    have hEq : 960 * c * Real.log p = (960 * c * Real.log p ^ 3) * (1 / Real.log p ^ 2) := by
      field_simp [hlogp_pos.ne']
    rw [hEq]
    calc (960 * c * Real.log p ^ 3) * (1 / Real.log p ^ 2)
        ≤ ((κ * ε) * p ^ ((1 : ℝ) / 4)) * (1 / Real.log p ^ 2) :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = κ * ε * (1 / Real.log p ^ 2 * p ^ ((1 : ℝ) / 4)) := by ring
  have hsum : (κ * ε) / Real.log p + (κ * ε) / Real.log p = (2 * κ * ε) / Real.log p := by ring
  linarith

private lemma grh_four_div_le_eps_div_log {p ε κ : ℝ} (hp : 4 ≤ p) (hε : 0 < ε) (hκ : 0 < κ)
    (hbig : (32 / (κ * ε)) ^ 2 ≤ p) :
    4 / p ≤ (κ * ε) / Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p :=
    lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith)))
  have hlog_le : Real.log p ≤ 8 * p ^ ((1 : ℝ) / 2) :=
    (log_le_eight_mul_rpow_one_eighth hp_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num))
  have h12 := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h12; norm_num at h12
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hκ hε)).mp h12)
    (Real.rpow_nonneg hp_pos.le ((1 : ℝ) / 2))
  have hx1 : p ^ ((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2) = p := by
    rw [← Real.rpow_add hp_pos]; norm_num
  have hmul' : 32 * p ^ ((1 : ℝ) / 2) ≤ (κ * ε) * p := by
    rw [show p ^ ((1 : ℝ) / 2) * (κ * ε) * p ^ ((1 : ℝ) / 2) =
        (κ * ε) * (p ^ ((1 : ℝ) / 2) * p ^ ((1 : ℝ) / 2)) by ring, hx1] at hmul
    linarith
  rw [div_le_div_iff₀ hp_pos hlogp_pos]; linarith

private lemma grh_piece2_err_bound {c p ε U_card M_r : ℝ} (hc : 0 < c) (hp16 : 16 ≤ p)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hU : 0 ≤ U_card) (hM : 0 ≤ M_r)
    (hbig : (614400 * c * U_card * M_r / ε) ^ 4 ≤ p) :
    960 * c * U_card * M_r / ((1 / 2 : ℝ) * ((1 - ε) * p ^ 2) ^ ((1 : ℝ) / 4)) ≤
      (ε / 20) / Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hlogp_pos : 0 < Real.log p :=
    lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith)))
  have hY_pos : 0 < (1 - ε) * p ^ 2 := by nlinarith
  have hY14 : (1 / 2 : ℝ) * p ^ ((1 : ℝ) / 2) ≤ ((1 - ε) * p ^ 2) ^ ((1 : ℝ) / 4) := by
    have hY_lb : (1 / 2 : ℝ) * p ^ (2 : ℕ) ≤ (1 - ε) * p ^ 2 := by nlinarith
    have h12 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) := by
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hpow := Real.rpow_le_rpow (by positivity) hY_lb (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast p 2,
      ← Real.rpow_mul hp_pos.le] at hpow
    norm_num at hpow
    nlinarith [Real.rpow_nonneg hp_pos.le ((1 : ℝ) / 2)]
  have hlog_le : Real.log p ≤ 8 * p ^ ((1 : ℝ) / 4) :=
    (log_le_eight_mul_rpow_one_eighth hp_pos).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num))
  have h14 := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h14; norm_num at h14
  have hmul_p := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0).mp h14)
    (Real.rpow_nonneg hp_pos.le ((1 : ℝ) / 4))
  have h12_eq : p ^ ((1 : ℝ) / 4) * p ^ ((1 : ℝ) / 4) = p ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hp_pos]; norm_num
  have hmul' : 614400 * c * U_card * M_r * p ^ ((1 : ℝ) / 4) ≤ ε * p ^ ((1 : ℝ) / 2) := by
    rw [show p ^ ((1 : ℝ) / 4) * ε * p ^ ((1 : ℝ) / 4) =
        ε * (p ^ ((1 : ℝ) / 4) * p ^ ((1 : ℝ) / 4)) by ring, h12_eq] at hmul_p
    linarith
  have h1 : 960 * c * U_card * M_r * Real.log p ≤ 7680 * c * U_card * M_r * p ^ ((1 : ℝ) / 4) := by
    have := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 960 * c * U_card * M_r by positivity)
    linarith
  have hY_mul := mul_le_mul_of_nonneg_left hY14 (show 0 ≤ (ε / 20) * (1 / 2) by positivity)
  rw [div_le_div_iff₀ (by positivity) hlogp_pos]
  linarith

private lemma grh_PY_card_lb {c ε : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {p₁ : ℕ} (hp1_16 : 16 ≤ p₁)
    (hbig : 8 / ε + (1024 * c / ε) ^ 2 ≤ (p₁ : ℝ)) :
    let Y : ℝ := (1 - ε) * (p₁ : ℝ) ^ 2
    (1 / 2 - 5 * ε / 8) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) ≤
      (((Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime).card : ℝ) := by
  dsimp only
  have hp1r : (16 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_16
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hlogp1_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith)))
  set Y : ℝ := (1 - ε) * (p₁ : ℝ) ^ 2
  have hp1_lt_Y : (p₁ : ℝ) < Y := by dsimp only [Y]; nlinarith
  have hY_le_sq : Y ≤ (p₁ : ℝ) ^ 2 := by dsimp only [Y]; nlinarith
  have hY_ge3 : 3 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  set PY := (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime
  have hlogY_lt : Real.log Y < 2 * Real.log (p₁ : ℝ) := by
    dsimp only [Y]
    rw [Real.log_mul (by linarith) (pow_ne_zero 2 hp1_pos.ne'), Real.log_pow]
    have hneg : Real.log (1 - ε) < 0 := Real.log_neg (by linarith) (by linarith)
    push_cast; linarith
  have hsum_le : ∑ p ∈ PY, Real.log (p : ℝ) ≤ (PY.card : ℝ) * (2 * Real.log (p₁ : ℝ)) := by
    calc ∑ p ∈ PY, Real.log (p : ℝ)
        ≤ ∑ _p ∈ PY, 2 * Real.log (p₁ : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          have hp_m := Finset.mem_filter.mp hp
          have hp_le : (p : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp (Finset.mem_Ioc.mp hp_m.1).2
          exact (Real.log_le_log (Nat.cast_pos.mpr hp_m.2.pos) hp_le).trans hlogY_lt.le
      _ = (PY.card : ℝ) * (2 * Real.log (p₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hθ_eq : ∑ p ∈ PY, Real.log (p : ℝ) = thetaAP 1 1 Y - thetaAP 1 1 (p₁ : ℝ) := by
    rw [thetaAP_sub_eq_Ioc_grh hp1_lt_Y.le]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [PY, Finset.mem_filter, Subsingleton.elim (p : ZMod 1) (1 : ZMod 1), and_true]
  have he1 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ (q := 1) le_rfl
    (isUnit_one : IsUnit (1 : ZMod 1)) (by linarith : 3 ≤ (p₁ : ℝ)))).2
  have he2 := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ (q := 1) le_rfl
    (isUnit_one : IsUnit (1 : ZMod 1)) hY_ge3)).1
  rw [Nat.totient_one] at he1 he2; norm_num at he1 he2
  have hY34 : Y ^ ((3 : ℝ) / 4) ≤ (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
    calc Y ^ ((3 : ℝ) / 4) ≤ ((p₁ : ℝ) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hY_pos.le hY_le_sq (by norm_num)
      _ = (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp1_pos.le]; norm_num
  have hp34 : (p₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have herr_Y : (p₁ : ℝ) + 128 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 2) ≤ (ε / 4) * (p₁ : ℝ) ^ 2 := by
    have h1 : 8 / ε ≤ (p₁ : ℝ) := by linarith [sq_nonneg (1024 * c / ε)]
    have h2 : (1024 * c / ε) ^ 2 ≤ (p₁ : ℝ) := by linarith [show 0 < 8 / ε by positivity]
    have hsqrt : 1024 * c / ε ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow; exact hpow
    have hterm1 : (p₁ : ℝ) ≤ (ε / 8) * (p₁ : ℝ) ^ 2 := by
      have := (div_le_iff₀ hε0).mp h1; nlinarith
    have hterm2 : 128 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 2) ≤ (ε / 8) * (p₁ : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0).mp hsqrt)
        (Real.rpow_nonneg hp1_pos.le ((3 : ℝ) / 2))
      have hx2 : (p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) = (p₁ : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hp1_pos, ← Real.rpow_natCast]; norm_num
      have hmul' : 1024 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 2) ≤ ε * (p₁ : ℝ) ^ 2 := by
        rw [show (p₁ : ℝ) ^ ((1 : ℝ) / 2) * ε * (p₁ : ℝ) ^ ((3 : ℝ) / 2) =
            ε * ((p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2)) by ring, hx2] at hmul
        linarith
      linarith
    linarith
  have hcY : 64 * c * Y ^ ((3 : ℝ) / 4) ≤ 64 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hY34 (by positivity)
  have hcp : 64 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 4) ≤ 64 * c * (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hp34 (by positivity)
  have hY_def : Y = (1 - ε) * (p₁ : ℝ) ^ 2 := rfl
  have hY_alg : (1 - 5 * ε / 4) * (p₁ : ℝ) ^ 2 = Y - (ε / 4) * (p₁ : ℝ) ^ 2 := by
    rw [hY_def]; ring
  have hθ_lb : (1 - 5 * ε / 4) * (p₁ : ℝ) ^ 2 ≤ (PY.card : ℝ) * (2 * Real.log (p₁ : ℝ)) := by
    linarith
  rw [div_le_iff₀ hlogp1_pos]; linarith

/-- **Complete discharge of `SuperNortonHighExpCountStmt` from GRH** (exact leading constant
`1 / 2 - ε`, via 3-way split + greedy exchange at `Y = (1 - ε) p₁²`, `Z = D p₁²`,
`η = (log p₁)^(-2)`). -/
theorem super_norton_high_exp_count_of_grh {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c) :
    SuperNortonHighExpCountStmt := by
  intro K hK C ε hC hε0 hεhalf
  set D : ℝ := max 2 (8 * C / ε)
  have hD_ge2 : 2 ≤ D := le_max_left _ _
  have hD_ge : 8 * C / ε ≤ D := le_max_right _ _
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by linarith)
  set δ : ℝ := min (ε / 8) (ε / (16 * (Real.log D + 2)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨L, hL⟩ := grh_ap_euler_prod_lt hc hθ (psUpTo K) (psUpTo_prime_odd K) hδ_pos
  set M : ℕ := primorialOdd L
  set U := allowedClassesSmooth (psUpTo K) L
  set A1 : ℕ := max (max (L + 1) 16)
    (max (⌈8 / ε + (1024 * c / ε) ^ 2⌉₊ + 1)
      (⌈(512 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / ε) ^ 2⌉₊ + 1))
  set A2 : ℕ := max (⌈Real.exp (40 / ε)⌉₊ + 1)
    (max (⌈(300000000 * c / ε) ^ 8⌉₊ + 1)
      (max (⌈(614400 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / ε) ^ 4⌉₊ + 1)
        (⌈(640 / ε) ^ 2⌉₊ + 1)))
  refine ⟨max A1 A2, fun n hodd hperf hmin hω_ub ↦ ?_⟩
  by_contra hH_lt
  push Not at hH_lt
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨hmf3, hq_all, hab⟩ := opn_abundancy_log_grh hodd hperf
  set p₁ : ℕ := n.minFac
  have hp1_A1 : A1 ≤ p₁ := (le_max_left A1 A2).trans hmin
  have hp1_A2 : A2 ≤ p₁ := (le_max_right A1 A2).trans hmin
  have hL_lt : L < p₁ := by
    have : L + 1 ≤ p₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hp1_A1); omega
  have hp1_16 : 16 ≤ p₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hp1_A1)
  have hp1r : (16 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_16
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hlogp1_gt2 : 2 < Real.log (p₁ : ℝ) := by
    have he2 : Real.exp 2 < 16 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h1 := Real.exp_one_lt_d9
      have h2 := mul_lt_mul h1 h1.le (Real.exp_pos 1) (by norm_num)
      linarith
    have h1 := Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hp1r)
    rwa [Real.log_exp] at h1
  have hlogp1_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  set Y : ℝ := (1 - ε) * (p₁ : ℝ) ^ 2
  set Z : ℝ := D * (p₁ : ℝ) ^ 2
  have h1ε_gt : (1 / 2 : ℝ) < 1 - ε := by linarith
  have hp1_lt_Y : (p₁ : ℝ) < Y := by
    dsimp only [Y]
    have h1 : (1 : ℝ) < (1 - ε) * (p₁ : ℝ) := by linarith [mul_lt_mul_of_pos_right h1ε_gt hp1_pos]
    have h2 := mul_lt_mul_of_pos_right h1 hp1_pos
    linarith [show (1 - ε) * (p₁ : ℝ) * (p₁ : ℝ) = (1 - ε) * (p₁ : ℝ) ^ 2 by ring]
  have hY_lt_Z : Y < Z := by
    dsimp only [Y, Z]
    exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hp1_pos)
  have hY_le_sq : Y ≤ (p₁ : ℝ) ^ 2 := by
    dsimp only [Y]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1) (sq_nonneg (p₁ : ℝ))
  have hY_ge3 : 3 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) hY_ge3))
  set H := n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)
  set S := (n.primeFactors.erase P.p).erase p₁
  set PY := (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime
  set S1 := S ∩ PY
  set S2H := (S ∩ H) \ PY
  set S2L := (S \ H) \ PY
  set P_YZ_U := (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ ∃ u ∈ U, (p : ZMod M) = (u : ZMod M))
  set S2L1 := S2L ∩ P_YZ_U
  set S2L2 := S2L \ P_YZ_U
  -- Cardinality lower bound on PY from GRH (M = 1)
  have hPY_lb : (1 / 2 - 5 * ε / 8) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) ≤ (PY.card : ℝ) :=
    grh_PY_card_lb hc hθ hε0 hεhalf hp1_16
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hp1_A1)))))
  -- Cardinality upper bound on (S \ H) ∩ PY from GRH on allowedClassesSmooth
  have hSL_PY_ub : (((S \ H) ∩ PY).card : ℝ) ≤ (ε / 4) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) := by
    have hsub_U : (S \ H) ∩ PY ⊆ U.biUnion (fun u ↦ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))) := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hqSL, hqPY⟩
      rcases Finset.mem_sdiff.mp hqSL with ⟨hqS, hqnotH⟩
      have hqp : q ≠ P.p := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).1
      have hqn : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).2
      have hsm : ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1 := by
        by_contra hno; push Not at hno
        have hmem := opn_non_psUpTo_subset (K := K) P (Finset.mem_filter.mpr ⟨hqn, hno⟩)
        exact hqnotH ((Finset.mem_insert.mp hmem).resolve_left hqp)
      obtain ⟨hcop, hmemU⟩ := opn_smooth_mem_allowedClasses hodd hperf hL_lt hqn hsm
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hqPY).1
      exact Finset.mem_biUnion.mpr ⟨ZMod.unitOfCoprime q hcop, hmemU, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).1.one_le, hI.2⟩,
          (hq_all q hqn).1, (ZMod.coe_unitOfCoprime q hcop).symm⟩⟩
    have hlog_sum_lb : (((S \ H) ∩ PY).card : ℝ) * Real.log (p₁ : ℝ) ≤
        ∑ q ∈ (S \ H) ∩ PY, Real.log (q : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hqn : q ∈ n.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hq).1).1).2).2
      exact Real.log_le_log hp1_pos (by exact_mod_cast (hq_all q hqn).2.1)
    have hlog_sum_ub : ∑ q ∈ (S \ H) ∩ PY, Real.log (q : ℝ) ≤
        ((U.card : ℝ) / (M.totient : ℝ)) * Y +
          64 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * Y ^ ((3 : ℝ) / 4) := by
      calc ∑ q ∈ (S \ H) ∩ PY, Real.log (q : ℝ)
          ≤ ∑ q ∈ U.biUnion (fun u ↦ (Finset.Icc 1 ⌊Y⌋₊).filter
              (fun p : ℕ ↦ p.Prime ∧ (p : ZMod M) = (u : ZMod M))), Real.log (q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun q hq _ ↦ by
              rcases Finset.mem_biUnion.mp hq with ⟨_, _, hqf⟩
              exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hqf).2.1.one_le)
        _ ≤ ∑ u ∈ U, thetaAP M (u : ZMod M) Y :=
            sum_biUnion_le_grh _ _ _ fun q ↦ by
              by_cases hq0 : q = 0
              · rw [hq0, Nat.cast_zero, Real.log_zero]
              · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0)
        _ ≤ ∑ _u ∈ U, (Y / (M.totient : ℝ) +
              64 * c * (M : ℝ) ^ ((1 : ℝ) / 4) * Y ^ ((3 : ℝ) / 4)) :=
            Finset.sum_le_sum fun u _ ↦ by
              have h := (abs_le.mp (thetaAP_err_rpow_three_fourths hc hθ (primorialOdd_pos L)
                u.isUnit hY_ge3)).2
              linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hY34 : Y ^ ((3 : ℝ) / 4) ≤ (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
      calc Y ^ ((3 : ℝ) / 4) ≤ ((p₁ : ℝ) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow hY_pos.le hY_le_sq (by norm_num)
        _ = (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp1_pos.le]; norm_num
    have herr_U : 64 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) ≤
        (ε / 8) * (p₁ : ℝ) ^ 2 := by
      have hp_big : (512 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / ε) ^ 2 ≤ (p₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp1_A1))))
      have hpow := Real.rpow_le_rpow (by positivity) hp_big (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε0).mp hpow)
        (Real.rpow_nonneg hp1_pos.le ((3 : ℝ) / 2))
      have hx2 : (p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) = (p₁ : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hp1_pos, ← Real.rpow_natCast]; norm_num
      have hmul' : 512 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) ≤
          ε * (p₁ : ℝ) ^ 2 := by
        rw [show (p₁ : ℝ) ^ ((1 : ℝ) / 2) * ε * (p₁ : ℝ) ^ ((3 : ℝ) / 2) =
            ε * ((p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2)) by ring, hx2] at hmul
        linarith
      linarith
    have hmain_U : ((U.card : ℝ) / (M.totient : ℝ)) * Y ≤ (ε / 8) * (p₁ : ℝ) ^ 2 := by
      have hδ1 : (U.card : ℝ) / (M.totient : ℝ) ≤ ε / 8 := hL.le.trans (min_le_left _ _)
      exact mul_le_mul hδ1 hY_le_sq hY_pos.le (by positivity)
    rw [le_div_iff₀ hlogp1_pos]
    have herr_Y34 : 64 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * Y ^ ((3 : ℝ) / 4) ≤
        64 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hY34 (by positivity)
    linarith
  -- Greedy exchange: |S1| + |S2H| ≤ |PY|, so ∑_{S1} 1/q + ∑_{S2H} 1/q ≤ ∑_{PY} 1/p
  have hgreedy : (∑ q ∈ S1, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S2H, (1 : ℝ) / (q : ℝ)) ≤
      ∑ p ∈ PY, (1 : ℝ) / (p : ℝ) := by
    have hcard_le : S1.card + S2H.card ≤ PY.card := by
      have hsub_part : S1 ⊆ ((S \ H) ∩ PY) ∪ (S ∩ H ∩ PY) := by
        intro q hq
        rcases Finset.mem_inter.mp hq with ⟨hqS, hqPY⟩
        rw [Finset.mem_union]
        by_cases hqH : q ∈ H
        · exact Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hqS, hqH⟩, hqPY⟩)
        · exact Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqS, hqH⟩, hqPY⟩)
      have hSH_split : (S ∩ H ∩ PY).card + S2H.card = (S ∩ H).card := by
        rw [Finset.card_inter_add_card_sdiff]
      have hS1_le : S1.card ≤ ((S \ H) ∩ PY).card + (S ∩ H ∩ PY).card :=
        (Finset.card_le_card hsub_part).trans (Finset.card_union_le _ _)
      have hSH_le : (S ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
      have hsumR : ((S1.card + S2H.card : ℕ) : ℝ) ≤ (PY.card : ℝ) := by
        have h1 : ((S1.card + S2H.card : ℕ) : ℝ) ≤ (((S \ H) ∩ PY).card : ℝ) + (H.card : ℝ) := by
          exact_mod_cast (show S1.card + S2H.card ≤ ((S \ H) ∩ PY).card + H.card by omega)
        have hgap_num : (ε / 4) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) +
            (1 / 2 - ε) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) ≤
            (1 / 2 - 5 * ε / 8) * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ) := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hlogp1_pos.le
          have hcoef : ε / 4 + (1 / 2 - ε) ≤ 1 / 2 - 5 * ε / 8 := by linarith
          have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (p₁ : ℝ))
          linarith
        linarith
      exact_mod_cast hsumR
    have hS2H_le_comp : S2H.card ≤ (PY \ S1).card := by
      have h1 : (PY \ S1).card + S1.card = PY.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : S1 ⊆ PY)
      omega
    have hS2H_sum : ∑ q ∈ S2H, (1 : ℝ) / (q : ℝ) ≤ (S2H.card : ℝ) / Y := by
      calc ∑ q ∈ S2H, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S2H, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦ by
            rcases Finset.mem_sdiff.mp hq with ⟨hqSH, hnotPY⟩
            have hqS := (Finset.mem_inter.mp hqSH).1
            have hq_ne_p1 : q ≠ p₁ := (Finset.mem_erase.mp hqS).1
            have hqn := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).2
            have hq_gt_p1 : ⌊(p₁ : ℝ)⌋₊ < q := by
              rw [Nat.floor_natCast]; have := (hq_all q hqn).2.1; omega
            have hq_gt_Y : ⌊Y⌋₊ < q := by
              by_contra hle; push Not at hle
              exact hnotPY (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_p1, hle⟩, (hq_all q hqn).1⟩)
            exact one_div_le_one_div_of_le hY_pos (le_of_lt ((Nat.floor_lt hY_pos.le).mp hq_gt_Y))
        _ = (S2H.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcomp_sum : ((PY \ S1).card : ℝ) / Y ≤ ∑ p ∈ PY \ S1, (1 : ℝ) / (p : ℝ) := by
      calc ((PY \ S1).card : ℝ) / Y = ∑ _p ∈ PY \ S1, (1 : ℝ) / Y := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ p ∈ PY \ S1, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p hp ↦ by
            have hpPY := (Finset.mem_sdiff.mp hp).1
            have hp_pr := (Finset.mem_filter.mp hpPY).2
            have hp_le : (p : ℝ) ≤ Y :=
              (Nat.le_floor_iff hY_pos.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpPY).1).2
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hp_pr.pos) hp_le
    have hPY_split : (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ PY \ S1, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ PY, (1 : ℝ) / (p : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (Finset.inter_subset_right : S1 ⊆ PY)]
    have hcardR : (S2H.card : ℝ) / Y ≤ ((PY \ S1).card : ℝ) / Y :=
      div_le_div_of_nonneg_right (by exact_mod_cast hS2H_le_comp) hY_pos.le
    linarith
  -- Piece 1: PY sum via grh_slab_all_primes_le + pure helper grh_quad_slab_eta_bound (κ = 1/20)
  have hPY_sum : ∑ p ∈ PY, (1 : ℝ) / (p : ℝ) ≤
      Real.log 2 - (ε / 2) / Real.log (p₁ : ℝ) + (ε / 10) / Real.log (p₁ : ℝ) := by
    set η : ℝ := 1 / Real.log (p₁ : ℝ) ^ 2
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 2 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogp1_pos) (by norm_num)]
      have hsq : (4 : ℝ) ≤ Real.log (p₁ : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hlogp1_gt2.le 2
        norm_num at this; exact this
      linarith
    have hslab := grh_slab_all_primes_le hc hθ hη0 hη1 (by linarith) hp1_lt_Y
    have hexp40 : Real.exp (2 / ((1 / 20 : ℝ) * ε)) ≤ (p₁ : ℝ) := by
      rw [show (2 : ℝ) / ((1 / 20 : ℝ) * ε) = 40 / ε by ring]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_left _ _).trans hp1_A2)))
    have h300 : (13271040 * c / ((1 / 20 : ℝ) * ε)) ^ 8 ≤ (p₁ : ℝ) := by
      have hp_big : (300000000 * c / ε) ^ 8 ≤ (p₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hp1_A2))))
      have hbase : 13271040 * c / ((1 / 20 : ℝ) * ε) ≤ 300000000 * c / ε := by
        rw [show 13271040 * c / ((1 / 20 : ℝ) * ε) = 265420800 * c / ε by ring]
        exact div_le_div_of_nonneg_right (by linarith) hε0.le
      exact (pow_le_pow_left₀ (by positivity) hbase 8).trans hp_big
    have hbd := grh_quad_slab_eta_bound hc hp1r hε0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 20)
      hp1_lt_Y hexp40 h300
    have h2κ : (2 * (1 / 20 : ℝ) * ε) / Real.log (p₁ : ℝ) = (ε / 10) / Real.log (p₁ : ℝ) := by ring
    exact hslab.trans (h2κ ▸ hbd)
  -- Piece 2: S2L1 ⊆ P_YZ_U via grh_slab_prime_recip_sum_le at η = 1/2
  have hS2L1_sum : ∑ q ∈ S2L1, (1 : ℝ) / (q : ℝ) ≤
      (ε / 8) / Real.log (p₁ : ℝ) + (ε / 20) / Real.log (p₁ : ℝ) := by
    have h1 : ∑ q ∈ S2L1, (1 : ℝ) / (q : ℝ) ≤ ∑ p ∈ P_YZ_U, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ by positivity
    have hslab := grh_slab_prime_recip_sum_le hc hθ (primorialOdd_pos L) U
      (η := 1 / 2) (by norm_num) le_rfl hY_ge3 hY_lt_Z
    have hlogY_ge : Real.log (p₁ : ℝ) ≤ Real.log Y := Real.log_le_log hp1_pos hp1_lt_Y.le
    have hlog_rat : Real.log (Real.log Z / Real.log Y) ≤ (Real.log D + 1) / Real.log (p₁ : ℝ) := by
      have hZ_eq : Real.log Z = Real.log D + 2 * Real.log (p₁ : ℝ) := by
        dsimp only [Z]; rw [Real.log_mul (by linarith) (pow_ne_zero 2 hp1_pos.ne'), Real.log_pow]; push_cast; ring
      have hY_eq : Real.log Y = Real.log (1 - ε) + 2 * Real.log (p₁ : ℝ) := by
        dsimp only [Y]; rw [Real.log_mul (by linarith) (pow_ne_zero 2 hp1_pos.ne'), Real.log_pow]; push_cast; ring
      have hneg1 : -Real.log (1 - ε) < 1 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) h1ε_gt
        rw [one_div, Real.log_inv] at h; linarith [Real.log_two_lt_d9]
      have h2 := Real.log_le_sub_one_of_pos (div_pos (Real.log_pos (by linarith : (1 : ℝ) < Z)) hlogY_pos)
      have hsub : Real.log Z / Real.log Y - 1 = (Real.log D - Real.log (1 - ε)) / Real.log Y := by
        field_simp [hlogY_pos.ne']; rw [hZ_eq, hY_eq]; ring
      have hnum_le : (Real.log D - Real.log (1 - ε)) / Real.log Y ≤ (Real.log D + 1) / Real.log (p₁ : ℝ) := by
        calc (Real.log D - Real.log (1 - ε)) / Real.log Y
            ≤ (Real.log D + 1) / Real.log Y := div_le_div_of_nonneg_right (by linarith) hlogY_pos.le
          _ ≤ (Real.log D + 1) / Real.log (p₁ : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) hlogp1_pos hlogY_ge
      linarith
    have hmain_p2 : ((U.card : ℝ) / (M.totient : ℝ)) *
        ((1 + 1 / 2 : ℝ) * Real.log (Real.log Z / Real.log Y) + (1 / 2 : ℝ) / Real.log Y) ≤
        (ε / 8) / Real.log (p₁ : ℝ) := by
      have hbr : (1 + 1 / 2 : ℝ) * Real.log (Real.log Z / Real.log Y) + (1 / 2 : ℝ) / Real.log Y ≤
          (2 * (Real.log D + 2)) / Real.log (p₁ : ℝ) := by
        have h12 : (1 / 2 : ℝ) / Real.log Y ≤ (1 / 2 : ℝ) / Real.log (p₁ : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogp1_pos hlogY_ge
        have hmul : (3 / 2 : ℝ) * ((Real.log D + 1) / Real.log (p₁ : ℝ)) + (1 / 2 : ℝ) / Real.log (p₁ : ℝ) =
            ((3 / 2 : ℝ) * Real.log D + 2) / Real.log (p₁ : ℝ) := by ring
        have hle2 : ((3 / 2 : ℝ) * Real.log D + 2) / Real.log (p₁ : ℝ) ≤
            (2 * (Real.log D + 2)) / Real.log (p₁ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlogp1_pos.le
        linarith
      have hδ2 : (U.card : ℝ) / (M.totient : ℝ) ≤ ε / (16 * (Real.log D + 2)) :=
        hL.le.trans (min_le_right _ _)
      have hlogZY_nn : 0 ≤ Real.log (Real.log Z / Real.log Y) :=
        Real.log_nonneg ((one_le_div hlogY_pos).mpr (Real.log_le_log hY_pos hY_lt_Z.le))
      calc ((U.card : ℝ) / (M.totient : ℝ)) *
            ((1 + 1 / 2 : ℝ) * Real.log (Real.log Z / Real.log Y) + (1 / 2 : ℝ) / Real.log Y)
          ≤ (ε / (16 * (Real.log D + 2))) * ((2 * (Real.log D + 2)) / Real.log (p₁ : ℝ)) :=
            mul_le_mul hδ2 hbr (by positivity) (by positivity)
        _ = (ε / 8) / Real.log (p₁ : ℝ) := by field_simp [show Real.log D + 2 ≠ 0 by linarith]; ring
    have hp_big2 : (614400 * c * (U.card : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 4) / ε) ^ 4 ≤ (p₁ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp1_A2)))))
    have herr_p2 := grh_piece2_err_bound hc hp1r hε0 hεhalf (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hp_big2
    linarith
  -- Piece 3: S2L2 (every q ∈ S2L2 has q > Z)
  have hS2L2_sum : ∑ q ∈ S2L2, (1 : ℝ) / (q : ℝ) ≤ (ε / 8) / Real.log (p₁ : ℝ) := by
    have hgtZ : ∀ q ∈ S2L2, Z < (q : ℝ) := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqS2L, hnotYZ⟩
      rcases Finset.mem_sdiff.mp hqS2L with ⟨hqSH, hnotPY⟩
      rcases Finset.mem_sdiff.mp hqSH with ⟨hqS, hnotH⟩
      have hqp : q ≠ P.p := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).1
      have hqn : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hqS).2).2
      have hq_gt_p1 : ⌊(p₁ : ℝ)⌋₊ < q := by
        rw [Nat.floor_natCast]; have := (hq_all q hqn).2.1
        have := (Finset.mem_erase.mp hqS).1; omega
      have hq_gt_Y : ⌊Y⌋₊ < q := by
        by_contra hle; push Not at hle
        exact hnotPY (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_p1, hle⟩, (hq_all q hqn).1⟩)
      have hsm : ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1 := by
        by_contra hno; push Not at hno
        have hmem := opn_non_psUpTo_subset (K := K) P (Finset.mem_filter.mpr ⟨hqn, hno⟩)
        exact hnotH ((Finset.mem_insert.mp hmem).resolve_left hqp)
      obtain ⟨hcop, hmemU⟩ := opn_smooth_mem_allowedClasses hodd hperf hL_lt hqn hsm
      have hq_gt_Z : ⌊Z⌋₊ < q := by
        by_contra hle; push Not at hle
        exact hnotYZ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_Y, hle⟩, (hq_all q hqn).1,
          ZMod.unitOfCoprime q hcop, hmemU, (ZMod.coe_unitOfCoprime q hcop).symm⟩)
      exact (Nat.floor_lt (by linarith)).mp hq_gt_Z
    have hS2L2_sub : S2L2 ⊆ n.primeFactors := fun q hq ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1).1).2).2
    calc ∑ q ∈ S2L2, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ S2L2, (1 : ℝ) / Z :=
          Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (by linarith) (hgtZ q hq).le
      _ = (S2L2.card : ℝ) / Z := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (n.primeFactors.card : ℝ) / Z :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS2L2_sub)) (by linarith)
      _ ≤ (C * (p₁ : ℝ) ^ 2 / Real.log (p₁ : ℝ)) / (D * (p₁ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hω_ub (by linarith)
      _ = (C / D) / Real.log (p₁ : ℝ) := by field_simp [hp1_pos.ne', hlogp1_pos.ne', show D ≠ 0 by linarith]
      _ ≤ (ε / 8) / Real.log (p₁ : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hlogp1_pos.le
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          have := (div_le_iff₀ hε0).mp hD_ge; linarith
  -- Piece 4: {p₁, P.p} + 1/(p₁ - 1) ≤ (ε / 20) / log p₁
  have hrem_sum : 1 / (p₁ : ℝ) + 1 / (P.p : ℝ) + 1 / ((p₁ : ℝ) - 1) ≤
      (ε / 20) / Real.log (p₁ : ℝ) := by
    have hp_ge_p1 : (p₁ : ℝ) ≤ (P.p : ℝ) := by
      have hp_dvd : P.p ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
      exact_mod_cast Nat.minFac_le_of_dvd P.hp_prime.two_le hp_dvd
    have h4p1 : 1 / (p₁ : ℝ) + 1 / (P.p : ℝ) + 1 / ((p₁ : ℝ) - 1) ≤ 4 / (p₁ : ℝ) := by
      have h1 : 1 / (P.p : ℝ) ≤ 1 / (p₁ : ℝ) := one_div_le_one_div_of_le hp1_pos hp_ge_p1
      have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 2 / (p₁ : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hp1_pos]; linarith
      have h3 : 1 / (p₁ : ℝ) + 1 / (p₁ : ℝ) + 2 / (p₁ : ℝ) = 4 / (p₁ : ℝ) := by ring
      linarith
    have hp_big : (32 / ((1 / 20 : ℝ) * ε)) ^ 2 ≤ (p₁ : ℝ) := by
      rw [show (32 : ℝ) / ((1 / 20 : ℝ) * ε) = 640 / ε by ring]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp1_A2)))))
    have h4le := grh_four_div_le_eps_div_log (by linarith) hε0 (by norm_num : (0 : ℝ) < 1 / 20) hp_big
    rw [show (1 / 20 : ℝ) * ε = ε / 20 by ring] at h4le
    linarith
  -- Assemble all pieces
  have hcov_all : n.primeFactors ⊆ {p₁} ∪ {P.p} ∪ S1 ∪ S2H ∪ S2L1 ∪ S2L2 := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_cases h1 : q = p₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · by_cases h2 : q = P.p
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hq⟩⟩
        by_cases hPY : q ∈ PY
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hqS, hPY⟩))))
        · by_cases hH : q ∈ H
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_sdiff.mpr
              ⟨Finset.mem_inter.mpr ⟨hqS, hH⟩, hPY⟩)))
          · have hqS2L : q ∈ S2L :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hqS, hH⟩, hPY⟩
            by_cases hYZ : q ∈ P_YZ_U
            · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨hqS2L, hYZ⟩))
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hqS2L, hYZ⟩)
  have htot : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
      1 / (p₁ : ℝ) + 1 / (P.p : ℝ) + (∑ q ∈ S1, (1 : ℝ) / (q : ℝ)) +
        (∑ q ∈ S2H, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ S2L1, (1 : ℝ) / (q : ℝ)) +
        (∑ q ∈ S2L2, (1 : ℝ) / (q : ℝ)) := by
    have hnn : ∀ s : Finset ℕ, 0 ≤ ∑ q ∈ s, (1 : ℝ) / (q : ℝ) :=
      fun s ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
      hcov_all fun _ _ _ ↦ by positivity
    have u1 := Finset.sum_union_inter (s₁ := {p₁} ∪ {P.p} ∪ S1 ∪ S2H ∪ S2L1) (s₂ := S2L2)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u2 := Finset.sum_union_inter (s₁ := {p₁} ∪ {P.p} ∪ S1 ∪ S2H) (s₂ := S2L1)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u3 := Finset.sum_union_inter (s₁ := {p₁} ∪ {P.p} ∪ S1) (s₂ := S2H)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u4 := Finset.sum_union_inter (s₁ := {p₁} ∪ {P.p}) (s₂ := S1)
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have u5 := Finset.sum_union_inter (s₁ := {p₁}) (s₂ := {P.p})
      (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    rw [Finset.sum_singleton, Finset.sum_singleton] at u5
    linarith [hnn (({p₁} ∪ {P.p} ∪ S1 ∪ S2H ∪ S2L1) ∩ S2L2),
      hnn (({p₁} ∪ {P.p} ∪ S1 ∪ S2H) ∩ S2L1),
      hnn (({p₁} ∪ {P.p} ∪ S1) ∩ S2H), hnn (({p₁} ∪ {P.p}) ∩ S1), hnn ({p₁} ∩ {P.p})]
  have hfinal_gap : -((ε / 2) / Real.log (p₁ : ℝ)) + (ε / 10) / Real.log (p₁ : ℝ) +
      (ε / 8) / Real.log (p₁ : ℝ) + (ε / 20) / Real.log (p₁ : ℝ) +
      (ε / 8) / Real.log (p₁ : ℝ) + (ε / 20) / Real.log (p₁ : ℝ) =
      -((ε / 20) / Real.log (p₁ : ℝ)) := by ring
  have hneg : -((ε / 20) / Real.log (p₁ : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  linarith

/-- **GRH finiteness for polynomial-`ω` OPNs with `PS`-smooth exponents**: under
`ExplicitGRHThetaAPStmt c` (`0 < c`), for every finite set `PS` of odd primes, `C > 0`,
`β < 2`, and `A > 0`, there are only finitely many odd perfect numbers with
`ω(n) ≤ C p₁ ^ A` and `#{q ∣ n : ∀ r ∈ PS, ¬ (r ∣ v_q(n) + 1)} ≤ p₁ ^ β`. -/
theorem finite_opn_of_grh_poly_omega_and_smooth_exp
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r)
    {C β A : ℝ} (hC : 0 < C) (hβ : β < 2) (hA : 0 < A) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (omega n : ℝ) ≤ C * (n.minFac : ℝ) ^ A ∧
      ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ β}.Finite := by
  obtain ⟨P₀, hP₀⟩ := explicit_grh_smooth_super_norton hc hθ PS hPS hβ (show 0 < A + 1 by linarith)
  set P₁ : ℕ := max (max P₀ 1) ⌈C⌉₊
  refine (dickson_odd_perfect_omega_le_finite ⌊C * (P₁ : ℝ) ^ A⌋₊).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hω_le, hbad_le⟩
  refine ⟨hodd, hperf, ?_⟩
  have hlt : n.minFac < P₁ := by
    by_contra hge; push Not at hge
    have hgt := hP₀ n hodd hperf ((le_max_left P₀ 1).trans ((le_max_left _ _).trans hge)) hbad_le
    have hC_le : C ≤ (n.minFac : ℝ) := (Nat.le_ceil C).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hge))
    have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by
      have : 1 ≤ n.minFac := (le_max_right P₀ 1).trans ((le_max_left _ _).trans hge)
      exact_mod_cast this
    have hpow_le : C * (n.minFac : ℝ) ^ A ≤ (n.minFac : ℝ) ^ (A + 1) := by
      rw [Real.rpow_add hmf_pos, Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_left hC_le (Real.rpow_nonneg hmf_pos.le A)
    have : (n.primeFactors.card : ℝ) ≤ C * (n.minFac : ℝ) ^ A := hω_le
    linarith
  have hω_bd : (omega n : ℝ) ≤ C * (P₁ : ℝ) ^ A :=
    hω_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) hA.le) hC.le)
  exact (Nat.le_floor_iff (by positivity)).mpr hω_bd

/-- **GRH sharp quadratic-spread finiteness**: under `ExplicitGRHThetaAPStmt c` (`0 < c`), for
every `0 < ε < 1`, there are only finitely many odd perfect numbers with
`P₁(n) ≤ (1 - ε) p₁(n) ^ 2`. -/
theorem finite_opn_of_grh_sharp_quadratic_spread
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ (1 - ε) * (n.minFac : ℝ) ^ 2}.Finite := by
  set P₀ : ℕ := max (max 16 (⌈2 / (1 - ε)⌉₊ + 1))
    (max (⌈Real.exp (16 / ε)⌉₊ + 1)
      (max (⌈(300000000 * c / ε) ^ 8⌉₊ + 1) (⌈(256 / ε) ^ 2⌉₊ + 1)))
  refine (dickson_odd_perfect_omega_le_finite (P₀ ^ 2)).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hP1_le⟩
  refine ⟨hodd, hperf, ?_⟩
  obtain ⟨hmf3, hq_all, hab⟩ := opn_abundancy_log_grh hodd hperf
  have hlt_P0 : n.minFac < P₀ := by
    by_contra hge; push Not at hge
    set p₁ := n.minFac
    have hp1_16 : (16 : ℝ) ≤ (p₁ : ℝ) := by
      exact_mod_cast (le_max_left 16 _).trans ((le_max_left _ _).trans hge)
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
    have hlogp1_gt2 : 2 < Real.log (p₁ : ℝ) := by
      have he2 : Real.exp 2 < 16 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h := Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hp1_16)
      rwa [Real.log_exp] at h
    have hlogp1_pos : 0 < Real.log (p₁ : ℝ) := by linarith
    set Y : ℝ := (1 - ε) * (p₁ : ℝ) ^ 2
    have h2_le : 2 / (1 - ε) ≤ (p₁ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_right 16 _).trans ((le_max_left _ _).trans hge))))
    have hp1_lt_Y : (p₁ : ℝ) < Y := by
      have := (div_le_iff₀ (show 0 < 1 - ε by linarith)).mp h2_le
      dsimp only [Y]; nlinarith
    have hY_pos : 0 < Y := by linarith
    have hlogY_pos : 0 < Real.log Y :=
      lt_trans zero_lt_one (one_lt_log_three_grh.trans_le (Real.log_le_log (by norm_num) (by linarith : 3 ≤ Y)))
    set η : ℝ := 1 / Real.log (p₁ : ℝ) ^ 2
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 / 2 := by
      dsimp only [η]
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogp1_pos) (by norm_num)]
      have hsq : (4 : ℝ) ≤ Real.log (p₁ : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hlogp1_gt2.le 2
        norm_num at this; exact this
      linarith
    have hslab := grh_slab_all_primes_le hc hθ hη0 hη1 (by linarith) hp1_lt_Y
    have hsub : n.primeFactors.erase p₁ ⊆ (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqne, hqn⟩
      have hq_gt : ⌊(p₁ : ℝ)⌋₊ < q := by
        rw [Nat.floor_natCast]; have := (hq_all q hqn).2.1; omega
      have hq_le : q ≤ ⌊Y⌋₊ :=
        (Nat.le_floor_iff hY_pos.le).mpr ((Nat.cast_le.mpr (hq_all q hqn).2.2).trans hP1_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, (hq_all q hqn).1⟩
    have hsum_er : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
        1 / (p₁ : ℝ) + ∑ p ∈ (Finset.Ioc ⌊(p₁ : ℝ)⌋₊ ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have h1 : ∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ) ≤
          1 / (p₁ : ℝ) + ∑ q ∈ n.primeFactors.erase p₁, (1 : ℝ) / (q : ℝ) := by
        by_cases hmem : p₁ ∈ n.primeFactors
        · rw [Finset.add_sum_erase n.primeFactors (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hmem]
        · rw [Finset.erase_eq_of_notMem hmem]; linarith [show (0 : ℝ) ≤ 1 / (p₁ : ℝ) by positivity]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
        hsub fun _ _ _ ↦ by positivity
      linarith
    have hexp16 : Real.exp (2 / ((1 / 8 : ℝ) * ε)) ≤ (p₁ : ℝ) := by
      rw [show (2 : ℝ) / ((1 / 8 : ℝ) * ε) = 16 / ε by ring]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hge))))
    have h300 : (13271040 * c / ((1 / 8 : ℝ) * ε)) ^ 8 ≤ (p₁ : ℝ) := by
      have hp_big : (300000000 * c / ε) ^ 8 ≤ (p₁ : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hge)))))
      have hbase : 13271040 * c / ((1 / 8 : ℝ) * ε) ≤ 300000000 * c / ε := by
        rw [show 13271040 * c / ((1 / 8 : ℝ) * ε) = 106168320 * c / ε by ring]
        exact div_le_div_of_nonneg_right (by linarith) hε0.le
      exact (pow_le_pow_left₀ (by positivity) hbase 8).trans hp_big
    have hslab_bd := grh_quad_slab_eta_bound hc hp1_16 hε0 hε1 (by norm_num : (0 : ℝ) < 1 / 8)
      hp1_lt_Y hexp16 h300
    have h2κ : (2 * (1 / 8 : ℝ) * ε) / Real.log (p₁ : ℝ) = (ε / 4) / Real.log (p₁ : ℝ) := by ring
    have hrem : 1 / (p₁ : ℝ) + 1 / ((p₁ : ℝ) - 1) ≤ (ε / 8) / Real.log (p₁ : ℝ) := by
      have h4 : 1 / (p₁ : ℝ) + 1 / ((p₁ : ℝ) - 1) ≤ 4 / (p₁ : ℝ) := by
        have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 2 / (p₁ : ℝ) := by
          rw [div_le_div_iff₀ (by linarith) hp1_pos]; linarith
        have h3 : 1 / (p₁ : ℝ) + 2 / (p₁ : ℝ) ≤ 4 / (p₁ : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hp1_pos.le
        linarith
      have hp_big : (32 / ((1 / 8 : ℝ) * ε)) ^ 2 ≤ (p₁ : ℝ) := by
        rw [show (32 : ℝ) / ((1 / 8 : ℝ) * ε) = 256 / ε by ring]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hge)))))
      have h4le := grh_four_div_le_eps_div_log (by linarith) hε0 (by norm_num : (0 : ℝ) < 1 / 8) hp_big
      rw [show (1 / 8 : ℝ) * ε = ε / 8 by ring] at h4le
      linarith
    have hsum_neg : -((ε / 2) / Real.log (p₁ : ℝ)) + (ε / 4) / Real.log (p₁ : ℝ) +
        (ε / 8) / Real.log (p₁ : ℝ) = -((ε / 8) / Real.log (p₁ : ℝ)) := by ring
    have hneg : -((ε / 8) / Real.log (p₁ : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith [hslab.trans (h2κ ▸ hslab_bd)]
  have hω_le_P1 : omega n ≤ nthLargestPrimeFactor n 1 := by
    unfold omega
    have hsub : n.primeFactors ⊆ Finset.Icc 1 (nthLargestPrimeFactor n 1) := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, (hq_all q hq).2.2⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  have hP1_le_sq : nthLargestPrimeFactor n 1 ≤ P₀ ^ 2 := by
    have h1 : (nthLargestPrimeFactor n 1 : ℝ) ≤ ((P₀ ^ 2 : ℕ) : ℝ) := by
      calc (nthLargestPrimeFactor n 1 : ℝ)
          ≤ (1 - ε) * (n.minFac : ℝ) ^ 2 := hP1_le
        _ ≤ 1 * (n.minFac : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (n.minFac : ℝ) ^ 2 := one_mul _
        _ ≤ (P₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hlt_P0.le) 2
        _ = ((P₀ ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast h1
  exact hω_le_P1.trans hP1_le_sq

/-- **GRH sub-quadratic spread finiteness (`D < 2`)**: under `ExplicitGRHThetaAPStmt c` (`0 < c`),
for every `C > 0` and `D < 2`, there are only finitely many odd perfect numbers with
`P₁(n) ≤ C p₁(n) ^ D`. -/
theorem finite_opn_of_grh_spread_lt_two
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {C D : ℝ} (hC : 0 < C) (hD : D < 2) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D}.Finite := by
  set P₀ : ℕ := max 3 ⌈(2 * C) ^ (1 / (2 - D))⌉₊
  have hfin1 := dickson_odd_perfect_omega_le_finite ⌊C * (P₀ : ℝ) ^ max 0 D⌋₊
  have hfin2 := finite_opn_of_grh_sharp_quadratic_spread hc hθ (ε := 1 / 2)
    (by norm_num) (by norm_num)
  refine (hfin1.union hfin2).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hP1_le⟩
  obtain ⟨hmf3, hq_all, _⟩ := opn_abundancy_log_grh hodd hperf
  by_cases hlt : n.minFac < P₀
  · left
    refine ⟨hodd, hperf, ?_⟩
    have hω_le_P1 : omega n ≤ nthLargestPrimeFactor n 1 := by
      unfold omega
      have hsub : n.primeFactors ⊆ Finset.Icc 1 (nthLargestPrimeFactor n 1) := fun q hq ↦
        Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, (hq_all q hq).2.2⟩
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    have hmf1 : (1 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast (show 1 ≤ n.minFac by omega)
    have hbd : (omega n : ℝ) ≤ C * (P₀ : ℝ) ^ max 0 D := by
      calc (omega n : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by exact_mod_cast hω_le_P1
        _ ≤ C * (n.minFac : ℝ) ^ D := hP1_le
        _ ≤ C * (n.minFac : ℝ) ^ max 0 D :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmf1 (le_max_right 0 D)) hC.le
        _ ≤ C * (P₀ : ℝ) ^ max 0 D :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) (le_max_left 0 D))
              hC.le
    exact (Nat.le_floor_iff (by positivity)).mpr hbd
  · right
    push Not at hlt
    refine ⟨hodd, hperf, ?_⟩
    have hp_big : (2 * C) ^ (1 / (2 - D)) ≤ (n.minFac : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans hlt))
    have hpow := Real.rpow_le_rpow (by positivity) hp_big (show 0 ≤ 2 - D by linarith)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - D ≠ 0),
      Real.rpow_one] at hpow
    have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast (show 0 < n.minFac by omega)
    have hC_le : C * (n.minFac : ℝ) ^ D ≤ (1 - 1 / 2 : ℝ) * (n.minFac : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hmf_pos.le D)
      have hadd : (n.minFac : ℝ) ^ (2 - D) * (n.minFac : ℝ) ^ D = (n.minFac : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hmf_pos, ← Real.rpow_natCast]; ring_nf
      rw [hadd] at hmul; linarith
    exact hP1_le.trans hC_le

/-! ### Block 4 — 100% Unconditional Non-Tier-C Wall, Regime II Tightening & Anti-Spoof -/

/-- **[Unconditional Pure-`ℕ` Non-Tier-C Super-Exponential Euler-Prime Wall]**:
Every odd perfect number `n` outside Tier C (`n ≤ (radical n) ^ 2`) with
`P.p ≤ n.minFac ^ (3 * n.minFac)` unconditionally satisfies `n.minFac ≤ 356 ∧ omega n ≤ 1554`
(combining the universal `20/29` Tier C bound with `minFac_mod210_bound_tight`). -/
theorem opn_non_tierC_superexp_euler_prime_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hfail : n ≤ (radical n) ^ 2) (P : OddPerfectParams n)
    (hp_le : P.p ≤ n.minFac ^ (3 * n.minFac)) :
    n.minFac ≤ 356 ∧ omega n ≤ 1554 := by
  have hmf3 : 3 ≤ n.minFac := (opn_abundancy_log_grh hodd hperf).1
  have hpow_le : n.minFac ^ (20 * omega n) ≤ P.p ^ 29 * n.minFac ^ 113 := by
    by_contra hlt
    have hrad := (odd_perfect_radical_sq_lt_self_sharp_high_omega
      n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hα4 P.hn_eq).1 (not_le.mp hlt)
    omega
  have hpow_comb : n.minFac ^ (20 * omega n) ≤ n.minFac ^ (87 * n.minFac + 113) := by
    calc n.minFac ^ (20 * omega n)
        ≤ P.p ^ 29 * n.minFac ^ 113 := hpow_le
      _ ≤ (n.minFac ^ (3 * n.minFac)) ^ 29 * n.minFac ^ 113 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp_le 29)
      _ = n.minFac ^ (87 * n.minFac + 113) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have h20 : 20 * omega n ≤ 87 * n.minFac + 113 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < n.minFac)).mp hpow_comb
  have h210 : 1128 * n.minFac < 250 * omega n + 13113 := minFac_mod210_bound_tight n hodd hperf
  have h358 : n.minFac ≤ 358 := by omega
  by_cases h1 : n.minFac = 358
  · omega
  · by_cases h2 : n.minFac = 357
    · omega
    · omega

/-- **Unconditional finiteness corollary** for Non-Tier-C OPNs with `P.p ≤ p₁ ^ (3 * p₁)`. -/
theorem finite_opn_non_tierC_superexp_euler_prime_unconditional :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n ≤ (radical n) ^ 2 ∧
      ∃ P : OddPerfectParams n, P.p ≤ n.minFac ^ (3 * n.minFac)}.Finite := by
  refine (dickson_odd_perfect_omega_le_finite 1554).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hfail, P, hp_le⟩
  exact ⟨hodd, hperf, (opn_non_tierC_superexp_euler_prime_unconditional
    n hodd hperf hfail P hp_le).2⟩

/-- **[Unconditional Regime II Polynomial-Spread Tightening]**:
For every odd perfect number `n` with `P : OddPerfectParams n` and `1 ≤ e_min ≤ v_q(m)` for all
`q ∈ P.m.primeFactors`:
1. In Regime II (`2 < T(m)`), `P.m.minFac ^ (2 * e_min) < P.p` and `n.minFac ^ (2 * e_min) < P.p`;
2. Hence polynomial spread `P₁(n) ≤ p₁(n) ^ D` with `D ≤ 2 * e_min` forces Regime I (`T(m) < 2`). -/
theorem opn_poly_spread_regime_two_forces_small_emin
    (n : ℕ) (P : OddPerfectParams n) {D : ℝ} {e_min : ℕ}
    (he_min : 1 ≤ e_min) (hall : ∀ q ∈ P.m.primeFactors, e_min ≤ P.m.factorization q) :
    let T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
    (2 < T → P.m.minFac ^ (2 * e_min) < P.p ∧ n.minFac ^ (2 * e_min) < P.p) ∧
    ((nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D → D ≤ (2 * e_min : ℝ) → T < 2) := by
  dsimp only
  obtain ⟨hT_ne2, _, hRegII⟩ := opn_global_sub_super_two_dichotomy n P
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hm_gt1 : 1 < P.m := by
    by_contra hle; have hm1 : P.m = 1 := by omega
    have hσ1 : σ 1 (P.m ^ 2) = 1 := by rw [hm1]; decide
    have hsm := P.hsigma_m
    have hpα : 5 ≤ P.p ^ P.α := hp5.trans
      (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right P.hp_prime.pos hα1))
    have : 5 ≤ P.p ^ P.α * P.s * P.u ^ 2 := by
      calc 5 = 5 * 1 := (mul_one 5).symm
        _ ≤ P.p ^ P.α * (P.s * P.u ^ 2) :=
            Nat.mul_le_mul hpα (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
        _ = P.p ^ P.α * P.s * P.u ^ 2 := by ring
    rw [hσ1] at hsm; omega
  have hm_odd : Odd P.m := by
    have hmod4_sum : ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), P.p ^ i) % 4 = (k + 1) % 4 := by
      have hp4 : ∀ i : ℕ, P.p ^ i % 4 = 1 := fun i ↦ by
        induction i with | zero => rfl | succ i ih => rw [pow_succ, Nat.mul_mod, ih, P.hp4]
      intro k; induction k with
      | zero => rw [Finset.range_one, Finset.sum_singleton, pow_zero]; rfl
      | succ k ih => rw [Finset.sum_range_succ, Nat.add_mod, ih, hp4]; omega
    have hσp_mod4 : (2 * P.s * P.v ^ 2) % 4 = 2 := by
      rw [← P.hsigma_p, sigma_one_prime_pow P.hp_prime, hmod4_sum P.α]; have := P.hα4; omega
    have hs_odd : Odd P.s := by
      rw [Nat.odd_iff]; by_contra h; rcases Nat.dvd_of_mod_eq_zero (by omega : P.s % 2 = 0) with ⟨a, ha⟩
      have : 2 * P.s * P.v ^ 2 = 4 * (a * P.v ^ 2) := by rw [ha]; ring
      omega
    have hv_odd : Odd P.v := by
      rw [Nat.odd_iff]; by_contra h; rcases Nat.dvd_of_mod_eq_zero (by omega : P.v % 2 = 0) with ⟨b, hb⟩
      have : 2 * P.s * P.v ^ 2 = 4 * (2 * P.s * b ^ 2) := by rw [hb]; ring
      omega
    have hgeom_odd : ∀ q e : ℕ, Odd (∑ i ∈ Finset.range (2 * e + 1), q ^ i) := fun q e ↦ by
      induction e with
      | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
      | succ e ih =>
        rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, add_assoc,
          show q ^ (2 * e + 1) + q ^ (2 * e + 1 + 1) = q ^ (2 * e + 1) * (1 + q) by rw [pow_succ]; ring]
        exact (Nat.even_or_odd q).elim
          (fun hq ↦ ih.add_even ((hq.pow_of_ne_zero (by omega)).mul_right _))
          (fun hq ↦ ih.add_even ((odd_one.add_odd hq).mul_left _))
    have hσm_odd : Odd (σ 1 (P.m ^ 2)) := by
      rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne')]
      have hprod_odd : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, Odd (f q)) → Odd (∏ q ∈ S, f q) := by
        intro S f hf; classical
        induction S using Finset.induction_on with
        | empty => rw [Finset.prod_empty]; exact odd_one
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).mul (ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq))
      refine hprod_odd _ _ fun q hq ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
        sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hq)]
      exact hgeom_odd q (P.m.factorization q)
    have hu_odd : Odd P.u := by
      rw [Nat.odd_iff]; by_contra h
      have h2u : 2 ∣ P.u := Nat.dvd_of_mod_eq_zero (by omega)
      have h2σ : 2 ∣ σ 1 (P.m ^ 2) := by
        rw [P.hsigma_m]
        exact dvd_mul_of_dvd_right (dvd_pow h2u (by decide : 2 ≠ 0)) _
      exact (Nat.not_even_iff_odd.mpr hσm_odd) (even_iff_two_dvd.mpr h2σ)
    exact (hs_odd.mul hu_odd).mul hv_odd
  have ha_pr : P.m.minFac.Prime := Nat.minFac_prime (by omega)
  have ha3 : 3 ≤ P.m.minFac := by
    have ho : Odd P.m.minFac := Odd.of_dvd_nat hm_odd (Nat.minFac_dvd P.m)
    have := ha_pr.two_le; have := Nat.odd_iff.mp ho; omega
  have hmf_le_a : n.minFac ≤ P.m.minFac := by
    have hdvd : P.m.minFac ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.minFac_dvd P.m) (by decide : 2 ≠ 0)) _
    exact Nat.minFac_le_of_dvd ha_pr.two_le hdvd
  have hregII_pow : 2 < (∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) →
      P.m.minFac ^ (2 * e_min) < P.p ∧ n.minFac ^ (2 * e_min) < P.p := by
    intro hT2
    have hbar := (hRegII hT2).2.2 e_min he_min hall
    set a := P.m.minFac
    have hpow_ge9 : 9 ≤ a ^ (2 * e_min) := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ a ^ 2 := Nat.pow_le_pow_left ha3 2
        _ ≤ a ^ (2 * e_min) := Nat.pow_le_pow_right ha_pr.pos (by omega)
    have ha_lt_p : a ^ (2 * e_min) < P.p := by
      by_contra hge; push Not at hge
      have hmul_le : (a + 4) * (P.p + 1) ≤ (a + 4) * (a ^ (2 * e_min) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpow1 : a ^ (2 * e_min + 1) = a * a ^ (2 * e_min) := pow_succ' a (2 * e_min)
      rw [hpow1] at hbar
      have hcontra : (a + 4) * (a ^ (2 * e_min) + 1) ≤ 4 * (a * a ^ (2 * e_min)) := by
        nlinarith [ha3, hpow_ge9]
      omega
    exact ⟨ha_lt_p, lt_of_le_of_lt (Nat.pow_le_pow_left hmf_le_a _) ha_lt_p⟩
  refine ⟨hregII_pow, fun hspread hD_le ↦ ?_⟩
  by_contra hnot
  have hT2 : 2 < ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1) :=
    lt_of_le_of_ne (not_lt.mp hnot) hT_ne2.symm
  have hlt_p := (hregII_pow hT2).2
  have hn_pos : 0 < n := by rw [P.hn_eq]; positivity
  have hp_mem : P.p ∈ n.primeFactors := by
    refine (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨P.hp_prime, ?_⟩
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
  have hp_le_P1 : P.p ≤ nthLargestPrimeFactor n 1 := le_nthLargestPrimeFactor_one_of_mem hp_mem
  have hmf_ge1 : (1 : ℝ) ≤ (n.minFac : ℝ) := by
    have hn_gt1 : 1 < n := by
      have hpα : 5 ≤ P.p ^ P.α := hp5.trans
        (le_trans (by rw [pow_one]) (Nat.pow_le_pow_right P.hp_prime.pos hα1))
      have h5 : 5 ≤ P.p ^ P.α * P.m ^ 2 := by
        calc 5 = 5 * 1 := (mul_one 5).symm
          _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul hpα (pow_pos hm_pos 2)
      rw [P.hn_eq]
      exact lt_of_lt_of_le (by decide : 1 < 5) h5
    exact_mod_cast (Nat.minFac_prime (by omega)).one_le
  have hlt_R : (n.minFac : ℝ) ^ ((2 * e_min : ℕ) : ℝ) < (nthLargestPrimeFactor n 1 : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (lt_of_lt_of_le hlt_p hp_le_P1)
  have hD_le' : D ≤ ((2 * e_min : ℕ) : ℝ) := by push_cast; exact hD_le
  have hpow_le : (n.minFac : ℝ) ^ D ≤ (n.minFac : ℝ) ^ ((2 * e_min : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hmf_ge1 hD_le'
  linarith

/-- **[Pure-`ℕ` Anti-Spoof Filter on Descartes' Spoof `198585576189`]** for GRH Super-Norton,
smooth-exponent filtering (`PS = {3}`), and the unconditional Non-Tier-C Euler-prime wall:
`N = 198585576189 = 61 * (3 * 7 * 11 * 13 * 19)^2` satisfies `N ≤ (radical N)^2`,
`61 ≤ N.minFac ^ (3 * N.minFac)`, `N.minFac = 3 ≤ 356`, `omega N = 6 ≤ 1554`, has only ONE
prime factor (`61`) avoiding `3 ∣ v_q(N) + 1` and ZERO prime factors with `v_q(N) > 2`, yet
strictly violates the Tier C `20/29` bound (`3 ^ 113 < 3 ^ 120`) and `¬ Nat.Perfect N`. -/
theorem descartes_grh_super_norton_anti_spoof :
    let N := descartesSpoofNat
    N = 198585576189 ∧
    N.minFac = 3 ∧
    omega N = 6 ∧
    N ≤ (radical N) ^ 2 ∧
    61 ≤ N.minFac ^ (3 * N.minFac) ∧
    (N.primeFactors.filter (fun q ↦ ∀ r ∈ ({3} : Finset ℕ), ¬ (r ∣ N.factorization q + 1))).card = 1 ∧
    N.primeFactors.filter (fun q ↦ 2 < N.factorization q) = ∅ ∧
    N.minFac ^ 113 < N.minFac ^ (20 * omega N) ∧
    ¬ Nat.Perfect N := by
  dsimp only
  obtain ⟨hNeq, _, hmf, hω, hK1, hrad_le, _, h20, hnotperf⟩ :=
    descartesSpoof_tier_C_three_fourths_anti_spoof_filter
  obtain ⟨hval, hpf, _, _, hv61, hH, _⟩ := descartesSpoof_factorization_invariants
  have hNeq' : descartesSpoofNat = (spoofValue descartesSpoof).natAbs := by
    rw [hNeq, hval]
  rw [hK1, one_pow, mul_one] at h20
  have hfilt3 :
      descartesSpoofNat.primeFactors.filter
        (fun q ↦ ∀ r ∈ ({3} : Finset ℕ), ¬ (r ∣ descartesSpoofNat.factorization q + 1)) = {61} := by
    rw [hNeq']
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, hpf, Finset.mem_insert]
    have hfac2 : ∀ p ∈ ({3, 7, 11, 13, 19} : Finset ℕ),
        (spoofValue descartesSpoof).natAbs.factorization p = 2 := by
      have h198 : (spoofValue descartesSpoof).natAbs =
          3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by rw [hval]; norm_num
      have hp3 : Nat.Prime 3 := by decide
      have hp7 : Nat.Prime 7 := by decide
      have hp11 : Nat.Prime 11 := by decide
      have hp13 : Nat.Prime 13 := by decide
      have hp19 : Nat.Prime 19 := by decide
      have hp61 : Nat.Prime 61 := by decide
      intro p hp
      rw [h198,
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow,
        hp13.factorization_pow, hp19.factorization_pow, hp61.factorization_pow]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [add_apply, Finsupp.single_apply]; norm_num)
    constructor
    · rintro ⟨hq, hndvd⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; apply hndvd; rw [hfac2 3 (by decide)]
      · exfalso; apply hndvd; rw [hfac2 7 (by decide)]
      · exfalso; apply hndvd; rw [hfac2 11 (by decide)]
      · exfalso; apply hndvd; rw [hfac2 13 (by decide)]
      · exfalso; apply hndvd; rw [hfac2 19 (by decide)]
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [hv61]; decide⟩
  refine ⟨hNeq, hmf, hω, hrad_le, by rw [hmf]; norm_num, by rw [hfilt3, Finset.card_singleton],
    hNeq' ▸ hH, h20, hnotperf⟩

end Strategy.Proofs
