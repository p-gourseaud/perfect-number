module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs
public import Strategy.CanonicalForm
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Sqrt
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Division
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-!
# Logarithmic-Scale Bound Automation & Certified `IntervalDyadicReal` Bounds

Provides a lightweight, zero-global-instance (`IMP-06`) toolkit for proving real and natural-number
inequalities on a logarithmic scale in odd perfect number (OPN) formalizations, paired with
kernel-checked `IntervalDyadicReal` (`dyadic_interval`) enclosures for `Real.exp`, `Real.log`, and
`Real.sqrt`.

## Structure

1. **Pure-Mathlib `LogScale` micro-library (`Strategy.Proofs.LogScale`)**:
   - `HasLogBound (u : Bool) (F : ℝ) (l : outParam ℝ) : Prop`, with `HasLogUpper := HasLogBound true`
     (`|F| ≤ Real.exp l`) and `HasLogLower := HasLogBound false` (`Real.exp l ≤ F`).
   - Core elimination and introduction lemmas (`hasLogUpper_iff`, `hasLogLower_iff`,
     `HasLogBound.pos`, `HasLogBound.le_exp`, `HasLogBound.of_mem_Icc`,
     `HasLogBound.of_lower_of_upper`, `hasLogBound_log`, `hasLogUpper_of_abs_le`,
     `hasLogUpper_of_le_of_nonneg`, `hasLogBound_rpow`, `hasLogUpper_of_pow_le`, …).
   - **Scoped-only** combinator instances (`scoped instance`, zero global instances per `IMP-06`),
     activated locally via `open scoped Strategy.Proofs.LogScale`, covering `natCast`, `ofNat`,
     `1`, `exp c`, `F ^ A`, `√F`, `F * G`, `F + G`, `F⁻¹`, `F / G`, `↑(A * B)`, `↑(A + B)`,
     `↑(A ^ B)`, `|F|`, `F - G`, and `F ^ r` for positive real exponents `r`.
   - Comparison theorems (`lt_of_hasLogBound`, `le_of_hasLogBound`, `nat_lt_of_hasLogBound`,
     `nat_le_of_hasLogBound`) and `scale_arith` / `scale_split` tactics.

2. **Certified `IntervalDyadicReal` (`Exp`, `Log`, `Sqrt`) numerical bounds**:
   - Kernel-checked enclosures for `Real.log 2`, `Real.log 3`, `Real.log 5`, `Real.log 10`,
     `Real.exp 1`, `√31`, `Real.log (31 / 25) < 1 / √31 + (29 / 25) / 31`, Euler-product log
     estimates, and radical-regime exponential comparisons (`55/92` vs `73/122`).

3. **Concrete OPN demonstration theorems**:
   - Unconditional log-scale lemmas for `Strategy.OddPerfectParams n` (`P.p`, `P.m`,
     `Assumptions.radical n`), plus composite additive-multiplicative OPN bounds combining
     `HasLogBound`, `scale_split`, and `IntervalDyadicReal`.
-/

public section

namespace Strategy.Proofs.LogScale

open Real

/-! ## Part 1 — Pure-Mathlib `LogScale` Micro-Library -/

/-! ### Exponent-comparison tactics `scale_arith` and `scale_split` -/

/-- `scale_arith` (optionally taking a scale-inequality term `h : P` or `using [h₁, …]`) proves a
linear inequality between logarithmic exponents by reducing Boolean `if`s, unfolding `max`/`min`,
splitting conditionals, and closing all branches with `linarith` (which automatically splits
conjunctions in hypotheses). -/
syntax "scale_arith" (ppSpace term)? : tactic

/-- `scale_arith using [h₁, …]` adds each listed inequality term to the local context before
running `scale_arith`. -/
syntax "scale_arith" ppSpace "using" ppSpace "[" term,* "]" : tactic

macro_rules
  | `(tactic| scale_arith) => `(tactic| (
      try simp only [Bool.false_eq_true, ↓reduceIte, max_def, min_def,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      try split_ifs
      all_goals linarith))
  | `(tactic| scale_arith $h) => `(tactic| (
      have := $h
      scale_arith))
  | `(tactic| scale_arith using [$hs,*]) => `(tactic| (
      ($[have := $hs];*);
      scale_arith))

/-- `scale_split` (optionally taking a scale-inequality term `h : P` or `using [h₁, …]`) proves a
linear inequality between exponents containing nested `max` and `min`. It first pushes sums,
differences, and negations inside `max`/`min` and splits `max a b < c`, `max a b ≤ c`,
`c < min a b`, and `c ≤ min a b` into independent subgoals before falling back to
`split_ifs` + `linarith`, avoiding exponential case splits on deeply nested sums. -/
syntax "scale_split" (ppSpace term)? : tactic

/-- `scale_split using [h₁, …]` adds each listed inequality term to the local context before
running `scale_split`. -/
syntax "scale_split" ppSpace "using" ppSpace "[" term,* "]" : tactic

macro_rules
  | `(tactic| scale_split) => `(tactic| (
      try simp only [Bool.false_eq_true, ↓reduceIte,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      try simp only [← max_add_add_right, ← max_add_add_left,
        ← min_add_add_right, ← min_add_add_left,
        ← max_sub_sub_right, ← min_sub_sub_right,
        ← min_neg_neg, ← max_neg_neg,
        max_lt_iff, max_le_iff, lt_min_iff, le_min_iff]
      repeat' apply And.intro
      all_goals try simp only [max_def, min_def]
      all_goals try split_ifs
      all_goals linarith))
  | `(tactic| scale_split $h) => `(tactic| (
      have := $h
      scale_split))
  | `(tactic| scale_split using [$hs,*]) => `(tactic| (
      ($[have := $hs];*);
      scale_split))

/-! ### Core `HasLogBound` class, abbreviations, and lemmas -/

/-- A bound on the size of a real number `F` on a logarithmic scale:
- when `u = true` (`HasLogUpper`), `|F| ≤ Real.exp l`;
- when `u = false` (`HasLogLower`), `Real.exp l ≤ F`.

All combinator instances are declared as `scoped instance` inside `Strategy.Proofs.LogScale`
(`IMP-06`), so they are activated locally via `open scoped Strategy.Proofs.LogScale`. -/
class HasLogBound (u : Bool) (F : ℝ) (l : outParam ℝ) : Prop where
  /-- Upper bound `|F| ≤ Real.exp l` if `u = true`, lower bound `Real.exp l ≤ F` if `u = false`. -/
  out : if u then |F| ≤ Real.exp l else Real.exp l ≤ F

/-- Upper logarithmic bound: `|F| ≤ Real.exp l`. -/
abbrev HasLogUpper : ℝ → outParam ℝ → Prop := HasLogBound true

/-- Lower logarithmic bound: `Real.exp l ≤ F`. -/
abbrev HasLogLower : ℝ → outParam ℝ → Prop := HasLogBound false

section Core

variable {F G H l l' c r : ℝ} {A B : ℕ} {u : Bool}

/-- `l` is an upper log-exponent of `F` iff `|F| ≤ Real.exp l`. -/
lemma hasLogUpper_iff : HasLogUpper F l ↔ |F| ≤ Real.exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `l` is a lower log-exponent of `F` iff `Real.exp l ≤ F`. -/
lemma hasLogLower_iff : HasLogLower F l ↔ Real.exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Any real number with a lower log-exponent is strictly positive. -/
lemma HasLogBound.pos [HasLogLower F l] : 0 < F :=
  (Real.exp_pos l).trans_le (hasLogLower_iff.1 inferInstance)

/-- An upper log-exponent bounds `F` directly without a sign hypothesis. -/
lemma HasLogBound.le_exp [h : HasLogUpper F l] : F ≤ Real.exp l :=
  le_of_abs_le (hasLogUpper_iff.1 h)

/-- If `F ∈ [G, H]` with `exp l ≤ G` and `|H| ≤ exp l'`, then `F` inherits any weakened exponent
`c` (with `l' ≤ c` when `u = true`, or `c ≤ l` when `u = false`). -/
lemma HasLogBound.of_mem_Icc (G H : ℝ) [HasLogLower G l] [HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound u F c := by
  obtain ⟨hG, hH⟩ := h_mem
  have h_lower : Real.exp l ≤ F := (hasLogLower_iff.1 inferInstance).trans hG
  have h_upper : F ≤ Real.exp l' := hH.trans HasLogBound.le_exp
  cases u
  · exact hasLogLower_iff.2 ((Real.exp_le_exp.2 h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((Real.exp_pos l).trans_le h_lower)
    exact hasLogUpper_iff.2 (h_abs.trans_le (h_upper.trans (Real.exp_le_exp.2 h_exp)))

/-- Weakens a pair of lower/upper exponents of `F` to a single exponent `c`. -/
lemma HasLogBound.of_lower_of_upper [HasLogLower F l] [HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound u F c :=
  HasLogBound.of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp

/-- Any positive real `F` has exact log-exponent `Real.log F` in both directions. -/
lemma hasLogBound_log (hF : 0 < F) : HasLogBound u F (Real.log F) := by
  cases u
  · exact hasLogLower_iff.2 (Real.exp_log hF).le
  · exact hasLogUpper_iff.2 (by rw [abs_of_pos hF, Real.exp_log hF])

/-- If `|G| ≤ F` and `|F| ≤ exp l`, then `|G| ≤ exp l`. -/
lemma hasLogUpper_of_abs_le [HasLogUpper F l] (hGF : |G| ≤ F) : HasLogUpper G l :=
  hasLogUpper_iff.2 (hGF.trans HasLogBound.le_exp)

/-- If `0 ≤ G ≤ F` and `|F| ≤ exp l`, then `|G| ≤ exp l`. -/
lemma hasLogUpper_of_le_of_nonneg [HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    HasLogUpper G l :=
  hasLogUpper_of_abs_le ((abs_of_nonneg hG).trans_le hGF)

/-- If `B ≤ A` in `ℕ` and `HasLogUpper (A : ℝ) l`, then `HasLogUpper (B : ℝ) l`. -/
lemma hasLogUpper_of_le [HasLogUpper (A : ℝ) l] (hBA : B ≤ A) : HasLogUpper (B : ℝ) l :=
  hasLogUpper_of_le_of_nonneg (Nat.cast_le.2 hBA) B.cast_nonneg

/-- If `G ≤ F` and `HasLogLower G l'`, then `HasLogLower F l'`. -/
lemma hasLogLower_of_le [HasLogLower G l'] (hGF : G ≤ F) : HasLogLower F l' :=
  hasLogLower_iff.2 ((hasLogLower_iff.1 inferInstance).trans hGF)

/-- Weakening an upper log-exponent (`l ≤ c`). -/
lemma hasLogUpper_weaken [HasLogUpper F l] (h : l ≤ c) : HasLogUpper F c :=
  hasLogUpper_iff.2 ((hasLogUpper_iff.1 inferInstance).trans (Real.exp_le_exp.2 h))

/-- Weakening a lower log-exponent (`c ≤ l`). -/
lemma hasLogLower_weaken [HasLogLower F l] (h : c ≤ l) : HasLogLower F c :=
  hasLogLower_iff.2 ((Real.exp_le_exp.2 h).trans (hasLogLower_iff.1 inferInstance))

/-- Real-power rule for any nonnegative exponent `r ≥ 0`. -/
lemma hasLogBound_rpow [HasLogBound u F l] (hr : 0 ≤ r) : HasLogBound u (F ^ r) (r * l) := by
  cases u
  · refine hasLogLower_iff.2 ?_
    rw [mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos l).le (hasLogLower_iff.1 inferInstance) hr
  · refine hasLogUpper_iff.2 ?_
    rw [mul_comm, Real.exp_mul]
    exact (Real.abs_rpow_le_abs_rpow F r).trans
      (Real.rpow_le_rpow (abs_nonneg F) (hasLogUpper_iff.1 inferInstance) hr)

/-- Extracting an upper log-exponent for `F ≥ 0` from an upper log-exponent of `F ^ k` (`k > 0`). -/
lemma hasLogUpper_of_pow_le {k : ℕ} (hk : 0 < k) (hF : 0 ≤ F) [HasLogUpper (F ^ k) l] :
    HasLogUpper F (l / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : F ^ k ≤ (Real.exp (l / k)) ^ k := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ l hk'.ne']
    exact HasLogBound.le_exp
  have h2 : F ≤ Real.exp (l / k) :=
    le_of_pow_le_pow_left₀ hk.ne' (Real.exp_pos _).le h1
  exact hasLogUpper_iff.2 (by rw [abs_of_nonneg hF]; exact h2)

/-- Extracting a lower log-exponent for `F ≥ 0` from a lower log-exponent of `F ^ k` (`k > 0`). -/
lemma hasLogLower_of_pow_le {k : ℕ} (hk : 0 < k) (hF : 0 ≤ F) [HasLogLower (F ^ k) l] :
    HasLogLower F (l / k) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1 : (Real.exp (l / k)) ^ k ≤ F ^ k := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ l hk'.ne']
    exact hasLogLower_iff.1 inferInstance
  exact hasLogLower_iff.2 (le_of_pow_le_pow_left₀ hk.ne' hF h1)

end Core

/-! ### Scoped combinator instances (ZERO global instances, `IMP-06`) -/

section ScopedInstances

variable {F G l l' c r lr : ℝ} {A B : ℕ} {u : Bool}

/-- A nonzero natural number `A` lies between `exp 0 = 1` and `exp A`. -/
scoped instance (priority := low) instHasLogBoundNatCast [NeZero A] :
    HasLogBound u (A : ℝ) (if u then (A : ℝ) else 0) := by
  cases u
  · refine hasLogLower_iff.2 ?_
    simpa only [Bool.false_eq_true, ↓reduceIte, Real.exp_zero, Nat.one_le_cast] using
      NeZero.one_le (n := A)
  · refine hasLogUpper_iff.2 ?_
    have h_le : (A : ℝ) + 1 ≤ Real.exp A := Real.add_one_le_exp A
    rw [abs_of_nonneg A.cast_nonneg, ite_eq_left rfl]
    linarith

/-- A numeral `A ≥ 2` lies between `exp 0 = 1` and `exp A`. -/
scoped instance (priority := low) instHasLogBoundOfNat [A.AtLeastTwo] :
    HasLogBound u ofNat(A) (if u then ofNat(A) else 0) :=
  instHasLogBoundNatCast

/-- Exact log-exponent `0` for `1` in both directions. -/
scoped instance instHasLogBoundOne : HasLogBound u (1 : ℝ) 0 := by
  cases u
  · exact hasLogLower_iff.2 (by simp only [Real.exp_zero, le_refl])
  · exact hasLogUpper_iff.2 (by simp only [abs_one, Real.exp_zero, le_refl])

/-- Exact log-exponent `c` for `Real.exp c` in both directions. -/
scoped instance instHasLogBoundExp : HasLogBound u (Real.exp c) c := by
  cases u
  · exact hasLogLower_iff.2 le_rfl
  · exact hasLogUpper_iff.2 (by rw [abs_of_pos (Real.exp_pos c)])

/-- Natural-power combinator: `F ^ A` has log-exponent `A * l`. -/
scoped instance instHasLogBoundPow [HasLogBound u F l] :
    HasLogBound u (F ^ A) ((A : ℝ) * l) := by
  cases u
  · refine hasLogLower_iff.2 ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos l).le (hasLogLower_iff.1 inferInstance) A
  · refine hasLogUpper_iff.2 ?_
    rw [Real.exp_natCast_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (hasLogUpper_iff.1 inferInstance) A

/-- Square-root combinator: `√F` has log-exponent `l / 2`. -/
scoped instance instHasLogBoundSqrt [HasLogBound u F l] :
    HasLogBound u √F (l / 2) := by
  cases u
  · refine hasLogLower_iff.2 ?_
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (hasLogLower_iff.1 inferInstance)
  · refine hasLogUpper_iff.2 ?_
    rw [Real.exp_half, abs_of_nonneg (Real.sqrt_nonneg F)]
    exact Real.sqrt_le_sqrt HasLogBound.le_exp

/-- Product combinator: `F * G` has log-exponent `l + l'`. -/
scoped instance instHasLogBoundMul [HasLogBound u F l] [HasLogBound u G l'] :
    HasLogBound u (F * G) (l + l') := by
  cases u
  · have hF : Real.exp l ≤ F := hasLogLower_iff.1 inferInstance
    have hG : Real.exp l' ≤ G := hasLogLower_iff.1 inferInstance
    refine hasLogLower_iff.2 ?_
    rw [Real.exp_add]
    exact mul_le_mul hF hG (Real.exp_pos l').le ((Real.exp_pos l).le.trans hF)
  · have hF : |F| ≤ Real.exp l := hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ Real.exp l' := hasLogUpper_iff.1 inferInstance
    refine hasLogUpper_iff.2 ?_
    rw [Real.exp_add, abs_mul]
    exact mul_le_mul hF hG (abs_nonneg G) (Real.exp_pos l).le

/-- Sum combinator: `F + G` has lower exponent `max l l'` and upper exponent `max l l' + 1`. -/
scoped instance instHasLogBoundAdd [HasLogBound u F l] [HasLogBound u G l'] :
    HasLogBound u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hF : Real.exp l ≤ F := hasLogLower_iff.1 inferInstance
    have hG : Real.exp l' ≤ G := hasLogLower_iff.1 inferInstance
    refine hasLogLower_iff.2 ?_
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    calc
      Real.exp (max l l') = max (Real.exp l) (Real.exp l') := Real.exp_monotone.map_max
      _ ≤ Real.exp l + Real.exp l' :=
        max_le_add_of_nonneg (Real.exp_pos l).le (Real.exp_pos l').le
      _ ≤ F + G := add_le_add hF hG
  · have hF : |F| ≤ Real.exp l := hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ Real.exp l' := hasLogUpper_iff.1 inferInstance
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    refine hasLogUpper_iff.2 ?_
    simp only [↓reduceIte]
    calc
      |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ Real.exp (max l l') + Real.exp (max l l') :=
        add_le_add (hF.trans (Real.exp_le_exp.2 (le_max_left l l')))
          (hG.trans (Real.exp_le_exp.2 (le_max_right l l')))
      _ = Real.exp (max l l') * 2 := (mul_two _).symm
      _ ≤ Real.exp (max l l') * Real.exp 1 :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (max l l' + 1) := (Real.exp_add (max l l') 1).symm

/-- Reciprocal upper bound: a lower exponent `l` of `F` gives upper exponent `-l` of `F⁻¹`. -/
scoped instance instHasLogUpperInv [HasLogLower F l] : HasLogUpper F⁻¹ (-l) := by
  refine hasLogUpper_iff.2 ?_
  rw [abs_of_pos (inv_pos.2 (HasLogBound.pos (F := F) (l := l))), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos l) (hasLogLower_iff.1 inferInstance)

/-- Reciprocal lower bound: an upper exponent `l` of a positive `F` gives lower exponent `-l`
of `F⁻¹`. -/
scoped instance instHasLogLowerInv [HasLogUpper F l] [HasLogLower F l'] : HasLogLower F⁻¹ (-l) := by
  refine hasLogLower_iff.2 ?_
  rw [Real.exp_neg]
  exact inv_anti₀ (HasLogBound.pos (F := F) (l := l')) (HasLogBound.le_exp (F := F) (l := l))

/-- Division combinator: `F / G` combines an exponent of `F` with one of `G⁻¹`. -/
scoped instance instHasLogBoundDiv [HasLogBound u F l] [HasLogBound u G⁻¹ l'] :
    HasLogBound u (F / G) (l + l') := by
  rw [div_eq_mul_inv]
  exact instHasLogBoundMul

/-- Cast of a natural product `↑(A * B)` inherits the exponent of `(A : ℝ) * (B : ℝ)`. -/
scoped instance instHasLogBoundNatCastMul [HasLogBound u ((A : ℝ) * (B : ℝ)) l] :
    HasLogBound u ((A * B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_mul] using (inferInstance : HasLogBound u ((A : ℝ) * (B : ℝ)) l)

/-- Cast of a natural sum `↑(A + B)` inherits the exponent of `(A : ℝ) + (B : ℝ)`. -/
scoped instance instHasLogBoundNatCastAdd [HasLogBound u ((A : ℝ) + (B : ℝ)) l] :
    HasLogBound u ((A + B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_add] using (inferInstance : HasLogBound u ((A : ℝ) + (B : ℝ)) l)

/-- Cast of a natural power `↑(A ^ B)` inherits the exponent of `(A : ℝ) ^ B`. -/
scoped instance instHasLogBoundNatCastPow [HasLogBound u ((A : ℝ) ^ B) l] :
    HasLogBound u ((A ^ B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_pow] using (inferInstance : HasLogBound u ((A : ℝ) ^ B) l)

/-- Absolute value preserves upper log-exponents. -/
scoped instance instHasLogUpperAbs [HasLogUpper F l] : HasLogUpper |F| l :=
  hasLogUpper_iff.2 (by rw [abs_abs]; exact hasLogUpper_iff.1 inferInstance)

/-- Difference combinator: `F - G` has upper exponent `max l l' + 1`. -/
scoped instance instHasLogUpperSub [HasLogUpper F l] [HasLogUpper G l'] :
    HasLogUpper (F - G) (max l l' + 1) := by
  have h : HasLogUpper (|F| + |G|) (max l l' + 1) := by
    have : HasLogUpper |F| l := instHasLogUpperAbs
    have : HasLogUpper |G| l' := instHasLogUpperAbs
    simpa only [↓reduceIte] using (instHasLogBoundAdd (u := true) (F := |F|) (G := |G|))
  exact hasLogUpper_of_abs_le (F := |F| + |G|) (abs_sub F G)

/-- Real-power combinator for any positive real exponent `r` witnessed by `HasLogLower r lr`. -/
scoped instance instHasLogBoundRpow [HasLogBound u F l] [HasLogLower r lr] :
    HasLogBound u (F ^ r) (r * l) :=
  hasLogBound_rpow (HasLogBound.pos (F := r) (l := lr)).le

end ScopedInstances

/-! ### Comparing two quantities by their log-exponents -/

section Comparisons

variable {F G l l' : ℝ} {A B : ℕ}

/-- If `|F| ≤ exp l`, `exp l' ≤ G`, and `l < l'`, then `F < G`. -/
theorem lt_of_hasLogBound [HasLogUpper F l] [HasLogLower G l']
    (h_exp : l < l' := by scale_arith) : F < G :=
  calc
    F ≤ Real.exp l := HasLogBound.le_exp
    _ < Real.exp l' := Real.exp_lt_exp.2 h_exp
    _ ≤ G := hasLogLower_iff.1 inferInstance

/-- If `|F| ≤ exp l`, `exp l' ≤ G`, and `l ≤ l'`, then `F ≤ G`. -/
theorem le_of_hasLogBound [HasLogUpper F l] [HasLogLower G l']
    (h_exp : l ≤ l' := by scale_arith) : F ≤ G :=
  calc
    F ≤ Real.exp l := HasLogBound.le_exp
    _ ≤ Real.exp l' := Real.exp_le_exp.2 h_exp
    _ ≤ G := hasLogLower_iff.1 inferInstance

/-- Natural-number strict comparison via log-exponents. -/
theorem nat_lt_of_hasLogBound [HasLogUpper (A : ℝ) l] [HasLogLower (B : ℝ) l']
    (h_exp : l < l' := by scale_arith) : A < B :=
  Nat.cast_lt.1 (lt_of_hasLogBound h_exp)

/-- Natural-number non-strict comparison via log-exponents. -/
theorem nat_le_of_hasLogBound [HasLogUpper (A : ℝ) l] [HasLogLower (B : ℝ) l']
    (h_exp : l ≤ l' := by scale_arith) : A ≤ B :=
  Nat.cast_le.1 (le_of_hasLogBound h_exp)

end Comparisons

/-! ## Part 2 — Certified `IntervalDyadicReal` Numerical Bounds for OPN Proofs -/

section DyadicCertifiedBounds

/-- Certified enclosure of `Real.log 2` to 8 decimal places (pure kernel `dyadic_interval`). -/
theorem log_two_mem_Ioo : Real.log 2 ∈ Set.Ioo (0.69314718 : ℝ) 0.69314719 := by
  dyadic_interval [prec := 35]

/-- Certified enclosure of `Real.log 3` to 8 decimal places. -/
theorem log_three_mem_Ioo : Real.log 3 ∈ Set.Ioo (1.09861228 : ℝ) 1.09861229 := by
  dyadic_interval [prec := 35]

/-- Certified enclosure of `Real.log 5` to 8 decimal places. -/
theorem log_five_mem_Ioo : Real.log 5 ∈ Set.Ioo (1.60943791 : ℝ) 1.60943792 := by
  dyadic_interval [prec := 35]

/-- Certified enclosure of `Real.log 10` to 8 decimal places (Ochem–Rao scale conversion). -/
theorem log_ten_mem_Ioo : Real.log 10 ∈ Set.Ioo (2.30258509 : ℝ) 2.30258510 := by
  dyadic_interval [prec := 35]

/-- Certified enclosure of `Real.exp 1` to 8 decimal places. -/
theorem exp_one_mem_Ioo : Real.exp 1 ∈ Set.Ioo (2.71828182 : ℝ) 2.71828183 := by
  dyadic_interval [prec := 35]

/-- Certified enclosure of `√31` to 6 decimal places. -/
theorem sqrt_31_mem_Ioo : √(31 : ℝ) ∈ Set.Ioo (5.567764 : ℝ) 5.567765 := by
  dyadic_interval [prec := 25]

/-- Certified log-sqrt analytic bound `log (31 / 25) < 1 / √31 + (29 / 25) / 31`. -/
theorem log_31_div_25_lt_inv_sqrt_31_add :
    Real.log (31 / 25 : ℝ) < 1 / √31 + (29 / 25 : ℝ) / 31 := by
  dyadic_interval [prec := 25]

/-- Certified Euler-product log estimate for odd primes `≥ 5`:
the first six odd primes `5, 7, 11, 13, 17, 19` cannot reach abundancy `2`
(`∑_{q ∈ {5,7,11,13,17,19}} log(q / (q - 1)) < log 2`). -/
theorem euler_product_log_six_primes_lt_log_two :
    Real.log (5 / 4 : ℝ) + Real.log (7 / 6 : ℝ) + Real.log (11 / 10 : ℝ) +
      Real.log (13 / 12 : ℝ) + Real.log (17 / 16 : ℝ) + Real.log (19 / 18 : ℝ) < Real.log 2 := by
  dyadic_interval [prec := 25]

/-- Certified abundancy log defect after the primes `3` and `5`:
`log 2 - (log (3 / 2) + log (5 / 4)) = log (16 / 15) ∈ (0.064538, 0.064539)`. -/
theorem euler_product_log_three_five_defect :
    Real.log 2 - (Real.log (3 / 2 : ℝ) + Real.log (5 / 4 : ℝ)) ∈
      Set.Ioo (0.064538 : ℝ) 0.064539 := by
  dyadic_interval [prec := 30]

/-- Certified radical-exponent exponential margin at the Ochem–Rao threshold `10 ^ 1500`:
since `73 / 122 - 55 / 92 = 3 / 5612`, the factor `exp ((3 / 5612) * 1500 * log 10)` exceeds `6`. -/
theorem exp_radical_gap_1500_gt_six :
    (6 : ℝ) < Real.exp ((3 / 5612 : ℝ) * (1500 * Real.log 10)) := by
  dyadic_interval [prec := 25]

/-- Radical-exponent log-scale comparison (`55 / 92` vs `73 / 122`) combining `HasLogBound`,
`scale_arith`, and `IntervalDyadicReal`: for every `N ≥ 10 ^ 1500`,
`6 * exp ((55 / 92) * log N) < exp ((73 / 122) * log N)`. -/
theorem radical_exp_55_92_lt_73_122 {N : ℝ} (hN : (10 : ℝ) ^ 1500 ≤ N) :
    6 * Real.exp ((55 / 92 : ℝ) * Real.log N) < Real.exp ((73 / 122 : ℝ) * Real.log N) := by
  open scoped Strategy.Proofs.LogScale in
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 1500 := by positivity
  have hlogN : 1500 * Real.log 10 ≤ Real.log N := by
    have h := Real.log_le_log h10_pos hN
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog6 : Real.log 6 < (3 / 5612 : ℝ) * (1500 * Real.log 10) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).2 exp_radical_gap_1500_gt_six
  have : HasLogUpper (6 : ℝ) (Real.log 6) := hasLogBound_log (by norm_num)
  exact lt_of_hasLogBound (by scale_arith)

end DyadicCertifiedBounds

/-! ## Part 3 — Concrete OPN Demonstration Theorems (`OddPerfectParams`) -/

section OPNDemo

open Strategy Assumptions

/-- Every canonical odd perfect number parametrization has `0 < P.m`. -/
theorem opn_m_pos {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

/-- Every canonical odd perfect number parametrization satisfies `0 < n`. -/
theorem opn_pos {n : ℕ} (P : OddPerfectParams n) : 0 < n := by
  rw [P.hn_eq]
  exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (opn_m_pos P) 2)

/-- Unconditional structural bound for every `OddPerfectParams n`: `radical n ≤ P.p * P.m`. -/
theorem opn_radical_le_p_mul_m {n : ℕ} (P : OddPerfectParams n) :
    radical n ≤ P.p * P.m := by
  have hm_pos : 0 < P.m := opn_m_pos P
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hpm_pos : 0 < P.p * P.m := Nat.mul_pos hp_pos hm_pos
  have hsub : n.primeFactors ⊆ (P.p * P.m).primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    refine ⟨hq.1, ?_, hpm_pos.ne'⟩
    rw [P.hn_eq] at hq
    rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqm
    · exact dvd_mul_of_dvd_left (hq.1.dvd_of_dvd_pow hqp) P.m
    · exact dvd_mul_of_dvd_right (hq.1.dvd_of_dvd_pow hqm) P.p
  have hdvd : radical n ∣ radical (P.p * P.m) := by
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hself : radical (P.p * P.m) ∣ P.p * P.m := by
    unfold radical
    exact Nat.prod_primeFactors_dvd (P.p * P.m)
  exact Nat.le_of_dvd hpm_pos (hdvd.trans hself)

/-- Unconditional OPN log-scale upper bound on the square part `m`: `|m| ≤ exp (log n / 2)`. -/
theorem opn_hasLogUpper_m {n : ℕ} (P : OddPerfectParams n) :
    HasLogUpper (P.m : ℝ) (Real.log n / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (opn_pos P)
  have hpα_ge : 1 ≤ P.p ^ P.α := Nat.one_le_pow P.α P.p P.hp_prime.pos
  have hm2_le : P.m ^ 2 ≤ n := by
    conv_rhs => rw [P.hn_eq]
    exact Nat.le_mul_of_pos_left (P.m ^ 2) hpα_ge
  have : HasLogUpper (n : ℝ) (Real.log n) := hasLogBound_log hn_pos
  have : HasLogUpper ((P.m : ℝ) ^ 2) (Real.log n) := by
    have hcast : ((P.m : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hm2_le
    exact hasLogUpper_of_le_of_nonneg hcast (by positivity)
  simpa only [Nat.cast_ofNat] using
    (hasLogUpper_of_pow_le (k := 2) (by decide) P.m.cast_nonneg)

/-- Unconditional OPN log-scale upper bound on `radical n`: `|rad n| ≤ exp (log p + log m)`. -/
theorem opn_hasLogUpper_radical_pm {n : ℕ} (P : OddPerfectParams n) :
    HasLogUpper (radical n : ℝ) (Real.log P.p + Real.log P.m) := by
  open scoped Strategy.Proofs.LogScale in
  have : HasLogUpper (P.p : ℝ) (Real.log P.p) :=
    hasLogBound_log (Nat.cast_pos.2 P.hp_prime.pos)
  have : HasLogUpper (P.m : ℝ) (Real.log P.m) :=
    hasLogBound_log (Nat.cast_pos.2 (opn_m_pos P))
  exact hasLogUpper_of_le (opn_radical_le_p_mul_m P)

/-- Unconditional exact log-scale representation of `n = p ^ α * m ^ 2`. -/
theorem opn_hasLogBound_n {n : ℕ} (P : OddPerfectParams n) {u : Bool} :
    HasLogBound u (n : ℝ) ((P.α : ℝ) * Real.log P.p + 2 * Real.log P.m) := by
  open scoped Strategy.Proofs.LogScale in
  have : HasLogBound u (P.p : ℝ) (Real.log P.p) :=
    hasLogBound_log (Nat.cast_pos.2 P.hp_prime.pos)
  have : HasLogBound u (P.m : ℝ) (Real.log P.m) :=
    hasLogBound_log (Nat.cast_pos.2 (opn_m_pos P))
  have hcast : (n : ℝ) = (P.p : ℝ) ^ P.α * (P.m : ℝ) ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    push_cast
    rfl
  rw [hcast]
  simpa only [Nat.cast_ofNat] using
    (inferInstance : HasLogBound u ((P.p : ℝ) ^ P.α * (P.m : ℝ) ^ 2)
      ((P.α : ℝ) * Real.log P.p + ((2 : ℕ) : ℝ) * Real.log P.m))

/-- **Concrete OPN Demonstration 1 (Unconditional structure + `IntervalDyadicReal` + `scale_split`)**:
For every `OddPerfectParams n` with `10 ≤ P.m` (unconditionally satisfied since `m ≥ 984555`),
combining the `HasLogBound` combinators, `scale_split`, and the certified `log 5` / `log 10`
enclosures immediately yields `rad(n) + √n + m < n`. -/
theorem opn_logScale_radical_add_sqrt_add_m_lt_n {n : ℕ} (P : OddPerfectParams n)
    (hm10 : 10 ≤ P.m) :
    (radical n : ℝ) + √(n : ℝ) + (P.m : ℝ) < (n : ℝ) := by
  open scoped Strategy.Proofs.LogScale in
  have hp5 : 5 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h4 := P.hp4
    omega
  have hα1 : (1 : ℝ) ≤ (P.α : ℝ) := by
    have h4 := P.hα4
    exact_mod_cast (show 1 ≤ P.α by omega)
  have hlogp : Real.log 5 ≤ Real.log P.p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp5)
  have hlogm : Real.log 10 ≤ Real.log P.m :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hm10)
  have hα_mul : Real.log P.p ≤ (P.α : ℝ) * Real.log P.p :=
    le_mul_of_one_le_left (by linarith [log_five_mem_Ioo.1]) hα1
  have hScales : (1.60943791 : ℝ) < Real.log 5 ∧ (2.30258509 : ℝ) < Real.log 10 :=
    ⟨log_five_mem_Ioo.1, log_ten_mem_Ioo.1⟩
  have : HasLogUpper (radical n : ℝ) (Real.log P.p + Real.log P.m) :=
    opn_hasLogUpper_radical_pm P
  have : HasLogBound true (n : ℝ) ((P.α : ℝ) * Real.log P.p + 2 * Real.log P.m) :=
    opn_hasLogBound_n P
  have : HasLogBound false (n : ℝ) ((P.α : ℝ) * Real.log P.p + 2 * Real.log P.m) :=
    opn_hasLogBound_n P
  have : HasLogUpper (P.m : ℝ) (Real.log P.m) :=
    hasLogBound_log (Nat.cast_pos.2 (opn_m_pos P))
  exact lt_of_hasLogBound (by scale_split hScales)

/-- **Concrete OPN Demonstration 2 (Ochem–Rao `10^1500` + Acquaah–Konyagin + `55/92` radical regime)**:
For every `OddPerfectParams n` with `10 ^ 1500 ≤ n`, `p ^ 3 ≤ 3 * n`, and `rad(n) ^ 92 ≤ n ^ 55`,
a 4-term additive-multiplicative OPN quantity is bounded strictly below `n ^ (3 / 5)` in one
`lt_of_hasLogBound` + `scale_split` step using certified `IntervalDyadicReal` bounds on `log 3`
and `log 10`. -/
theorem opn_logScale_composite_three_fifths_bound {n : ℕ} (P : OddPerfectParams n)
    (hN : (10 : ℝ) ^ 1500 ≤ (n : ℝ))
    (hAK : P.p ^ 3 ≤ 3 * n)
    (hRad : (radical n) ^ 92 ≤ n ^ 55) :
    (radical n : ℝ) + (P.p : ℝ) * √(P.m : ℝ) + (P.m : ℝ) + 2 * (P.p : ℝ) <
      (n : ℝ) ^ (3 / 5 : ℝ) := by
  open scoped Strategy.Proofs.LogScale in
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (opn_pos P)
  have hlogN : 1500 * Real.log 10 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 1500) hN
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have : HasLogBound true (n : ℝ) (Real.log n) := hasLogBound_log hn_pos
  have : HasLogBound false (n : ℝ) (Real.log n) := hasLogBound_log hn_pos
  have : HasLogUpper (P.m : ℝ) (Real.log n / 2) := opn_hasLogUpper_m P
  have : HasLogUpper (P.p : ℝ) ((Real.log 3 + Real.log n) / 3) := by
    have : HasLogUpper (3 : ℝ) (Real.log 3) := hasLogBound_log (by norm_num)
    have : HasLogUpper ((P.p : ℝ) ^ 3) (Real.log 3 + Real.log n) := by
      have hcast : (P.p : ℝ) ^ 3 ≤ (3 : ℝ) * (n : ℝ) := by exact_mod_cast hAK
      exact hasLogUpper_of_le_of_nonneg hcast (by positivity)
    simpa only [Nat.cast_ofNat] using
      (hasLogUpper_of_pow_le (k := 3) (by decide) P.p.cast_nonneg)
  have : HasLogUpper (radical n : ℝ) ((55 : ℝ) * Real.log n / 92) := by
    have : HasLogUpper ((radical n : ℝ) ^ 92) ((55 : ℝ) * Real.log n) := by
      have hcast : (radical n : ℝ) ^ 92 ≤ (n : ℝ) ^ 55 := by exact_mod_cast hRad
      simpa only [Nat.cast_ofNat] using
        (hasLogUpper_of_le_of_nonneg (F := (n : ℝ) ^ 55) hcast (by positivity))
    simpa only [Nat.cast_ofNat] using
      (hasLogUpper_of_pow_le (k := 92) (by decide) (radical n).cast_nonneg)
  exact lt_of_hasLogBound (by
    scale_split using [hlogN, log_three_mem_Ioo.2, log_ten_mem_Ioo.1])

/-- **Concrete OPN Demonstration 3 (Ochem–Rao updated `10^2200` + `55/92` vs Taylor `73/122`)**:
At the updated Ochem–Rao scale `10 ^ 2200 ≤ n`, the world-record `55 / 92` radical exponent and
Acquaah–Konyagin bound dominate the entire 3-term composite sum `rad(n) + p * √m + m` strictly
below Taylor's `n ^ (73 / 122)` exponent, dispatched automatically by `HasLogBound` + `scale_split`
+ certified `IntervalDyadicReal` bounds. -/
theorem opn_logScale_composite_taylor_beat {n : ℕ} (P : OddPerfectParams n)
    (hN : (10 : ℝ) ^ 2200 ≤ (n : ℝ))
    (hAK : P.p ^ 3 ≤ 3 * n)
    (hRad : (radical n) ^ 92 ≤ n ^ 55) :
    (radical n : ℝ) + (P.p : ℝ) * √(P.m : ℝ) + (P.m : ℝ) <
      (n : ℝ) ^ (73 / 122 : ℝ) := by
  open scoped Strategy.Proofs.LogScale in
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (opn_pos P)
  have hlogN : 2200 * Real.log 10 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 2200) hN
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have : HasLogBound true (n : ℝ) (Real.log n) := hasLogBound_log hn_pos
  have : HasLogBound false (n : ℝ) (Real.log n) := hasLogBound_log hn_pos
  have : HasLogUpper (P.m : ℝ) (Real.log n / 2) := opn_hasLogUpper_m P
  have : HasLogUpper (P.p : ℝ) ((Real.log 3 + Real.log n) / 3) := by
    have : HasLogUpper (3 : ℝ) (Real.log 3) := hasLogBound_log (by norm_num)
    have : HasLogUpper ((P.p : ℝ) ^ 3) (Real.log 3 + Real.log n) := by
      have hcast : (P.p : ℝ) ^ 3 ≤ (3 : ℝ) * (n : ℝ) := by exact_mod_cast hAK
      exact hasLogUpper_of_le_of_nonneg hcast (by positivity)
    simpa only [Nat.cast_ofNat] using
      (hasLogUpper_of_pow_le (k := 3) (by decide) P.p.cast_nonneg)
  have : HasLogUpper (radical n : ℝ) ((55 : ℝ) * Real.log n / 92) := by
    have : HasLogUpper ((radical n : ℝ) ^ 92) ((55 : ℝ) * Real.log n) := by
      have hcast : (radical n : ℝ) ^ 92 ≤ (n : ℝ) ^ 55 := by exact_mod_cast hRad
      simpa only [Nat.cast_ofNat] using
        (hasLogUpper_of_le_of_nonneg (F := (n : ℝ) ^ 55) hcast (by positivity))
    simpa only [Nat.cast_ofNat] using
      (hasLogUpper_of_pow_le (k := 92) (by decide) (radical n).cast_nonneg)
  exact lt_of_hasLogBound (by
    scale_split using [hlogN, log_three_mem_Ioo.2, log_ten_mem_Ioo.1])

end OPNDemo

end Strategy.Proofs.LogScale
