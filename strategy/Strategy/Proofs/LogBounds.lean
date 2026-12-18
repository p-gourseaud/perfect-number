module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm

/-!
# Calcul d'ordres de grandeur logarithmiques (`HasLogBound`)

Micro-bibliothèque générique d'inégalités sur échelle logarithmique adaptée du noyau pur Mathlib
de `New/Reduction/Data/Magnitudes.lean` du dépôt `external/riemann-hypothesis`
(commit `406bf42fd1aa`, sous licence **Apache License 2.0**).

## Principe

La classe `HasLogBound u F l` encode :
- pour `u = true` (`HasLogUpper F l`) : `|F| ≤ Real.exp l` ;
- pour `u = false` (`HasLogLower F l`) : `Real.exp l ≤ F`.

Les instances sont déclarées **`scoped`** dans `namespace Strategy.Proofs.LogBounds` afin de
garantir **zéro instance globale conflictuelle** (règle `IMP-06`). Pour les activer dans un
module aval, écrire `open scoped Strategy.Proofs.LogBounds`.

Les macros tactiques `log_scale_arith` et `log_scale_split` décident les comparaisons linéaires
d'exposants en présence de `if true`/`if false`, `max` et `min`, tout en contournant le piège
de `grind` sur grands numéraux réels en Lean `v4.37.0`.

## Attribution

Adapté de `external/riemann-hypothesis` (`src/New/Reduction/Data/Magnitudes.lean`,
commit `406bf42fd1aa`), distribué sous licence Apache-2.0.
-/

@[expose] public section

namespace Strategy.Proofs.LogBounds

open Real

/-- Borne sur l'ordre de grandeur d'un réel `F` en échelle logarithmique :
- si `u = true` (`HasLogUpper`), `|F| ≤ Real.exp l` ;
- si `u = false` (`HasLogLower`), `Real.exp l ≤ F`. -/
class HasLogBound (u : Bool) (F : ℝ) (l : outParam ℝ) : Prop where
  /-- Majoration `|F| ≤ Real.exp l` si `u = true`, minoration `Real.exp l ≤ F` si `u = false`. -/
  out : if u then |F| ≤ Real.exp l else Real.exp l ≤ F

/-- Majoration logarithmique `|F| ≤ Real.exp l`. -/
abbrev HasLogUpper (F : ℝ) (l : outParam ℝ) : Prop := HasLogBound true F l

/-- Minoration logarithmique `Real.exp l ≤ F`. -/
abbrev HasLogLower (F : ℝ) (l : outParam ℝ) : Prop := HasLogBound false F l

/-- Caractérisation de `HasLogUpper`. -/
lemma hasLogUpper_iff {F l : ℝ} : HasLogUpper F l ↔ |F| ≤ Real.exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Caractérisation de `HasLogLower`. -/
lemma hasLogLower_iff {F l : ℝ} : HasLogLower F l ↔ Real.exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Tout réel muni d'une borne logarithmique inférieure est strictement positif. -/
lemma HasLogBound.pos {F l : ℝ} [h : HasLogLower F l] : 0 < F :=
  (Real.exp_pos l).trans_le (hasLogLower_iff.mp h)

/-- Une borne logarithmique supérieure majore en particulier `F` lui-même. -/
lemma HasLogBound.le_exp {F l : ℝ} [h : HasLogUpper F l] : F ≤ Real.exp l :=
  le_of_abs_le (hasLogUpper_iff.mp h)

/-- `log_scale_arith` prouve une inégalité linéaire entre exposants logarithmiques en réduisant
`if true`/`if false`, en dépliant `max`/`min` via `split_ifs`, puis en concluant par `linarith`.
Alternative sûre à `grind` sur `ℝ` avec grands numéraux en Lean `v4.37.0`. -/
syntax "log_scale_arith" : tactic

macro_rules
  | `(tactic| log_scale_arith) => `(tactic| (
      try simp only [Bool.false_eq_true, ↓reduceIte, max_def, min_def, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat]
      try split_ifs
      all_goals linarith))

/-- `log_scale_split` évite l'explosion exponentielle des `max`/`min` imbriqués en distribuant
d'abord les additions dans `max`/`min` et en scindant `max_le_iff`/`max_lt_iff`/`le_min_iff`/
`lt_min_iff` avant d'appeler `split_ifs` et `linarith`. -/
syntax "log_scale_split" : tactic

macro_rules
  | `(tactic| log_scale_split) => `(tactic| (
      try simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      try simp only [← max_add_add_right, ← max_add_add_left, ← min_add_add_right,
        ← min_add_add_left, max_lt_iff, max_le_iff, lt_min_iff, le_min_iff]
      repeat' apply And.intro
      all_goals try simp only [max_def, min_def]
      all_goals try split_ifs
      all_goals linarith))

/-! ### Règles de transfert et de composition -/

/-- Transfert d'encadrement : si `G ≤ F ≤ H` avec `exp l ≤ G` et `|H| ≤ exp l'`, alors `F` hérite
d'un exposant supérieur `c ≥ l'` ou inférieur `c ≤ l`. -/
lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [hG : HasLogLower G l] [hH : HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound u F c := by
  obtain ⟨hGF, hFH⟩ := h_mem
  have h_lower : Real.exp l ≤ F := (hasLogLower_iff.mp hG).trans hGF
  have h_upper : F ≤ Real.exp l' := hFH.trans HasLogBound.le_exp
  cases u
  · exact hasLogLower_iff.mpr ((Real.exp_le_exp.mpr h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((Real.exp_pos l).trans_le h_lower)
    exact hasLogUpper_iff.mpr (h_abs.trans_le (h_upper.trans (Real.exp_le_exp.mpr h_exp)))

/-- Affaiblissement d'exposants pour un même réel `F` disposant d'une borne inférieure et supérieure. -/
lemma HasLogBound.of_le_of_le {F l l' c : ℝ} {u : Bool}
    [HasLogLower F l] [HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound u F c :=
  HasLogBound.of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp

/-- Majoration logarithmique par domination en valeur absolue (`|G| ≤ F`). -/
lemma hasLogUpper_of_abs_le {F G l : ℝ} [HasLogUpper F l] (hGF : |G| ≤ F) : HasLogUpper G l :=
  hasLogUpper_iff.mpr (hGF.trans HasLogBound.le_exp)

/-- Majoration logarithmique par domination sur des réels positifs (`0 ≤ G ≤ F`). -/
lemma hasLogUpper_of_le_of_nonneg {F G l : ℝ} [HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    HasLogUpper G l :=
  hasLogUpper_of_abs_le ((abs_of_nonneg hG).trans_le hGF)

/-- Majoration logarithmique transmise par `B ≤ A` sur `ℕ`. -/
lemma hasLogUpper_of_le {A B : ℕ} {l : ℝ} [HasLogUpper (A : ℝ) l] (hBA : B ≤ A) :
    HasLogUpper (B : ℝ) l :=
  hasLogUpper_of_le_of_nonneg (Nat.cast_le.mpr hBA) (Nat.cast_nonneg B)

/-- Minoration logarithmique transmise par `G ≤ F`. -/
lemma hasLogLower_of_le {F G l' : ℝ} [hG : HasLogLower G l'] (hGF : G ≤ F) : HasLogLower F l' :=
  hasLogLower_iff.mpr ((hasLogLower_iff.mp hG).trans hGF)

/-- Affaiblissement simple d'une borne supérieure : `l ≤ l'` implique `HasLogUpper F l'`. -/
lemma hasLogUpper_of_exp_le {F l l' : ℝ} [h : HasLogUpper F l] (hl : l ≤ l') : HasLogUpper F l' :=
  hasLogUpper_iff.mpr ((hasLogUpper_iff.mp h).trans (Real.exp_le_exp.mpr hl))

/-- Affaiblissement simple d'une borne inférieure : `l' ≤ l` implique `HasLogLower F l'`. -/
lemma hasLogLower_of_exp_le {F l l' : ℝ} [h : HasLogLower F l] (hl : l' ≤ l) : HasLogLower F l' :=
  hasLogLower_iff.mpr ((Real.exp_le_exp.mpr hl).trans (hasLogLower_iff.mp h))

/-- L'exposant de `1` vaut `0` dans les deux directions. -/
scoped instance hasLogBound_one {u : Bool} : HasLogBound u (1 : ℝ) 0 :=
  ⟨by cases u <;> simp⟩

/-- L'exposant de `Real.exp c` vaut `c` dans les deux directions. -/
scoped instance hasLogBound_exp {u : Bool} {c : ℝ} : HasLogBound u (Real.exp c) c :=
  ⟨by cases u <;> simp⟩

/-- Tout réel strictement positif `F` admet `Real.log F` comme exposant exact dans les deux sens. -/
lemma hasLogBound_log {u : Bool} {F : ℝ} (hF : 0 < F) : HasLogBound u F (Real.log F) := by
  have h : HasLogBound u (Real.exp (Real.log F)) (Real.log F) := hasLogBound_exp
  rwa [Real.exp_log hF] at h

/-- Tout entier naturel non nul `A` vérifie `exp 0 ≤ A ≤ exp A`. -/
scoped instance (priority := low) hasLogBound_natCast {u : Bool} {A : ℕ} [NeZero A] :
    HasLogBound u (A : ℝ) (if u then (A : ℝ) else 0) := by
  cases u
  · refine hasLogLower_iff.mpr ?_
    simpa only [Bool.false_eq_true, ↓reduceIte, Real.exp_zero, Nat.one_le_cast] using
      NeZero.one_le (n := A)
  · refine hasLogUpper_iff.mpr ?_
    have h_le : (A : ℝ) + 1 ≤ Real.exp A := Real.add_one_le_exp (A : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg A)]
    simp only [↓reduceIte]
    linarith

/-- Tout littéral naturel `A ≥ 2` vérifie `exp 0 ≤ A ≤ exp A`. -/
scoped instance (priority := low) hasLogBound_ofNat {u : Bool} {A : ℕ} [A.AtLeastTwo] :
    HasLogBound u (ofNat(A) : ℝ) (if u then (ofNat(A) : ℝ) else 0) :=
  hasLogBound_natCast

/-- Exposant d'une puissance entière naturelle `F ^ A`. -/
scoped instance hasLogBound_pow {u : Bool} {F l : ℝ} {A : ℕ} [hF : HasLogBound u F l] :
    HasLogBound u (F ^ A) ((A : ℝ) * l) := by
  cases u
  · refine hasLogLower_iff.mpr ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos l).le (hasLogLower_iff.mp hF) A
  · refine hasLogUpper_iff.mpr ?_
    rw [Real.exp_natCast_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (hasLogUpper_iff.mp hF) A

/-- Exposant d'une racine carrée `√F`. -/
scoped instance hasLogBound_sqrt {u : Bool} {F l : ℝ} [hF : HasLogBound u F l] :
    HasLogBound u (√F) (l / 2) := by
  cases u
  · refine hasLogLower_iff.mpr ?_
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (hasLogLower_iff.mp hF)
  · refine hasLogUpper_iff.mpr ?_
    rw [Real.exp_half, abs_of_nonneg (Real.sqrt_nonneg F)]
    exact Real.sqrt_le_sqrt HasLogBound.le_exp

/-- Exposant d'une puissance réelle `F ^ r` pour `0 ≤ r` et `0 ≤ F` (ou `HasLogLower`). -/
lemma hasLogLower_rpow {F l r : ℝ} [hF : HasLogLower F l] (hr : 0 ≤ r) :
    HasLogLower (F ^ r) (r * l) := by
  refine hasLogLower_iff.mpr ?_
  rw [mul_comm r l, Real.exp_mul]
  exact Real.rpow_le_rpow (Real.exp_pos l).le (hasLogLower_iff.mp hF) hr

/-- Borne supérieure logarithmique d'une puissance réelle `F ^ r` pour `0 ≤ F` et `0 ≤ r`. -/
lemma hasLogUpper_rpow {F l r : ℝ} [HasLogUpper F l] (hF0 : 0 ≤ F) (hr : 0 ≤ r) :
    HasLogUpper (F ^ r) (r * l) := by
  refine hasLogUpper_iff.mpr ?_
  rw [abs_of_nonneg (Real.rpow_nonneg hF0 r), mul_comm r l, Real.exp_mul]
  exact Real.rpow_le_rpow hF0 HasLogBound.le_exp hr

/-- Exposant d'un produit `F * G`. -/
scoped instance hasLogBound_mul {u : Bool} {F G l l' : ℝ}
    [hF : HasLogBound u F l] [hG : HasLogBound u G l'] :
    HasLogBound u (F * G) (l + l') := by
  cases u
  · have hFl : Real.exp l ≤ F := hasLogLower_iff.mp hF
    have hGl : Real.exp l' ≤ G := hasLogLower_iff.mp hG
    refine hasLogLower_iff.mpr ?_
    rw [Real.exp_add]
    exact mul_le_mul hFl hGl (Real.exp_pos l').le ((Real.exp_pos l).le.trans hFl)
  · have hFu : |F| ≤ Real.exp l := hasLogUpper_iff.mp hF
    have hGu : |G| ≤ Real.exp l' := hasLogUpper_iff.mp hG
    refine hasLogUpper_iff.mpr ?_
    rw [Real.exp_add, abs_mul]
    exact mul_le_mul hFu hGu (abs_nonneg G) (Real.exp_pos l).le

/-- Exposant d'une somme `F + G` : `max l l'` en borne inférieure, `max l l' + 1` en borne
supérieure. -/
scoped instance hasLogBound_add {u : Bool} {F G l l' : ℝ}
    [hF : HasLogBound u F l] [hG : HasLogBound u G l'] :
    HasLogBound u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hFl : Real.exp l ≤ F := hasLogLower_iff.mp hF
    have hGl : Real.exp l' ≤ G := hasLogLower_iff.mp hG
    refine hasLogLower_iff.mpr ?_
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    calc Real.exp (max l l') = max (Real.exp l) (Real.exp l') := Real.exp_monotone.map_max
      _ ≤ Real.exp l + Real.exp l' := max_le_add_of_nonneg (Real.exp_pos l).le (Real.exp_pos l').le
      _ ≤ F + G := add_le_add hFl hGl
  · have hFu : |F| ≤ Real.exp l := hasLogUpper_iff.mp hF
    have hGu : |G| ≤ Real.exp l' := hasLogUpper_iff.mp hG
    refine hasLogUpper_iff.mpr ?_
    simp only [↓reduceIte]
    calc |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ Real.exp (max l l') + Real.exp (max l l') :=
        add_le_add (hFu.trans (Real.exp_le_exp.mpr (le_max_left l l')))
          (hGu.trans (Real.exp_le_exp.mpr (le_max_right l l')))
      _ = Real.exp (max l l') * 2 := (mul_two _).symm
      _ ≤ Real.exp (max l l') * Real.exp 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        exact mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
      _ = Real.exp (max l l' + 1) := (Real.exp_add (max l l') 1).symm

/-- Exposant supérieur de `F⁻¹` issu d'un exposant inférieur de `F`. -/
scoped instance hasLogUpper_inv {F l : ℝ} [hF : HasLogLower F l] : HasLogUpper F⁻¹ (-l) := by
  refine hasLogUpper_iff.mpr ?_
  rw [abs_of_pos (inv_pos.mpr (HasLogBound.pos (F := F) (l := l))), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos l) (hasLogLower_iff.mp hF)

/-- Exposant inférieur de `F⁻¹` issu d'un exposant supérieur de `F` (supposé positif via `l'`). -/
scoped instance hasLogLower_inv {F l l' : ℝ} [HasLogUpper F l] [HasLogLower F l'] :
    HasLogLower F⁻¹ (-l) := by
  refine hasLogLower_iff.mpr ?_
  rw [Real.exp_neg]
  exact inv_anti₀ (HasLogBound.pos (F := F) (l := l')) HasLogBound.le_exp

/-- Exposant d'un quotient `F / G`. -/
scoped instance hasLogBound_div {u : Bool} {F G l l' : ℝ}
    [HasLogBound u F l] [HasLogBound u G⁻¹ l'] :
    HasLogBound u (F / G) (l + l') := by
  rw [div_eq_mul_inv]
  exact hasLogBound_mul

/-- Compatibilité avec le cast `↑(A * B)` de `ℕ` vers `ℝ`. -/
scoped instance hasLogBound_natCast_mul {u : Bool} {A B : ℕ} {l : ℝ}
    [h : HasLogBound u ((A : ℝ) * (B : ℝ)) l] : HasLogBound u ((A * B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_mul] using h

/-- Compatibilité avec le cast `↑(A + B)` de `ℕ` vers `ℝ`. -/
scoped instance hasLogBound_natCast_add {u : Bool} {A B : ℕ} {l : ℝ}
    [h : HasLogBound u ((A : ℝ) + (B : ℝ)) l] : HasLogBound u ((A + B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_add] using h

/-- Compatibilité avec le cast `↑(A ^ B)` de `ℕ` vers `ℝ`. -/
scoped instance hasLogBound_natCast_pow {u : Bool} {A B : ℕ} {l : ℝ}
    [h : HasLogBound u ((A : ℝ) ^ B) l] : HasLogBound u ((A ^ B : ℕ) : ℝ) l := by
  simpa only [Nat.cast_pow] using h

/-- Borne supérieure de `|F|` héritée de `F`. -/
scoped instance hasLogUpper_abs {F l : ℝ} [hF : HasLogUpper F l] : HasLogUpper |F| l := by
  refine hasLogUpper_iff.mpr ?_
  simpa only [abs_abs] using hasLogUpper_iff.mp hF

/-- Borne supérieure d'une différence `F - G`. -/
scoped instance hasLogUpper_sub {F G l l' : ℝ} [HasLogUpper F l] [HasLogUpper G l'] :
    HasLogUpper (F - G) (max l l' + 1) := by
  have h : HasLogUpper (|F| + |G|) (max l l' + 1) := by
    simpa only [↓reduceIte] using (hasLogBound_add (u := true) (F := |F|) (G := |G|))
  exact hasLogUpper_of_abs_le (abs_sub F G)

/-! ### Lemmes de comparaison par exposants -/

/-- Si `|F| ≤ exp l`, `exp l' ≤ G` et `l < l'`, alors `F < G`. -/
lemma lt_of_hasLogBound {F G l l' : ℝ} [HasLogUpper F l] [hG : HasLogLower G l']
    (h_exp : l < l') : F < G :=
  calc F ≤ Real.exp l := HasLogBound.le_exp
    _ < Real.exp l' := Real.exp_lt_exp.mpr h_exp
    _ ≤ G := hasLogLower_iff.mp hG

/-- Si `|F| ≤ exp l`, `exp l' ≤ G` et `l ≤ l'`, alors `F ≤ G`. -/
lemma le_of_hasLogBound {F G l l' : ℝ} [HasLogUpper F l] [hG : HasLogLower G l']
    (h_exp : l ≤ l') : F ≤ G :=
  calc F ≤ Real.exp l := HasLogBound.le_exp
    _ ≤ Real.exp l' := Real.exp_le_exp.mpr h_exp
    _ ≤ G := hasLogLower_iff.mp hG

/-- Version naturelle stricte : si `A ≤ exp l`, `exp l' ≤ B` et `l < l'`, alors `A < B`. -/
lemma nat_lt_of_hasLogBound {A B : ℕ} {l l' : ℝ} [HasLogUpper (A : ℝ) l] [HasLogLower (B : ℝ) l']
    (h_exp : l < l') : A < B :=
  Nat.cast_lt.mp (lt_of_hasLogBound h_exp)

/-- Version naturelle large : si `A ≤ exp l`, `exp l' ≤ B` et `l ≤ l'`, alors `A ≤ B`. -/
lemma nat_le_of_hasLogBound {A B : ℕ} {l l' : ℝ} [HasLogUpper (A : ℝ) l] [HasLogLower (B : ℝ) l']
    (h_exp : l ≤ l') : A ≤ B :=
  Nat.cast_le.mp (le_of_hasLogBound h_exp)

/-! ### Applications immédiates sur `OddPerfectParams` -/

/-- Exposant logarithmique exact de `(n : ℝ)` dans la décomposition canonique `n = p ^ α * m ^ 2`. -/
theorem oddPerfect_n_hasLogBound {n : ℕ} (P : OddPerfectParams n) (u : Bool) :
    HasLogBound u (n : ℝ) ((P.α : ℝ) * Real.log (P.p : ℝ) + 2 * Real.log (P.m : ℝ)) := by
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hm_pos : (0 : ℝ) < (P.m : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos)
  have : HasLogBound u (P.p : ℝ) (Real.log (P.p : ℝ)) := hasLogBound_log hp_pos
  have : HasLogBound u (P.m : ℝ) (Real.log (P.m : ℝ)) := hasLogBound_log hm_pos
  have h := (inferInstance :
    HasLogBound u (((P.p ^ P.α * P.m ^ 2 : ℕ) : ℝ))
      ((P.α : ℝ) * Real.log (P.p : ℝ) + ((2 : ℕ) : ℝ) * Real.log (P.m : ℝ)))
  rw [← P.hn_eq] at h
  simpa only [Nat.cast_ofNat] using h

/-- Exemple de preuve logarithmique automatique : si `1 < P.m`, alors `P.p ^ P.α < n` en comparant
leurs exposants via `nat_lt_of_hasLogBound` et `log_scale_arith`. -/
theorem oddPerfect_eulerPow_lt_n_of_one_lt_m {n : ℕ} (P : OddPerfectParams n) (hm : 1 < P.m) :
    P.p ^ P.α < n := by
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hlogm : 0 < Real.log (P.m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have : HasLogUpper (P.p : ℝ) (Real.log (P.p : ℝ)) := hasLogBound_log hp_pos
  have : HasLogLower (n : ℝ) ((P.α : ℝ) * Real.log (P.p : ℝ) + 2 * Real.log (P.m : ℝ)) :=
    oddPerfect_n_hasLogBound P false
  exact nat_lt_of_hasLogBound (by log_scale_arith)

end Strategy.Proofs.LogBounds
