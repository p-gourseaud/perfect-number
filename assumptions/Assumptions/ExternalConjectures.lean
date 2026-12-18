module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Assumptions.Helpers

/-!
# Hypothèses externes majeures (conjecture *abc*, RH et GRH)

Traduction en Lean 4 des conjectures majeures ayant fait l'objet de formalisations IA + Lean 4
en novembre–décembre 2026 (`litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`
et `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`).

> **Attention :** Ces énoncés sont exposés comme propositions/typeclasses (`Assume...`) afin
> d'éviter tout `axiom` global tant que la relecture humaine complète n'est pas achevée.
-/

public section

namespace Assumptions

/-- **Conjecture *abc* (forme standard sur `ℕ`)** :
pour tout `ε > 0`, il existe `K > 0` tel que pour tous `a, b, c > 0` avec `a + b = c` et
`gcd(a, b) = 1`, on ait `c < K * rad(a * b * c) ^ (1 + ε)`.
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`. -/
abbrev ABCConjectureStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeABCConjecture : Prop where
  out : ABCConjectureStmt

/-- **Conjecture *abc* effective** : version munie d'une fonction de constante explicite `K(ε)`.
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`. -/
abbrev EffectiveABCConjectureStmt (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K ε * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeEffectiveABC (K : ℝ → ℝ) : Prop where
  out : EffectiveABCConjectureStmt K

/-- **Hypothèse de Riemann (RH)** — Réutilise directement la définition officielle de Mathlib
(`RiemannHypothesis` dans `Mathlib.NumberTheory.LSeries.RiemannZeta`).
Cf. `litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`. -/
abbrev RiemannHypothesisStmt : Prop :=
  RiemannHypothesis

class AssumeRiemannHypothesis : Prop where
  out : RiemannHypothesisStmt

/-- **Hypothèse de Riemann Généralisée (GRH)** pour les fonctions `L` de Dirichlet :
tout zéro non trivial `s` dans la bande critique `0 < Re(s) < 1` vérifie `Re(s) = 1 / 2`.
Cf. `litterature/2026_Alpoge-Anthropic_Hypothese-Riemann-GRH-Lean4.md`. -/
abbrev GeneralizedRiemannHypothesisStmt : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

class AssumeGeneralizedRiemannHypothesis : Prop where
  out : GeneralizedRiemannHypothesisStmt

/-- **Conjecture *abc* explicite de Baker (1998 / 2004)** :
il existe une constante absolue `C > 0` telle que pour tout `ε > 0` et tout triplet copremier
`a + b = c` (`a, b > 0`),
`c < C * ε ^ (-(ω(a * b * c) : ℤ)) * rad(a * b * c) ^ (1 + ε)`.
Utile pour exploiter la dépendance explicite en `ε` et `ω` dans le couplage multi-composantes
(cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md`, audit sémantique humain en cours). -/
abbrev BakerExplicitABCStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)

class AssumeBakerExplicitABC : Prop where
  out : BakerExplicitABCStmt

/-- **Conjecture *abc* multi-termes (`NTermABC` / Browkin–Brzeziński / `SharpHigherABC`)** :
pour tout `k ≥ 3` et tout `ε > 0`, il existe `K k ε > 0` tel que pour toute liste `L : List ℤ`
de longueur `k` sans élément nul, globalement première entre eux, de somme nulle et sans
sous-liste stricte non vide de somme nulle, chaque terme vérifie
`|x| < K k ε * rad(∏ |y|) ^ (2 * k - 5 + ε)` (retrouve *abc* standard pour `k = 3`).
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md` (Family 383, audit sémantique humain en cours). -/
abbrev NTermABCConjectureStmt (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ ε : ℝ, 0 < ε → 0 < K k ε ∧
    ∀ L : List ℤ, L.length = k → (∀ x ∈ L, x ≠ 0) →
      L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
      L.sum = 0 →
      (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
      ∀ x ∈ L, (x.natAbs : ℝ) <
        K k ε * (radical (L.map Int.natAbs).prod : ℝ) ^ (2 * (k : ℝ) - 5 + ε)

class AssumeNTermABC (K : ℕ → ℝ → ℝ) : Prop where
  out : NTermABCConjectureStmt K

/-- **Conjecture *abc* à `4` termes (`FourTermABC`, spécialisation exacte `k = 4`, exposant `3 + ε`)** :
pour tout `ε > 0`, il existe `K4 ε > 0` tel que pour toute liste `L : List ℤ` de longueur `4`
sans élément nul, globalement première entre eux, de somme nulle et sans sous-liste stricte non
vide de somme nulle, chaque terme vérifie `|x| < K4 ε * rad(∏ |y|) ^ (3 + ε)`.
Correspond **définitionnellement** à `ExternalBridge.HigherABC.PerfectNumber_FourTermABCStmt`,
prouvé depuis `openai/math` (`MinimalFourTermException` + théorème de Brownawell–Masser) dans
`external/bridges/CheckHigherABC.lean`. -/
abbrev FourTermABCConjectureStmt (K4 : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K4 ε ∧
    ∀ L : List ℤ, L.length = 4 → (∀ x ∈ L, x ≠ 0) →
      L.foldr (fun x g ↦ Nat.gcd x.natAbs g) 0 = 1 →
      L.sum = 0 →
      (∀ S : List ℤ, S.Sublist L → S ≠ [] → S.length < L.length → S.sum ≠ 0) →
      ∀ x ∈ L, (x.natAbs : ℝ) <
        K4 ε * (radical (L.map Int.natAbs).prod : ℝ) ^ (3 + ε)

class AssumeFourTermABC (K4 : ℝ → ℝ) : Prop where
  out : FourTermABCConjectureStmt K4

/-- **Borne de radical joint (`JointRadicalBound` sur `ℚ`, `openai/math` Family 383)** :
pour tout `k : ℕ` et tout `η > 0`, il existe un polynôme non nul `P ∈ ℚ[X₀,…,X_{k-1}]` et une
constante `C > 0` tels que pour tout `k`-uplet de triplets primitifs positifs `a i + b i = c i`
(`Nat.Coprime (a i) (b i)`) hors de l'hypersurface `P(a₀/c₀,…,a_{k-1}/c_{k-1}) = 0`, on ait
`(∏ i, (c i : ℝ)) ^ (1 - η) ≤ C * rad(∏ i, a i * b i * c i)` (chaque facteur premier partagé
entre les `k` équations n'est compté qu'une seule fois).
Spécialisation rationnelle exacte de `OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound`
(vérifiée dans `external/bridges/CheckHigherABC.lean`). -/
abbrev JointRadicalBoundStmt : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ (a b c : Fin k → ℕ),
        (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∀ i, a i + b i = c i) →
        (∀ i, Nat.Coprime (a i) (b i)) →
        MvPolynomial.aeval (fun i ↦ (a i : ℚ) / (c i : ℚ)) P ≠ 0 →
        (∏ i : Fin k, (c i : ℝ)) ^ (1 - η) ≤
          C * (radical (∏ i : Fin k, a i * b i * c i) : ℝ)

class AssumeJointRadicalBound : Prop where
  out : JointRadicalBoundStmt

/-- `NTermABCConjectureStmt K` spécialisée à `k = 4` donne `FourTermABCConjectureStmt (K 4)`. -/
theorem fourTermABC_of_nTermABC (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K) :
    FourTermABCConjectureStmt (K 4) := by
  intro ε hε
  obtain ⟨hK_pos, h4⟩ := hNT 4 (by omega) ε hε
  refine ⟨hK_pos, fun L hlen hne hgcd hsum hsub x hx ↦ ?_⟩
  have hbound := h4 L hlen hne hgcd hsum hsub x hx
  have hexp : 2 * ((4 : ℕ) : ℝ) - 5 + ε = 3 + ε := by norm_num
  rwa [hexp] at hbound

/-- **Borne effective de Linnik–Bach–Lagarias–Odlyzko sous ERH / GRH** :
il existe `C > 0` tel que pour tout module `q ≥ 2` et tout `a` premier avec `q`, le plus petit
nombre premier `p ≡ a [MOD q]` vérifie `p ≤ C * (φ(q) * log q) ^ 2`.
Formulation opérationnelle en `ℕ` / `ℝ` évitant le trou de prolongement analytique de
`NumberField.dedekindZeta` dans Mathlib `v4.37.0` (`dedekindZeta K s = 0` pour `Re(s) ≤ 1`).
Cf. `litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md` (Family 384, audit sémantique humain en cours). -/
abbrev EffectiveLinnikERHStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ C * ((q.totient : ℝ) * Real.log (q : ℝ)) ^ 2

class AssumeEffectiveLinnikERH : Prop where
  out : EffectiveLinnikERHStmt

end Assumptions
