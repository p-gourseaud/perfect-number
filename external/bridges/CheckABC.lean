import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.ABC.Effective.Main

/-!
# Pont de vérification de signatures : *abc* & *abc* effectif (`external/openai-math`)

Ce fichier vérifie dans le noyau Lean `v4.34.1` (via le harnais isolé `external/verify-abc/`
ou `external/openai-math/lean`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) que :

1. `OAI.NumberTheory.ABC.radical` est **définitionnellement égal** à `Assumptions.radical`
   (`assumptions/Assumptions/Helpers.lean`, L28–29).
2. `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` implique
   `Assumptions.ABCConjectureStmt` (`assumptions/Assumptions/ExternalConjectures.lean`, L28–31).
3. `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` implique
   `Assumptions.EffectiveABCConjectureStmt (fun ε ↦ (OAI.NumberTheory.ABC.Effective.cutoff ε : ℝ) + 1)`
   (`assumptions/Assumptions/ExternalConjectures.lean`, L38–41).
4. Toutes les déclarations ci-dessus dépendent exclusivement des axiomes standards de Lean 4
   (`[propext, Classical.choice, Quot.sound]`).

Usage depuis la racine du dépôt `perfect-number` (après build dans `external/verify-abc/`) :
```bash
cd external/verify-abc
lake env lean ../bridges/CheckABC.lean
```
-/

namespace ExternalBridge.ABC

/-- Copie textuelle exacte de `Assumptions.radical` (`assumptions/Assumptions/Helpers.lean`). -/
def perfectNumberRadical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Égalité définitionnelle entre notre `radical` et `OAI.NumberTheory.ABC.radical`. -/
theorem radical_eq_oai (n : ℕ) :
    perfectNumberRadical n = OAI.NumberTheory.ABC.radical n :=
  rfl

/-- Copie textuelle exacte de `Assumptions.ABCConjectureStmt`. -/
abbrev PerfectNumber_ABCConjectureStmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (perfectNumberRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Copie textuelle exacte de `Assumptions.EffectiveABCConjectureStmt`. -/
abbrev PerfectNumber_EffectiveABCConjectureStmt (K : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < K ε ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K ε * (perfectNumberRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Constante explicite stricte déduite de `OAI.NumberTheory.ABC.Effective.cutoff`. -/
noncomputable def effectiveK (ε : ℝ) : ℝ :=
  (OAI.NumberTheory.ABC.Effective.cutoff ε : ℝ) + 1

private lemma radical_pos_nat (n : ℕ) : 0 < perfectNumberRadical n := by
  unfold perfectNumberRadical
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

/-- Pont direct depuis `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`
vers `Assumptions.EffectiveABCConjectureStmt effectiveK`. -/
theorem bridge_effectiveABC :
    PerfectNumber_EffectiveABCConjectureStmt effectiveK := by
  intro ε hε
  refine ⟨by unfold effectiveK; positivity, ?_⟩
  intro a b c ha hb hadd hcop
  have hle := OAI.NumberTheory.ABC.Effective.explicit_abc_bound ε hε a b c ha hb hadd hcop
  have hR : 0 < (perfectNumberRadical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos_nat (a * b * c))
  have hpow : 0 < (perfectNumberRadical (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos hR (1 + ε)
  have hlt : (OAI.NumberTheory.ABC.Effective.cutoff ε : ℝ) < effectiveK ε := by
    unfold effectiveK
    linarith
  exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right hlt hpow)

/-- Pont direct depuis `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`
vers `Assumptions.ABCConjectureStmt`. -/
theorem bridge_classicalABC : PerfectNumber_ABCConjectureStmt := by
  intro ε hε
  obtain ⟨K, hbound⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  have hpair112 : ({1, 1, 2} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | decide
  have h2 : (2 : ℝ) < K * (OAI.NumberTheory.ABC.radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
    hbound 1 1 2 (by omega) (by omega) (by omega) hpair112 (by omega)
  have hR2 : 0 < (OAI.NumberTheory.ABC.radical (1 * 1 * 2) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (radical_pos_nat (1 * 1 * 2))) (1 + ε)
  have hKpos : 0 < K :=
    pos_of_mul_pos_left (lt_trans (by positivity : (0 : ℝ) < 2) h2) hR2.le
  refine ⟨K, hKpos, ?_⟩
  intro a b c ha hb hadd hcop
  have hc : 0 < c := by omega
  have hac : Nat.Coprime a c := by
    rw [← hadd]
    exact Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := by
    rw [← hadd, add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hcop
    · exact hac
    · exact hcop.symm
    · exact absurd rfl hne
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hne
  exact hbound a b c ha hb hc hpair hadd

-- Vérification de pureté axiomatique dans le noyau Lean `v4.34.1`.
#print axioms OAI.NumberTheory.ABC.abc
#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
#print axioms OAI.NumberTheory.ABC.Effective.explicit_abc_bound
#print axioms bridge_classicalABC
#print axioms bridge_effectiveABC

end ExternalBridge.ABC
