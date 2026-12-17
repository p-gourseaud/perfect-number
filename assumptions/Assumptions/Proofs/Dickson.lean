module

public import Assumptions.OddPerfect
import Assumptions.Proofs.Nielsen

/-!
# Preuve du théorème de finitude de Dickson (1913)

Démontre `Assumptions.DicksonFiniteStmt` sans `sorry` ni `axiom` custom comme corollaire direct de
la borne supérieure explicite de Nielsen (`Assumptions.Proofs.nielsen_upper_bound` :
`n < 2 ^ (4 ^ ω(n))`), et décharge automatiquement `Assumptions.AssumeDicksonFinite`.

Cf. `litterature/1913_Dickson_Finitude-parfaits-impairs.md`.
-/

public section

namespace Assumptions.Proofs

/-- **Théorème de finitude de Dickson (1913)** : pour tout entier `k`, l'ensemble des nombres
parfaits impairs ayant exactement `k` facteurs premiers distincts est fini (il est contenu dans
l'intervalle fini `Set.Iio (2 ^ (4 ^ k))` d'après le théorème de Nielsen). -/
theorem dickson_finite : DicksonFiniteStmt := by
  intro k
  refine (Set.finite_Iio_nat (2 ^ (4 ^ k))).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hω⟩
  have hlt := nielsen_upper_bound n hodd hperf
  rw [hω] at hlt
  exact hlt

/-- Décharge automatique de `AssumeDicksonFinite`. -/
instance : AssumeDicksonFinite := ⟨dickson_finite⟩

end Assumptions.Proofs
