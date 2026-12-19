module

public import Assumptions.OddPerfect
import Assumptions.Proofs.Nielsen

/-!
# Proof of Dickson's Finiteness Theorem (1913)

Proves `Assumptions.DicksonFiniteStmt` without `sorry` or custom `axiom` as a direct corollary of
Nielsen's explicit upper bound (`Assumptions.Proofs.nielsen_upper_bound`:
`n < 2 ^ (4 ^ ω(n))`), and automatically discharges `Assumptions.AssumeDicksonFinite`.

Cf. `literature/1913_Dickson_Odd-Perfect-Finiteness.md`.
-/

public section

namespace Assumptions.Proofs

/-- **Dickson's finiteness theorem (1913)**: for every integer `k`, the set of odd
perfect numbers having exactly `k` distinct prime factors is finite (it is contained in
the finite interval `Set.Iio (2 ^ (4 ^ k))` by Nielsen's theorem). -/
theorem dickson_finite : DicksonFiniteStmt := by
  intro k
  refine (Set.finite_Iio_nat (2 ^ (4 ^ k))).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hω⟩
  have hlt := nielsen_upper_bound n hodd hperf
  rw [hω] at hlt
  exact hlt

/-- Automatic discharge of `AssumeDicksonFinite`. -/
instance : AssumeDicksonFinite := ⟨dickson_finite⟩

end Assumptions.Proofs
