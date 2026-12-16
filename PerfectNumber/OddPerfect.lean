module

public import PerfectNumber.Basic

/-!
# Nombres parfaits impairs

Volet dédié à l'étude de l'inexistence des nombres parfaits impairs.
-/

public section

namespace PerfectNumber

/-- **Conjecture (problème ouvert)** : il n'existe aucun nombre parfait impair. -/
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n := by
  sorry

/-- Corollaire : tout nombre parfait est pair. -/
theorem perfect_imp_even (n : ℕ) (h : Nat.Perfect n) : Even n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact heven
  · exact absurd h (no_odd_perfect n hodd)

end PerfectNumber
