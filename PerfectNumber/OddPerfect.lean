module

public import PerfectNumber.Basic

/-!
# Odd Perfect Numbers

Part dedicated to the study of the nonexistence of odd perfect numbers.
-/

public section

namespace PerfectNumber

/-- **Conjecture (open problem)**: there exists no odd perfect number. -/
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n := by
  sorry

/-- Corollary: every perfect number is even. -/
theorem perfect_imp_even (n : ℕ) (h : Nat.Perfect n) : Even n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact heven
  · exact absurd h (no_odd_perfect n hodd)

end PerfectNumber
