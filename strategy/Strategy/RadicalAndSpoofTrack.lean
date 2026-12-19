module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Track 4 — Radical `rad(N)`, global windows (`ω(N)`, `N`), and anti-"spoof" criterion

This track collects **global contradiction** strategies:
1. Bound `rad(N)` from above (via effective *abc* applied globally to the components
   of `N`) to contradict `AssumeLucaPomeranceRadical` (`8 * N < rad(N) ^ 3`).
2. Establish a uniform upper bound `ω(N) ≤ B` (e.g., `B = 9`) to contradict
   `AssumeNielsenOmegaGeTen` (`10 ≤ ω(N)`).
3. Formalize the **anti-spoof criterion**, recalling that any obstruction meant to prove
   `no_odd_perfect` must necessarily fail on *spoof* factorizations such as
   `Assumptions.descartesSpoof` (`3² · 7² · 11² · 13² · 22021¹`).
-/

public section

namespace Strategy

open Assumptions

/-- **[Level 2 — Lock D under `AssumeEffectiveABC`]**
Global upper bound on the radical of a sufficiently large odd perfect number:
`rad(n) ^ 3 ≤ 8 * n`, which directly contradicts `AssumeLucaPomeranceRadical`
(`8 * n < rad(n) ^ 3`). -/
abbrev GoalGlobalRadicalUpperBoundStmt : Prop :=
  ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → Odd n → Nat.Perfect n → (radical n) ^ 3 ≤ 8 * n

class GoalGlobalRadicalUpperBound : Prop where
  out : GoalGlobalRadicalUpperBoundStmt

/-- **[Level 1 — Auxiliary milestone]** Nonexistence of an odd perfect number strictly below
a given bound `B` (already covered up to `B = 10 ^ 1500` by `AssumeOchemRaoLowerBound`). -/
abbrev GoalNoOddPerfectBelowStmt (B : ℕ) : Prop :=
  ∀ n : ℕ, n < B → Odd n → ¬ Nat.Perfect n

class GoalNoOddPerfectBelow (B : ℕ) : Prop where
  out : GoalNoOddPerfectBelowStmt B

/-- **[Level 2 — Global lock on `ω(N)`]**
Uniform upper bound `ω(n) ≤ B` for every odd perfect number (for `B = 9`, immediately
contradicts `AssumeNielsenOmegaGeTen`). -/
abbrev GoalGlobalOmegaUpperBoundStmt (B : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → omega n ≤ B

class GoalGlobalOmegaUpperBound (B : ℕ) : Prop where
  out : GoalGlobalOmegaUpperBoundStmt B

/-- **[Methodological anti-spoof criterion]**
For a *spoof* `F` such as Descartes's (`3² · 7² · 11² · 13² · 22021¹`), the product of its
distinct formal bases (`3 * 7 * 11 * 13 * 22021 = 66129063`) differs strictly from the true
radical of its integer value (`rad(3² · 7² · 11² · 13² · 19² · 61) = 3 * 7 * 11 * 13 * 19 * 61 = 3480477`).
Any property `P` that separates true perfect numbers from *spoofs* must exploit this
difference in actual primality. -/
@[expose] def spoofFormalBaseProduct (F : SpoofFactorization) : ℕ :=
  (F.map fun ⟨b, _⟩ ↦ b.natAbs).prod

/-- Direct verification in Lean that the true radical of the value of `descartesSpoof` is
strictly smaller than the product of its formal bases (a concrete illustration of the *abc* effect). -/
theorem descartesSpoof_true_radical_lt_formal :
    radical (spoofValue descartesSpoof).natAbs < spoofFormalBaseProduct descartesSpoof := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by decide
  have hform : spoofFormalBaseProduct descartesSpoof = 66129063 := by decide
  rw [hval, hform]
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by decide
  have hrad_le : radical 198585576189 ≤ 3 * 7 * 11 * 13 * 19 * 61 := by
    unfold radical
    have hsub : (198585576189 : ℕ).primeFactors ⊆ {3, 7, 11, 13, 19, 61} := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by
        rw [← hfact]
        exact Nat.dvd_of_mem_primeFactors hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hp_prime.dvd_mul.mp hp_dvd with h | h61
      · rcases hp_prime.dvd_mul.mp h with h | h19
        · rcases hp_prime.dvd_mul.mp h with h | h13
          · rcases hp_prime.dvd_mul.mp h with h | h11
            · rcases hp_prime.dvd_mul.mp h with h3 | h7
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp
                  (hp_prime.dvd_of_dvd_pow h3))
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp
                  (hp_prime.dvd_of_dvd_pow h7)))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp
                (hp_prime.dvd_of_dvd_pow h11))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp
                (hp_prime.dvd_of_dvd_pow h13)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp
              (hp_prime.dvd_of_dvd_pow h19))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp h61)))))
    have hprod_le :
        ∏ p ∈ (198585576189 : ℕ).primeFactors, p ≤ ∏ p ∈ ({3, 7, 11, 13, 19, 61} : Finset ℕ), p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact le_trans hprod_le (by decide)
  omega

end Strategy
