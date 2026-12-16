module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm

/-!
# Axe 4 — Radical `rad(N)`, fenêtres globales (`ω(N)`, `N`) et critère anti-« spoof »

Cet axe regroupe les stratégies de **contradiction globale** :
1. Contraindre `rad(N)` par le haut (via *abc* effectif appliqué globalement aux composantes
   de `N`) pour contredire `AssumeLucaPomeranceRadical` (`8 * N < rad(N) ^ 3`).
2. Établir une borne supérieure uniforme `ω(N) ≤ B` (par ex. `B = 9`) pour contredire
   `AssumeNielsenOmegaGeTen` (`10 ≤ ω(N)`).
3. Formaliser le **critère anti-spoof** rappelant que toute obstruction censée prouver
   `no_odd_perfect` doit impérativement échouer sur les factorisations *spoof* comme
   `Assumptions.descartesSpoof` (`3² · 7² · 11² · 13² · 22021¹`).
-/

public section

namespace Strategy

open Assumptions

/-- **[Niveau 2 — Verrou D sous `AssumeEffectiveABC`]**
Borne supérieure globale sur le radical d'un nombre parfait impair assez grand :
`rad(n) ^ 3 ≤ 8 * n`, qui entre en contradiction frontale avec `AssumeLucaPomeranceRadical`
(`8 * n < rad(n) ^ 3`). -/
abbrev GoalGlobalRadicalUpperBoundStmt : Prop :=
  ∃ M₀ : ℕ, ∀ n : ℕ, M₀ ≤ n → Odd n → Nat.Perfect n → (radical n) ^ 3 ≤ 8 * n

class GoalGlobalRadicalUpperBound : Prop where
  out : GoalGlobalRadicalUpperBoundStmt

/-- **[Niveau 1 — Jalon auxiliaire]** Absence de nombre parfait impair strictement inférieur à
une borne `B` donnée (déjà couvert jusqu'à `B = 10 ^ 1500` par `AssumeOchemRaoLowerBound`). -/
abbrev GoalNoOddPerfectBelowStmt (B : ℕ) : Prop :=
  ∀ n : ℕ, n < B → Odd n → ¬ Nat.Perfect n

class GoalNoOddPerfectBelow (B : ℕ) : Prop where
  out : GoalNoOddPerfectBelowStmt B

/-- **[Niveau 2 — Verrou global sur `ω(N)`]**
Borne supérieure uniforme `ω(n) ≤ B` sur tout nombre parfait impair (pour `B = 9`, contredit
immédiatement `AssumeNielsenOmegaGeTen`). -/
abbrev GoalGlobalOmegaUpperBoundStmt (B : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → omega n ≤ B

class GoalGlobalOmegaUpperBound (B : ℕ) : Prop where
  out : GoalGlobalOmegaUpperBoundStmt B

/-- **[Critère méthodologique anti-spoof]**
Pour un *spoof* `F` comme celui de Descartes (`3² · 7² · 11² · 13² · 22021¹`), le produit des
bases formelles distinctes (`3 * 7 * 11 * 13 * 22021 = 66129063`) diffère strictement du vrai
radical de sa valeur entière (`rad(3² · 7² · 11² · 13² · 19² · 61) = 3 * 7 * 11 * 13 * 19 * 61 = 3480477`).
Toute propriété `P` qui sépare les vrais nombres parfaits des *spoofs* doit exploiter cette
différence de primalité réelle. -/
@[expose] def spoofFormalBaseProduct (F : SpoofFactorization) : ℕ :=
  (F.map fun ⟨b, _⟩ ↦ b.natAbs).prod

/-- Vérification directe en Lean que le vrai radical de la valeur de `descartesSpoof` est
strictement inférieur au produit de ses bases formelles (illustration concrète de l'effet *abc*). -/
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
