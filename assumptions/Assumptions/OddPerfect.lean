module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import Assumptions.Helpers

/-!
# Hypothèses de la littérature — Volet nombres parfaits impairs

Traduction en Lean 4 des théorèmes majeurs de `./litterature/` concernant les nombres parfaits
impairs, sous forme de propositions (`...Stmt`) et de typeclasses (`class Assume... : Prop`).
Aucun `axiom` global ni `sorry` n'est introduit : chaque preuve consommant une hypothèse
la déclare explicitement et peut la décharger via une `instance` dès qu'elle est prouvée.
-/

public section

namespace Assumptions

/-- **Théorème d'Euler (1747 / pub. 1849)** — Forme des nombres parfaits impairs :
`N = p ^ α * m ^ 2` avec `p` premier, `gcd(p, m) = 1`, `p ≡ 1 [MOD 4]` et `α ≡ 1 [MOD 4]`.
Cf. `litterature/1849_Euler_Forme-parfaits-impairs.md`. -/
abbrev EulerOddPerfectStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2

class AssumeEulerOddPerfect : Prop where
  out : EulerOddPerfectStmt

/-- **Théorème de Sylvester (1888)** — Aucun nombre parfait impair n'est divisible par `105`.
Cf. `litterature/1888_Sylvester_Facteurs-premiers-parfaits-impairs.md`. -/
abbrev SylvesterNotDvd105Stmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (105 ∣ n)

class AssumeSylvesterNotDvd105 : Prop where
  out : SylvesterNotDvd105Stmt

/-- **Théorème de Sylvester (1888)** — Tout nombre parfait impair possède au moins `5` facteurs
premiers distincts (`ω(n) ≥ 5`).
Cf. `litterature/1888_Sylvester_Facteurs-premiers-parfaits-impairs.md`. -/
abbrev SylvesterOmegaGeFiveStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 5 ≤ omega n

class AssumeSylvesterOmegaGeFive : Prop where
  out : SylvesterOmegaGeFiveStmt

/-- **Théorème de finitude de Dickson (1913)** — Pour tout `k ≥ 1`, l'ensemble des nombres
parfaits impairs ayant exactement `k` facteurs premiers distincts est fini.
Cf. `litterature/1913_Dickson_Finitude-parfaits-impairs.md`. -/
abbrev DicksonFiniteStmt : Prop :=
  ∀ k : ℕ, {n : ℕ | Odd n ∧ Nat.Perfect n ∧ omega n = k}.Finite

class AssumeDicksonFinite : Prop where
  out : DicksonFiniteStmt

/-- **Théorème de Touchard (1953) / Holdener (2002)** — Tout nombre parfait impair vérifie
`n ≡ 1 [MOD 12]` ou `n ≡ 9 [MOD 36]`.
Cf. `litterature/1953_Touchard-Holdener_Congruences-parfaits-impairs.md`. -/
abbrev TouchardCongruenceStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n % 12 = 1 ∨ n % 36 = 9

class AssumeTouchardCongruence : Prop where
  out : TouchardCongruenceStmt

/-- **Théorème d'Iannucci (1999)** — Le deuxième plus grand facteur premier d'un nombre parfait
impair dépasse `10 ^ 4`.
Cf. `litterature/1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md`. -/
abbrev IannucciSecondPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 4 < nthLargestPrimeFactor n 2

class AssumeIannucciSecondPrime : Prop where
  out : IannucciSecondPrimeStmt

/-- **Théorème d'Iannucci (2000)** — Le troisième plus grand facteur premier d'un nombre parfait
impair dépasse `100`.
Cf. `litterature/1999_Iannucci_Bornes-facteurs-premiers-P2-P3.md`. -/
abbrev IannucciThirdPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 100 < nthLargestPrimeFactor n 3

class AssumeIannucciThirdPrime : Prop where
  out : IannucciThirdPrimeStmt

/-- **Théorème de Nielsen (2003)** — Borne supérieure explicite `n < 2 ^ (4 ^ ω(n))`.
Cf. `litterature/2003_Nielsen_Borne-superieure-omega.md`. -/
abbrev NielsenUpperBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n < 2 ^ (4 ^ omega n)

class AssumeNielsenUpperBound : Prop where
  out : NielsenUpperBoundStmt

/-- **Théorème de Goto–Ohno (2008)** — Le plus grand facteur premier d'un nombre parfait impair
dépasse `10 ^ 8`.
Cf. `litterature/2008_Goto-Ohno_Borne-plus-grand-facteur-premier.md`. -/
abbrev GotoOhnoLargestPrimeStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 8 < nthLargestPrimeFactor n 1

class AssumeGotoOhnoLargestPrime : Prop where
  out : GotoOhnoLargestPrimeStmt

/-- **Théorème de Luca–Pomerance (2010)** — Pour tout nombre parfait impair `n` assez grand,
`rad(n) > 2 * n ^ (1 / 3)`, écrit sans racine réelle sous la forme `8 * n < rad(n) ^ 3`.
Cf. `litterature/2010_Luca-Pomerance_Radical-nombres-parfaits.md`. -/
abbrev LucaPomeranceRadicalStmt : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Odd n → Nat.Perfect n → 8 * n < (radical n) ^ 3

class AssumeLucaPomeranceRadical : Prop where
  out : LucaPomeranceRadicalStmt

/-- **Théorème d'Ochem–Rao (2012)** — Tout nombre parfait impair vérifie `n > 10 ^ 1500`,
`Ω(n) ≥ 101`, et possède une composante primaire `p ^ a ‖ n` dépassant `10 ^ 62`.
Cf. `litterature/2012_Ochem-Rao_Borne-taille-et-Omega.md`. -/
abbrev OchemRaoLowerBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    10 ^ 1500 < n ∧
    101 ≤ bigOmega n ∧
    ∃ p ∈ n.primeFactors, 10 ^ 62 < p ^ (n.factorization p)

class AssumeOchemRaoLowerBound : Prop where
  out : OchemRaoLowerBoundStmt

/-- **Théorème d'Acquaah–Konyagin (2012)** — Le plus grand facteur premier d'un nombre parfait
impair vérifie `P₁(n) < (3 * n) ^ (1 / 3)`, écrit sans racine réelle `P₁(n) ^ 3 < 3 * n`.
Cf. `litterature/2012_Acquaah-Konyagin_Borne-superieure-plus-grand-facteur.md`. -/
abbrev AcquaahKonyaginUpperBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < 3 * n

class AssumeAcquaahKonyaginUpperBound : Prop where
  out : AcquaahKonyaginUpperBoundStmt

/-- **Théorème de Nielsen (2015)** — Tout nombre parfait impair possède au moins `10` facteurs
premiers distincts (`ω(n) ≥ 10`).
Cf. `litterature/2015_Nielsen_Borne-inferieure-omega-10.md`. -/
abbrev NielsenOmegaGeTenStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 10 ≤ omega n

class AssumeNielsenOmegaGeTen : Prop where
  out : NielsenOmegaGeTenStmt

end Assumptions
