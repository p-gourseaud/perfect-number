module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.RadicalAndSpoofTrack

/-!
# Axe 5 — Couplage multi-composantes *abc*, degrés entrants de `G(N)` et invariants anti-*spoof*

Cet axe dépasse la limitation mono-composante des Axes 1 à 4 en couplant simultanément toutes les
composantes primaires `q ^ (2 * e_q) ‖ m ^ 2` et la primalité réelle du premier d'Euler `p` :

- **Volet 5.1 (*abc* multi-composantes & degrés entrants dans `G(N)`)** :
  - `1 + (q - 1) * σ 1 (q ^ (2 * e_q)) = q ^ (2 * e_q + 1)` donne une borne *abc* par composante ;
  - couplé à `index_one_forces_square_sigma_component` (Axe 2), borne effective explicite sur `q`
    lorsque `d = 1` (`q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12`, donc `q ^ 4 < 128 * K (1 / 6) ^ 12`) ;
  - identité exacte reliant le produit des radicaux `∏_{q ∣ m} rad(σ(q ^ (2 * e_q)))` aux degrés
    entrants `primeFactorInDegreeFromM P r` dans le graphe dirigé `G(N)` ;
  - borne produit globale multi-composantes sur `m ^ 2 * rad(m)`.

- **Volet 5.2 (Invariants anti-*spoof* fins sur `α = 1` et fenêtre de Dris)** :
  - unicité du premier générateur `q_* ∈ P.m.primeFactors` tel que `p ‖ σ 1 (q_* ^ (2 * e_*))`
    (propriété violée par `descartesSpoof`) ;
  - sous Acquaah–Konyagin : `v < u`, `4 * s * v ^ 2 ≤ 3 * s * u ^ 2 + 3` et `2 * p < 3 * d + 2`,
    réduisant la conjecture de Dris pour `α = 1` à la bande étroite `v < u < 2 * v`.
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- Degré entrant du sommet `r` dans le graphe dirigé `G(n)` provenant des composantes primaires
de `m` : nombre de facteurs premiers `q ∈ P.m.primeFactors` tels que `r ∣ σ 1 (q ^ (2 * v_q(m)))`. -/
@[expose] def primeFactorInDegreeFromM {n : ℕ} (P : OddPerfectParams n) (r : ℕ) : ℕ :=
  (P.m.primeFactors.filter fun q ↦ r ∣ σ 1 (q ^ (2 * P.m.factorization q))).card

/-- **[Axe 5.1 — Niveau 1 — Jalon démontrable sous `EffectiveABCConjectureStmt K`]**
Borne *abc* par composante primaire `q ^ (2 * e_q) ‖ m ^ 2` : pour tout `q ∈ P.m.primeFactors`
et tout `ε > 0`,
`q ^ (2 * e_q + 1) < K ε * (q * (q - 1) * rad(σ(q ^ (2 * e_q)))) ^ (1 + ε)` et
`q ^ (2 * e_q + 1) < K ε * ((q - 1) * rad(n)) ^ (1 + ε)`. -/
abbrev GoalPerComponentABCBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, ∀ ε : ℝ, 0 < ε →
        (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          K ε * ((q * (q - 1) * radical (σ 1 (q ^ (2 * P.m.factorization q))) : ℕ) : ℝ) ^ (1 + ε) ∧
        (q : ℝ) ^ (2 * P.m.factorization q + 1) <
          K ε * (((q - 1) * radical n : ℕ) : ℝ) ^ (1 + ε)

class GoalPerComponentABCBound (K : ℝ → ℝ) : Prop where
  out : GoalPerComponentABCBoundStmt K

/-- **[Axe 5.1 — Niveau 1 — Jalon démontrable sous `EffectiveABCConjectureStmt K`]**
Lorsque l'indice vaut `d = 1`, le facteur premier `q ∣ m` issu de
`index_one_forces_square_sigma_component` (`2 ≤ e_q`, `σ(q ^ (2 * e_q)) = p ^ (2 * t)`) vérifie
la borne effective explicite `q ^ (10 * e_q - 16) < 128 * K (1 / 6) ^ 12`
(et donc `q ^ 4 < 128 * K (1 / 6) ^ 12`). -/
abbrev GoalIndexOneEffectiveQBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.index = 1 →
        ∃ q ∈ P.m.primeFactors,
          2 ≤ P.m.factorization q ∧
          (q : ℝ) ^ (10 * P.m.factorization q - 16) < 128 * K (1 / 6) ^ 12 ∧
          (q : ℝ) ^ 4 < 128 * K (1 / 6) ^ 12

class GoalIndexOneEffectiveQBound (K : ℝ → ℝ) : Prop where
  out : GoalIndexOneEffectiveQBoundStmt K

/-- **[Axe 5.1 — Niveau 1 — Jalon démontrable inconditionnel]**
Identité exacte entre le produit des radicaux des composantes `σ 1 (q ^ (2 * v_q(m)))` et les
degrés entrants `primeFactorInDegreeFromM P r` dans le graphe dirigé `G(n)`. -/
abbrev GoalGraphInDegreeRadicalIdentityStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    ∏ q ∈ P.m.primeFactors, radical (σ 1 (q ^ (2 * P.m.factorization q))) =
      ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r

class GoalGraphInDegreeRadicalIdentity : Prop where
  out : GoalGraphInDegreeRadicalIdentityStmt

/-- **[Axe 5.1 — Niveau 1 — Jalon démontrable sous `EffectiveABCConjectureStmt K`]**
Inégalité globale *abc* multi-composantes couplant `m ^ 2 * rad(m)`, `K ε ^ ω(m)` et le produit
de chevauchement des degrés entrants `∏_{r ∣ n} r ^ inDeg_m(r)`. -/
abbrev GoalGlobalMultiComponentABCBoundStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ∀ ε : ℝ, 0 < ε →
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) <
          K ε ^ omega P.m *
            ((radical P.m * (radical P.m).totient *
              ∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r : ℕ) : ℝ) ^ (1 + ε)

class GoalGlobalMultiComponentABCBound (K : ℝ → ℝ) : Prop where
  out : GoalGlobalMultiComponentABCBoundStmt K

/-- **[Axe 5.1 — Niveau 2 — Front de recherche D1]**
Contrôle du chevauchement des degrés entrants dans `G(n)` sous *abc* effectif et GRH permettant
d'établir la majoration globale du radical `GoalGlobalRadicalUpperBoundStmt` (Verrou D). -/
abbrev GoalBoundedInDegreeOverlapStmt (K : ℝ → ℝ) : Prop :=
  EffectiveABCConjectureStmt K →
  GeneralizedRiemannHypothesisStmt →
    GoalGlobalRadicalUpperBoundStmt

class GoalBoundedInDegreeOverlap (K : ℝ → ℝ) : Prop where
  out : GoalBoundedInDegreeOverlapStmt K

/-- **[Axe 5.2 — Niveau 1 — Jalon démontrable inconditionnel]**
Invariant anti-*spoof* pour `α = 1` : il existe un **unique** facteur premier
`q_* ∈ P.m.primeFactors` tel que `P.p ∣ σ 1 (q_* ^ (2 * v_{q_*}(m)))`, avec en outre
`¬ (P.p ^ 2 ∣ σ 1 (q_* ^ (2 * v_{q_*}(m))))`, `2 * P.p < 3 * q_* ^ (2 * v_{q_*}(m))`,
`σ 1 (q ^ (2 * v_q(m))) ∣ P.index` pour tout `q ≠ q_*`, et l'existence d'un facteur cyclotomique
`Φ_c(q_*)` (`c ∣ 2 * v_{q_*}(m) + 1`, `3 ≤ c`) divisible par `P.p`. -/
abbrev GoalAlphaOneUniqueEulerGeneratorStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.α = 1 →
      ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        (∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q = q₀) ∧
        ¬ (P.p ^ 2 ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) ∧
        2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀) ∧
        (∀ q ∈ P.m.primeFactors, q ≠ q₀ → σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index) ∧
        ∃ c ∈ (2 * P.m.factorization q₀ + 1).divisors,
          3 ≤ c ∧ (P.p : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (q₀ : ℤ) ∧
          (P.p % c = 1 ∨ (P.p ∣ c ∧ ∀ p' ∈ c.primeFactors, p' ≤ P.p))

class GoalAlphaOneUniqueEulerGenerator : Prop where
  out : GoalAlphaOneUniqueEulerGeneratorStmt

/-- **[Axe 5.2 — Niveau 1 — Jalon démontrable sous `AcquaahKonyaginUpperBoundStmt`]**
Resserrement de la fenêtre de Dris pour `α = 1` :
`v < u`, `4 * s * v ^ 2 ≤ 3 * s * u ^ 2 + 3` et `2 * p < 3 * d + 2`. -/
abbrev GoalAlphaOneDrisWindowStmt : Prop :=
  AcquaahKonyaginUpperBoundStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
        P.v < P.u ∧
        4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 ∧
        2 * P.p < 3 * P.index + 2

class GoalAlphaOneDrisWindow : Prop where
  out : GoalAlphaOneDrisWindowStmt

/-- **[Axe 5.2 — Niveau 2 — Front de recherche D2]**
Élimination de la bande étroite de Dris (`v < u < 2 * v`) pour tout nombre parfait impair avec
`α = 1`. Combinée à `GoalAlphaOneDrisWindow` et `GoalNoOddPerfectSmallEulerPower`, elle ferme
directement le Verrou A (`GoalNoOddPerfectAlphaOne`). -/
abbrev GoalAlphaOneDrisNarrowBandImpossibleStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.α = 1 → P.v < P.u → P.u < 2 * P.v → False

class GoalAlphaOneDrisNarrowBandImpossible : Prop where
  out : GoalAlphaOneDrisNarrowBandImpossibleStmt

end Strategy
