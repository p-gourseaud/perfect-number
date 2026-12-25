module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.RoadmapMasterSynthesis
public import Strategy.Proofs.RadicalRegimeWorldRecord43_72
public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockBGeneralDrisJointRadical
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.FlatLocksTightenedZeroPolyAndJRB
public import Strategy.Proofs.RadicalTierCConditionalCorridor
public import Strategy.Proofs.OneRestrainedAndTopPrimeCoupling

/-!
# Grand Attack Synthesis — `GrandAttackSynthesis` (Parts L, M & N)

Top-level convergence module strictly above `RoadmapMasterSynthesis` (zero circular imports,
zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `native_decide`, zero new global
`instance` [`IMP-06`], strictly anti-`IMP-12`) uniting all **11 newly proved pure-Mathlib `v4.37.0`
Grand Attack modules** (together with the 5 upgraded `RadicalRegime` 43/72 branch modules):

1. `RadicalRegimeWorldRecord43_72` (Front 5A: new global world record `(radical n)^72 < n^43`);
2. `GrandCouplingSmoothnessSelberg` (Front 1A/1B: `JRB` smoothness, `T(q₀)` cofactor, Fermat `q₀`,
   Tier C `ω ≥ 1/(7δ)`, Tier D criterion, and zero-`ω` Selberg × `abc` dichotomy);
3. `OneRestrainedCompleteAttack` (Front 2B: complete all-`α` 1-restrained 3-adic structure,
   factorial lower bound & Ochem–Zelinsky `10^(503·10^9)`, unconditional bounded-`v₃` finiteness,
   `EffectiveABC` repunit/Lock B bounds, and `JRB` `k`-restrained finiteness);
4. `LockBAlphaFiveCompleteZeroPoly` (Front 3A: quadratic-reciprocity square-jump, `α = 5` `e_q = 1`
   `¬ (q ∣ P.v)`, and complete 0-`Poly` `ResLockBAlpha5` master collapse);
5. `LockBGeneralDrisJointRadical` (Front 3B: 0-`Poly` `p % 3 = 2` universal kill across all
   `α ≥ 5`, `1 - ε` `hdom` upgrade, fixed-`α` surplus elimination, and `JRB` Dris uniform escape);
6. `LockCOmegaThreeZeroPolyClosure` (Front 4A/4B: formal anti-`IMP-12` refutation of
   `MinimalJointRadicalException{2,3}Stmt`, Vojta-excess geometry, Granville Belyi–`abc` bound
   on `Φ₅(q) + 1`, 0-`Poly` closure of `ω(d) = 3, e₀ = 2, g = 1, q₀ = q_max`, `4/7 + δ` radical
   bound, and `e₀ = 3, q₀ = q_max` collapse);
7. `TopPrimeSubCubicUnconditionalAndABC` (Front 6: unconditional `Φ₅(r) = y²` iff `(3, 11)`,
   `q₀ % 3 = 2` radical & `4/13` bounds, 0-`Poly` `EffectiveABC` sub-cubic rupture `9/29`,
   `47/157`, `8/25`, Pell-7 `3/10`, fixed-`q₀` `1/4 + ε` & `1/6 + δ`, and uniform `JRB` `1/4 + δ`);
8. `Voie5BakerOchemImpossibilities` (Front 5B/7: exact prime-product certs `1420`, `294551`, `52601`,
   Baker Method 1C / Lock B / `3 ∤ n` Tier C / bounded-`rad(d)` direct impossibilities,
   `EffectiveABC` + Ochem–Rao impossibilities, and `3 ∤ n` / large-`minFac` / bounded-`ω` / `H1`
   Tier C closures);
9. `FlatLocksTightenedZeroPolyAndJRB` (Phase 3B cross-front flat-lock tightening & unified
   `EffectiveABC + JRB` structural master);
10. `RadicalTierCConditionalCorridor` (Phase 3B unconditional `a ≥ 2` elimination, unconditional
    Exact Tier C Atlas, zero-`abc` `JRB` + Ochem–Rao 2014 `P₁(m) > p` explosion, and 12-invariant
    Minimal Surviving Tier C Corridor);
11. `OneRestrainedAndTopPrimeCoupling` (Phase 3B unconditional Fermat `q₀ = 3` Euler prime & Tier D,
    brand-new unconditional `one_restrained_alpha_five_no_preimage_dvd_v`, complete Top-Prime
    sub-cubic atlas + `9/29` residual isolation, and unified 5-regime `JRB` smoothness master).

Note: The companion `TauCeti` lab modules (`OvernightLab.Track3.KRestrainedNotThreeFinite`,
`OvernightLab.Track2.GRHSuperNortonKExplosion`, `OvernightLab.Track3.ZeroOmegaSelbergGRHAbcCoupling`,
`OvernightLab.Track3.MultiVarSUnitAndPowerGapOPN`) are verified separately inside
`overnight/tauceti_lab/` so the root library remains 100% pure Mathlib `v4.37.0`.

- **Part L (`odd_perfect_grand_attack_unconditional_master`)**: 100% unconditional theorems.
- **Part M (`odd_perfect_grand_attack_conditional_master`)**: explicit-hypothesis conditional
  theorems (`EffectiveABC`, `FourTermABC`, `JointRadicalBound`, `BakerExplicitABC`, `OchemRao`,
  `Pasten`, `GRH`/`ERH`, `SuperNorton`, `ZeroOmegaSelberg`, `OchemZelinsky`).
- **Part N (`descartesSpoof_grand_attack_master_filter`)**: pure-`ℕ` anti-*spoof* & sharpness
  certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-- **[Part L — Grand Attack Unconditional Master Synthesis (`0 abc`, `0 JRB`, `0 Baker`, `0 GRH`)]**:
Consolidates every new 100% unconditional theorem proved across the Grand Attack campaign:
1. **Global Radical World Record `43/72`** (`RadicalRegimeWorldRecord43_72`);
2. **Unconditional Exact Tier C Atlas, Universal `a ≥ 2` Elimination, Tier D & Pure-`m` Layered
   Radical** (`RadicalTierCConditionalCorridor`, `GrandCouplingSmoothnessSelberg`);
3. **Unconditional `1`-Restrained All-`α` Structure, `α = 5` Zero-Preimage-in-`v`, Bounded-`v₃`
   Finiteness, Factorial Lower Bound & Fermat `q₀ = 3` Sub-Poly Euler Prime**
   (`OneRestrainedCompleteAttack`, `OneRestrainedAndTopPrimeCoupling`);
4. **Unconditional Top-Prime Sub-Cubic Atlas, `Φ₅(r) = y²`, `q₀ % 3 = 2` (`4/13` & Radical) &
   Fermat `q₀` Sub-Poly Euler Prime** (`TopPrimeSubCubicUnconditionalAndABC`,
   `GrandCouplingSmoothnessSelberg`, `OneRestrainedAndTopPrimeCoupling`);
5. **Unconditional Lock B Quadratic-Reciprocity Square-Jump, Anti-`IMP-12` Refutation, Vojta-Excess
   Geometry, Lock C `¬ (q₁ ∣ g)` & Baker Prime-Product Certificates**
   (`LockBAlphaFiveCompleteZeroPoly`, `LockCOmegaThreeZeroPolyClosure`,
   `Voie5BakerOchemImpossibilities`). -/
theorem odd_perfect_grand_attack_unconditional_master :
    -- (1) Front 5A: Global Radical World Record 43/72 (all OPNs + all perfect n > 8128 + exact 2^75)
    ((∀ n : ℕ, Odd n → Nat.Perfect n → (radical n) ^ 72 < n ^ 43) ∧
      (∀ n : ℕ, Nat.Perfect n → 8128 < n → (radical n) ^ 72 < n ^ 43) ∧
      (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 72 < 2 ^ 75 * n ^ 43) ∧
      (∀ n : ℕ, Odd n → Nat.Perfect n →
        (radical n) ^ 82 < n ^ 49 ∧
        2 * (radical n) ^ 92 < n ^ 55 ∧
        45 * (radical n) ^ 122 < n ^ 73 ∧
        2 ^ 5 * (radical n) ^ 122 < n ^ 73 ∧
        (radical n) ^ 5 < n ^ 3)) ∧
    -- (2) Front 5B & 1A: Universal a >= 2 Exact Tier C elimination, Exact Tier C Atlas, Tier D & pure-m radical
    ((∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ ^ 2 ∣ P.s * P.v ^ 2 →
        (radical n) ^ 2 < n) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        (5 ≤ P.α → (radical n) ^ 2 < n) ∧
        (P.p ^ 3 * (∏ q ∈ P.m.primeFactors.filter (fun q ↦ P.m.factorization q = 1), q) ^ 2 < n →
          (radical n) ^ 2 < n) ∧
        (77 < 13 * omega n → P.p ^ 19 < n.minFac ^ (13 * omega n - 77) → (radical n) ^ 2 < n) ∧
        (¬ (3 ∣ n) → P.p ^ 29 < n.minFac ^ (20 * omega n - 40) → (radical n) ^ 2 < n) ∧
        (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          let e₀ := P.m.factorization q₀
          let K' := nonGeneratorExcess P q₀
          let g := eulerGeneratorCofactor P q₀
          (¬ (2 * e₀ + 1).Prime → 15 ≤ 2 * e₀ + 1 → (radical n) ^ 2 < n) ∧
          (e₀ = 4 → (radical n) ^ 2 < 2 * n ∧
            ((∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n) ∧
            (15 ≤ omega n → (radical n) ^ 2 < n)) ∧
          (q₀ % 3 = 2 →
            (3 ≤ e₀ ∨ (e₀ = 2 ∧ 1 ≤ (P.s * P.v ^ 2).factorization q₀)) → (radical n) ^ 2 < n) ∧
          (2 ≤ (P.s * P.v ^ 2).factorization q₀ → (radical n) ^ 2 < n) ∧
          (q₀ ^ 2 ∣ P.s * P.v ^ 2 → 3 ≤ K' → (radical n) ^ 2 < n) ∧
          (q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n) ∧
          ((q₀ = P.m.minFac ∨ q₀ = 3) →
            (∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n)) ∧
        (n ≤ (radical n) ^ 2 →
          P.α = 1 ∧
          n ≤ P.p ^ 2 * (nthLargestPrimeFactor P.m 1) ^ (2 * omega P.m) ∧
          n.minFac ^ (13 * omega P.m) ≤ P.p ^ 19 * n.minFac ^ 64 ∧
          (13 : ℝ) * (omega P.m : ℝ) ≤ 19 * (Real.log (P.p : ℝ) / Real.log (n.minFac : ℝ)) + 64 ∧
          Real.log (n : ℝ) ≤ 2 * Real.log (P.p : ℝ) +
            ((38 : ℝ) / 13 * (Real.log (P.p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
              Real.log (nthLargestPrimeFactor P.m 1 : ℝ) ∧
          (P.p = nthLargestPrimeFactor n 1 →
            Real.sqrt ((13 : ℝ) / 38 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤
              Real.log (P.p : ℝ) + 3 * Real.log (n.minFac : ℝ)))) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), P.α = 1 →
        ∀ (A B δ γ : ℝ), 0 < A → 0 < B →
          (P.p : ℝ) ≤ A * (n : ℝ) ^ δ →
          B * (n : ℝ) ^ (γ + δ / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
          (radical n : ℝ) ≤ (Real.sqrt A / B) * (n : ℝ) ^ (1 / 2 - γ)) ∧
      (∀ (n r : ℕ) (P : OddPerfectParams n) (S : Finset ℕ),
        S ⊆ P.m.primeFactors → S.Nonempty →
        ∀ (q : Fin r → ℕ), Function.Injective q → Finset.image q Finset.univ = S →
          let a : Fin r → ℕ := fun _ ↦ 1
          let b : Fin r → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * P.m.factorization (q i)))
          let c : Fin r → ℕ := fun i ↦ (q i) ^ (2 * P.m.factorization (q i) + 1)
          let PiM : ℕ := ∏ y ∈ S, y ^ (2 * P.m.factorization y + 1)
          (∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) ∧
          ∏ i : Fin r, c i = PiM ∧
          radical (∏ i : Fin r, a i * b i * c i) *
              (∏ x ∈ S.filter (fun x ↦ 1 ≤ layeredInMult P S x), x ^ (layeredInMult P S x - 1)) <
            PiM * (∏ x ∈ S.filter (fun x ↦ layeredInMult P S x = 0), x))) ∧
    -- (3) Front 2B: Complete unconditional 1-restrained structure, bounded-v3 finiteness, factorial LB, alpha=5 no-preimage-in-v & Fermat q0=3
    ((∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        let e₃ := P.m.factorization 3
        2 ≤ e₃ ∧ P.p % 12 = 1 ∧ 13 ≤ P.p ∧
        3 ∣ P.u ∧ 9 ∣ P.index ∧
        (σ 1 (P.p ^ P.α)).factorization 3 = (P.α + 1).factorization 3 ∧
        (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - (P.α + 1).factorization 3 ∧
        2 ≤ (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card ∧
        (P.α + 1).factorization 3 ≤ 2 * e₃ - 2 ∧
        (3 ∣ P.v ↔ 9 ∣ P.α + 1) ∧
        (∀ q : ℕ, q.Prime → q ≠ 3 →
          P.v.factorization q ≤ 1 ∧ (P.s.factorization q = 0 ∨ P.v.factorization q = 0))) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        ¬ (9 ∣ P.α + 1) →
        let e₃ := P.m.factorization 3
        2 ≤ e₃ ∧ ¬ (3 ∣ P.v) ∧
        Squarefree P.v ∧ Nat.Coprime P.s P.v ∧ Squarefree (P.s * P.v) ∧
        3 ^ (e₃ - 1) ∣ P.u ∧
        (σ 1 (P.p ^ P.α)).factorization 3 = P.s.factorization 3 ∧
        (σ 1 (P.p ^ P.α)).factorization 3 ≤ 1 ∧
        (3 ∣ P.α + 1 → P.p % 12 = 1 ∧ 3 ∣ P.s) ∧
        (P.α = 1 → ¬ (9 ∣ P.p + 1)) ∧
        (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 2 * e₃ - P.s.factorization 3 ∧
        2 * e₃ + 1 ≤ omega n) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        let e₃ := P.m.factorization 3
        3 * omega n ≤ 8 * e₃ + 4 * P.α + 5 ∧
        (P.α = 1 → 3 * omega n ≤ 8 * e₃ + 9 ∧ omega n ≤ 6 * e₃ + 3) ∧
        (P.p % 3 = 2 → omega n ≤ 6 * e₃ + 2)) ∧
      (∀ V : ℕ,
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧ n.factorization 3 ≤ V ∧
          ∃ P : OddPerfectParams n, P.α = 1 ∨ P.p % 3 = 2}.Finite) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        let e₃ := P.m.factorization 3
        let M := 2 * e₃ - (P.α + 1).factorization 3
        3 ^ (2 * e₃) * (6 ^ M * Nat.factorial M) ^ 2 ≤ n ∧
        (¬ (9 ∣ P.α + 1) → 3 ^ (2 * e₃) * (6 ^ (2 * e₃ - 1) * Nat.factorial (2 * e₃ - 1)) ^ 2 ≤ n)) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        P.α = 5 →
        (∀ q ∈ eulerPreimages P, ¬ (q ∣ P.v)) ∧
        Nat.Coprime (∏ q ∈ eulerPreimages P, q) P.v ∧
        P.p % 12 = 1 ∧ 13 ≤ P.p ∧
        3 ∣ P.s ∧ 3 ∣ P.u ∧ ¬ (3 ∣ P.v) ∧
        Squarefree P.v ∧ Nat.Coprime P.s P.v ∧ Squarefree (P.s * P.v) ∧
        (∀ q ∈ eulerPreimages P, q ≠ 3 →
          P.m.factorization q = 1 ∧
          ((q ∣ P.s ∧ ¬ (q ∣ P.u)) ∨ (q ∣ P.u ∧ ¬ (q ∣ P.s))))) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n → IsOneRestrained n → ∀ (P : OddPerfectParams n),
          P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
          (P.p : ℝ) ≤ C * (n : ℝ) ^ δ ∧
          ∀ (B γ : ℝ), 0 < B →
            B * (n : ℝ) ^ (γ + δ / 2) ≤ (3 : ℝ) ^ (P.m.factorization 3 - 1) →
            (radical n : ℝ) ≤ (Real.sqrt C / B) * (n : ℝ) ^ (1 / 2 - γ))) ∧
    -- (4) Front 6A & 1A: Unconditional Phi5=y^2, universal f-congruence, q0%3=2 radical & 4/13, Fermat q0 sub-poly & Top-Prime atlas
    ((∀ r y : ℕ, 1 ≤ r → (r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = y ^ 2 ↔ r = 3 ∧ y = 11)) ∧
      (∀ (n q₀ f : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        f ≤ 2 * P.m.factorization q₀ → q₀ ^ f ∣ P.p + 1 →
        q₀ ^ f + 1 ≤ (q₀ - 1) * (σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p)) ∧
      (∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ % 3 = 2 →
        let e := P.m.factorization q₀
        let f := ((P.p + 1) / 2).factorization q₀
        (∀ r ∈ P.m.primeFactors, r ≠ q₀ → q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
          2 ≤ P.m.factorization r) ∧
        (3 ≤ e → (radical n) ^ 2 < n) ∧
        (e = 2 → 11 ≤ q₀ ∧ (1 ≤ f → (radical n) ^ 2 < n) ∧
          (f = 0 → 50 * (radical n) ^ 4 < 121 * n ^ 2)) ∧
        (e = 1 → 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 ∧
          3 ^ 25 * (radical n) ^ 100 < 20 ^ 25 * n ^ 58 ∧
          P.p ^ 13 < 6561 * n ^ 4)) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α →
        P.p ^ 5 < n ∧ (radical n) ^ 2 < n ∧
        (nthLargestPrimeFactor n 1 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            ∀ s : ℕ, q₀ - 1 = 2 ^ s →
            (P.p : ℝ) ≤ C * (n : ℝ) ^ δ)) ∧
    -- (5) Front 3A, 4A & 7A: Lock B QR square-jump, anti-IMP-12 refutation, Vojta-excess geometry, Lock C pure-Nat & prime-product certs
    (((∀ (n : ℕ) (P : OddPerfectParams n),
          (P.m / radical P.m) ∣ P.u * Nat.gcd P.s P.v * (P.v / radical P.v) ∧
          (P.m < P.p ^ P.α → 2 * (P.m / radical P.m) < 4 * eulerVsq P)) ∧
        (∀ p q e : ℕ, p.Prime → Odd p → q.Prime → 7 < q → 1 ≤ e →
          p ∣ σ 1 (q ^ (2 * e)) → (q ^ 2 ∣ p ^ 2 + p + 1 ∨ q ^ 2 ∣ p ^ 2 - p + 1) →
          q ≤ σ 1 (q ^ (2 * e)) / p) ∧
        (∀ p q : ℕ, p.Prime → p % 4 = 1 → q.Prime → Odd q → q ≠ p →
          p ∣ q ^ 2 + q + 1 → ¬ (q ^ 2 ∣ σ 1 (p ^ 5))) ∧
        (∀ (n q : ℕ), Odd n → ∀ P : OddPerfectParams n, P.α = 5 →
          q ∈ eulerPreimages P → P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
      ((¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt) ∧
        (∀ (M : ℕ) (C : ℝ), 0 < C →
          ∃ (a b c : Fin 2 → ℕ),
            (∀ i, 0 < a i ∧ a i = 1) ∧ (∀ i, 0 < b i) ∧ (∀ i, a i + b i = c i) ∧
            (∀ i, Nat.Coprime (a i) (b i)) ∧ (∀ i, ∃ u : ℕ, c i = u ^ 2) ∧
            ¬ IsMinimalExceptional2 M (fun i ↦ (a i : ℚ) / (c i : ℚ)) ∧
            C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ) <
              (∏ i : Fin 2, (c i : ℝ)) ^ (5 / 6 : ℝ)) ∧
        (∀ (e : ℕ), 1 ≤ e → ∀ (k : ℚ), 0 < k →
          (let σP : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e + 1), Polynomial.X ^ i
           let B : Polynomial ℚ := Polynomial.X * (Polynomial.X - 1) * σP * (σP + Polynomial.C k)
           Squarefree B ∧ B.natDegree = 4 * e + 2) ∧
          ∀ η : ℝ, 0 < η → ¬ InVojtaBox η (4 * e + 1) 0 (4 * e + 3)) ∧
        (∀ (e₁ e₀ c₁ : ℕ), 1 ≤ e₁ → 1 ≤ e₀ → 1 ≤ c₁ →
          let σ₁ : Polynomial ℚ := ∑ i ∈ Finset.range (2 * e₁ + 1), Polynomial.X ^ i
          (σ₁.eval 0 = (c₁ : ℚ) ↔ c₁ = 1) ∧
          (σ₁.eval 1 = (c₁ : ℚ) ↔ c₁ = 2 * e₁ + 1) ∧
          (c₁ ≠ 1 → c₁ ≠ 2 * e₁ + 1 →
            ∀ η : ℝ, 0 < η → ¬ InVojtaBox η (8 * e₁ * e₀ + 4 * e₁ + 1) 0 (8 * e₁ * e₀ + 4 * e₁ + 3)) ∧
          ((c₁ = 1 ∨ c₁ = 2 * e₁ + 1) →
            ∀ η : ℝ, 0 < η → η ≤ 1 / (8 * e₁ * e₀ + 4 * e₁ + 1 : ℝ) →
              InVojtaBox η (8 * e₁ * e₀ + 4 * e₁ + 1) 0 (8 * e₁ * e₀ + 4 * e₁ + 2))) ∧
        (∀ (n q₁ q₂ q₀ : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          P.α = 1 → q₁ < q₂ → q₂ < q₀ →
          P.index.primeFactors = {q₁, q₂, q₀} →
          q₀ ∈ P.m.primeFactors →
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          P.m.factorization q₀ = 3 →
          q₂ ∣ eulerGeneratorCofactor P q₀ →
          q₂ % 7 = 1 →
          (P.m.factorization q₂ = 1 ∨ P.m.factorization q₂ = 2) →
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1 →
          (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 →
          1 ≤ (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ →
          ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
          (2 * P.m.factorization q₁ + 1).Prime ∧
          ∃ c₂ : ℕ, 1 ≤ c₂ ∧ c₂ ≤ 2 * P.m.factorization q₂ ∧
            eulerGeneratorCofactor P q₀ = q₂ ^ c₂)) ∧
      (∀ M : ℕ, 0 < M →
        4 ^ (3 * omega M) ≤ 1420 ^ 3 * M ∧
        5 ^ (3 * omega M) ≤ 294551 ^ 3 * M ∧
        8 ^ (2 * omega M) ≤ 52601 ^ 2 * M)) := by
  refine ⟨⟨odd_perfect_radical_pow_72_lt_pow_43,
      perfect_radical_pow_72_lt_pow_43_of_gt_8128,
      perfect_radical_pow_72_lt_two_pow_75_mul_pow_43,
      odd_perfect_radical_43_72_beats_49_82_and_taylor⟩,
    ⟨fun _ _ hodd hperf P hα1 hq₀ hp_dvd ha2 ↦
        odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2,
      fun _ hodd hperf P ↦ odd_perfect_tier_C_unconditional_atlas hodd hperf P,
      fun _ P hα1 _ _ _ _ hA hB hP1 hK ↦ opn_tier_D_of_P1_subpoly_and_K_rpow P hα1 hA hB hP1 hK,
      fun _ _ P S hS_sub hS_ne q hq_inj hq_img ↦
        pure_m_joint_radical_lt P S hS_sub hS_ne q hq_inj hq_img⟩,
    ⟨one_restrained_three_structure_all_alpha,
      one_restrained_three_not_dvd_v,
      one_restrained_omega_pinch_unconditional,
      one_restrained_bounded_v3_finite_unconditional,
      fun n P hodd hperf h1 ↦
        ⟨(one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1).1,
         (one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1).2.1⟩,
      one_restrained_alpha_five_no_preimage_dvd_v,
      one_restrained_q0_three_unconditional_tier_D⟩,
    ⟨phi5_eq_sq_iff,
      fun _ _ _ hodd hperf P hα1 hq₀ hp_dvd hf hqf ↦
        universal_f_congruence_k_lb hodd hperf P hα1 hq₀ hp_dvd hf hqf,
      fun _ _ hodd hperf P hα1 hq₀ hp_dvd hmod2 ↦ by
        obtain ⟨h1, h2, h3, h4⟩ :=
          alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀ hp_dvd hmod2
        exact ⟨h1, h2, h3, fun he1 ↦
          ⟨(h4 he1).1, (h4 he1).2,
           alpha_one_e1_q0_mod3_eq2_four_thirteenths hodd hperf P hα1 hq₀ he1 hp_dvd hmod2⟩⟩,
      top_prime_sub_cubic_unconditional_atlas.1,
      opn_fermat_q0_euler_prime_subpoly_unconditional⟩,
    ⟨⟨fun _ P ↦ radical_quotient_m_dvd_u_gcd_Kv P,
        fun _ _ _ hp hpo hq hq7 he hdvd hq2 ↦
          quadratic_reciprocity_sq_jump_general_e hp hpo hq hq7 he hdvd hq2,
        fun _ _ hp hp4 hq hqo hqp hdvd ↦
          sigma_p5_not_dvd_sq_of_dvd_phi3_unconditional hp hp4 hq hqo hqp hdvd,
        fun _ _ hodd P hα5 hq he1 ↦
          alpha_five_e1_preimage_not_dvd_v hodd P hα5 hq he1⟩,
      ⟨not_minimalJointRadicalException2_and_3,
        chebyshev_unit_square_counterexample_not_minimal2,
        opn_curve_W_ek_zero_vojta_excess,
        opn_chain_dim3_vojta_excess_dichotomy,
        fun _ _ _ _ hodd hperf P hα1 hq₁₂ hq₂₀ hpf hq₀ hp_dvd he3 hq₂g hq₂7 he₂ ha₀ ha₂ hb₁ ↦
          e0_three_qmax_a2_zero_not_q1_dvd_g_pure_nat hodd hperf P hα1 hq₁₂ hq₂₀ hpf hq₀
            hp_dvd he3 hq₂g hq₂7 he₂ ha₀ ha₂ hb₁⟩,
      fun _ hM ↦ ⟨pow_four_omega_cube_le_cert hM,
        pow_five_omega_cube_le_cert hM, pow_eight_omega_sq_le_cert hM⟩⟩⟩

/-- **[Part M — Grand Attack Conditional Master Synthesis (Explicit Hypotheses, Zero Global Axioms)]**:
Consolidates every new conditional theorem proved across the Grand Attack campaign across all
major explicit hypotheses (`EffectiveABC`, `FourTermABC`, `JointRadicalBound`, `BakerExplicitABC`,
`OchemRao`, `Pasten`, `GRH`/`ERH`, `SuperNorton`, `ZeroOmegaSelberg`, `OchemZelinsky`):
1. **0-`Poly` `EffectiveABC` Tightened Flat Locks & Top-Prime Sub-Cubic Atlas + `9/29` Isolation**
   (`FlatLocksTightenedZeroPolyAndJRB`, `LockCOmegaThreeZeroPolyClosure`,
   `OneRestrainedAndTopPrimeCoupling`, `OneRestrainedCompleteAttack`);
2. **`EffectiveABC` + `OchemRao` (`10^2200`) & `FourTermABC` Direct Impossibilities**
   (`FlatLocksTightenedZeroPolyAndJRB`, `Voie5BakerSharpBridge`);
3. **`BakerExplicitABC` + `OchemRao` Direct Impossibilities** (`Voie5BakerOchemImpossibilities`);
4. **`JointRadicalBound` (`JRB`) Unified Structural Master, 5 Smoothness Regimes, `T(q₀)` Cofactor,
   `k`-Restrained Finiteness, `1`-Restrained Lock B & Zero-`abc` Tier C `P₁(m) > p` Explosion**
   (`FlatLocksTightenedZeroPolyAndJRB`, `OneRestrainedAndTopPrimeCoupling`,
   `GrandCouplingSmoothnessSelberg`, `OneRestrainedCompleteAttack`,
   `RadicalTierCConditionalCorridor`);
5. **Minimal Surviving Tier C Corridor, `ZeroOmegaSelberg` × `abc`, `GRH`/`ERH`, `Pasten` × `43/72`
   Global Radical Sandwich & `OchemZelinsky` `10^(503·10^9)`**
   (`RadicalTierCConditionalCorridor`, `GrandCouplingSmoothnessSelberg`,
   `Voie5BakerOchemImpossibilities`, `SuperNortonPastenCoupling`, `OneRestrainedCompleteAttack`). -/
theorem odd_perfect_grand_attack_conditional_master :
    -- (1) 0-Poly EffectiveABC: Lock B tightened, Lock C omega(d)=3 tightened + Granville Phi5+1,
    --     Top-Prime sub-cubic atlas + 9/29 residual isolation, 1-restrained EffectiveABC coupling
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
      -- (1a) Lock B 0-Poly tightened master
      ((∀ (n : ℕ) (P : OddPerfectParams n),
          5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 →
          (P.p : ℝ) ^ (93 * P.α - 392) < K (1 / 96) ^ 384 ∧ (n : ℝ) < K (1 / 96) ^ 79) ∧
        (∀ (a b R S n : ℕ) (P : OddPerfectParams n),
          Odd n → ResLockBAlpha5 a b R S n P → K (1 / 96) ^ 209 ≤ (n : ℝ) →
          P.p % 12 = 1 ∧
          4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
          (∀ q ∈ eulerPreimages P,
            eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
            (P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
          1 ≤ (eulerPreimagesSqfreeS P).card ∧
          (2 * eulerPreimagesValSum P
                ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.u)) +
              eulerPreimagesValSum P
                ((eulerPreimages P).filter (fun q ↦ 2 ≤ P.m.factorization q)) ≤ 4) ∧
          ((eulerPreimages P).card = 4 →
            ∃ q₁ ∈ eulerPreimages P,
              (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization P.p = 2 ∧
              q₁ ∣ P.u ∧ (P.m.factorization q₁ = 1 ∨ P.m.factorization q₁ = 2) ∧
              ∀ q ∈ (eulerPreimages P).erase q₁,
                (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∧
                P.m.factorization q = 1 ∧ q ∣ P.s ∧ ¬ (q ∣ P.u) ∧ ¬ (q ∣ P.v))) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ B : ℝ, 0 < B ∧
            ∀ (n : ℕ) (P : OddPerfectParams n),
              5 ≤ P.α → P.m < P.p ^ P.α → B ≤ (n : ℝ) →
              (eulerPreimagesValSum P (eulerPreimages P \ eulerPreimagesSqfreeS P) : ℝ) ≤
                ε * (P.α : ℝ) + 7 ∧
              (1 - ε) * (P.α : ℝ) - 7 ≤
                (eulerPreimagesValSum P (eulerPreimagesSqfreeS P) : ℝ)) ∧
        (∀ α₀ : ℕ, 5 ≤ α₀ →
          ∃ B : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n),
            Odd n → P.α = α₀ → P.m < P.p ^ P.α → B ≤ n →
            eulerPreimagesSurplus P = ∅)) ∧
      -- (1b) Lock C omega(d)=3 0-Poly tightened master + Granville Belyi-abc on Phi5(q)+1
      ((∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 3 ≤ q →
          (q : ℝ) ^ (3 - δ) < C * (radical (q ^ 4 + q ^ 3 + q ^ 2 + q + 2) : ℝ)) ∧
        (∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
          ∀ (P : OddPerfectParams n) (q₀ : ℕ),
            ResLockCOmegaGe3G1 R K_d M n P q₀ →
            omega P.index = 3 → B ≤ n →
            ∃ q ∈ P.index.primeFactors, q₀ < q) ∧
        (∀ δ : ℝ, 0 < δ →
          ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
              P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
              P.m.factorization q₀ = 2 → eulerGeneratorCofactor P q₀ = 1 →
              (radical n : ℝ) ≤ A * (n : ℝ) ^ (4 / 7 + δ)) ∧
        (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → ∀ (q₁ q₂ q₀ : ℕ), q₁ < q₂ → q₂ < q₀ →
            P.index.primeFactors = {q₁, q₂, q₀} →
            q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            P.m.factorization q₀ = 3 →
            1 ≤ (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ →
            n < B) ∧
        (∀ B₀ : ℕ, ∃ B : ℕ, ∀ (R K_d M n : ℕ), Odd n → Nat.Perfect n →
          ∀ (P : OddPerfectParams n) (q₀ : ℕ),
            ResLockCOmegaGe3GGt1 R K_d M n P q₀ →
            omega P.index = 3 →
            (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
            P.m.factorization q₀ = 3 → B ≤ n →
            ∃ q₁ q₂ : ℕ, q₁ < q₂ ∧ q₂ < q₀ ∧ P.index.primeFactors = {q₁, q₂, q₀} ∧
              B₀ < (σ 1 (q₂ ^ (2 * P.m.factorization q₂))).factorization q₁ ∧
              B₀ < P.m.factorization q₁ ∧
              (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₂ = 0 ∧
              ¬ (q₁ ∣ eulerGeneratorCofactor P q₀) ∧
              (2 * P.m.factorization q₁ + 1).Prime ∧
              ((P.m.factorization q₂ = 1 ∧
                  (eulerGeneratorCofactor P q₀ = q₂ ∨ eulerGeneratorCofactor P q₀ = q₂ ^ 2)) ∨
               (P.m.factorization q₂ = 2 ∧
                  eulerGeneratorCofactor P q₀ = q₂ ^ 4 ∧
                  ¬ (q₀ ∣ P.s * P.v ^ 2) ∧ ¬ (q₂ ∣ P.s * P.v ^ 2) ∧ (P.s = 1 ∨ P.s = q₁))))) ∧
      -- (1c) Top-Prime 0-Poly sub-cubic rupture (9/29, 47/157, 8/25, Pell-7 3/10, fixed q0 1/4+eps & 1/6+delta) + 9/29 residual isolation
      ((∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          3 ≤ P.m.factorization q₀ →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ)) ∧
        (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          q₀ % 3 = 2 → P.m.factorization q₀ = 2 →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C' * (n : ℝ) ^ (47 / 157 : ℝ)) ∧
        (∃ C8 : ℝ, 0 < C8 ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          q₀ % 3 = 2 →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C8 * (n : ℝ) ^ (8 / 25 : ℝ)) ∧
        (∃ C7 : ℕ, 0 < C7 ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → 7 ∈ P.m.primeFactors → P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7)) →
          P.p ^ 10 < C7 * n ^ 3) ∧
        (∀ (Q₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
          (∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            q₀ ≤ Q₀ →
            (P.p : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε)) ∧
            (nthLargestPrimeFactor n 1 : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε))) ∧
          (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            q₀ ≤ Q₀ → q₀ % 3 = 2 →
            (P.p : ℝ) < C' * (n : ℝ) ^ ((2 + 2 * ε) / (9 + 5 * ε)))) ∧
        (∀ (q₀ : ℕ), q₀.Prime → q₀ % 3 = 2 → ∀ (δ : ℝ), 0 < δ → δ < 1 →
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
            (P.p : ℝ) ^ (6 - δ) < C * (n : ℝ)) ∧
        (∀ Q₀ : ℕ, ∃ C : ℝ, 0 < C ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) ∨
            (nthLargestPrimeFactor n 1 = P.p ∧
              P.α = 1 ∧
              (eulerPreimages P).Nonempty ∧
              ∀ q₀ ∈ eulerPreimages P,
                Q₀ < q₀ ∧ q₀ % 3 = 1 ∧ q₀ ≠ 7 ∧
                (∀ s : ℕ, q₀ - 1 ≠ 2 ^ s) ∧
                (P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2)))) ∧
      -- (1d) 1-Restrained EffectiveABC coupling (all-alpha bounded-v3 finiteness, repunit v-bound & Lock B)
      ((∀ V : ℕ,
          {n : ℕ | Odd n ∧ Nat.Perfect n ∧ IsOneRestrained n ∧ n.factorization 3 ≤ V}.Finite) ∧
        (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
          P.α = 1 → P.p ∣ σ 1 (3 ^ n.factorization 3) → n ≤ (radical n) ^ 2 →
          8 < n.factorization 3 → ∀ ε : ℝ, 0 < ε →
          (P.v : ℝ) ^ (1 + ε) < K ε * (3 / 2 : ℝ) ^ (1 + ε) * (2 * (P.p : ℝ) + 2) ^ ε) ∧
        (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
          5 ≤ P.α → P.m < P.p ^ P.α →
          (3 : ℝ) ^ (97 * (P.m.factorization 3 - 1)) <
            (2 : ℝ) ^ 97 * K (1 / 96) ^ 96 * (P.p : ℝ) ^ (P.α + 98)))) ∧
    -- (2) EffectiveABC + Ochem-Rao (10^2200) & FourTermABC Direct Impossibilities
    ((∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K → OchemRaoUpdatedLowerBoundStmt →
        (K (1 / 96) ≤ (10 : ℝ) ^ 27 →
          ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
            5 ≤ P.α → P.m < P.p ^ P.α → P.p % 3 = 2 → False) ∧
        (∀ (a b R S n : ℕ), Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
          (ResLockBAlpha5 a b R S n P →
            (∃ q ∈ eulerPreimages P, 3 ≤ eulerPreimageOrderQuot P q) →
            K (1 / 96) ≤ (10 : ℝ) ^ 43 → False) ∧
          (ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 3 →
            K (1 / 96) ≤ (10 : ℝ) ^ 32 → False) ∧
          (ResLockBAlpha5 a b R S n P → Nat.Coprime (P.p - 1) 105 →
            K (1 / 96) ≤ (10 : ℝ) ^ 7 → False) ∧
          (ResLockBAlpha5 a b R S n P → K (1 / 96) ≤ (10 : ℝ) ^ 10 →
            P.p % 12 = 1 ∧ 4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5 ∧
            (∀ q ∈ eulerPreimages P,
              eulerPreimageOrderQuot P q = 1 ∧ eulerPreimageLiftVal P q = 0 ∧
              (P.m.factorization q = 1 → ¬ (q ∣ P.v))) ∧
            1 ≤ (eulerPreimagesSqfreeS P).card))) ∧
      (OchemRaoUpdatedLowerBoundStmt →
        ∀ K4 : ℝ → ℝ, FourTermABCConjectureStmt K4 → K4 (1 / 22) ≤ (10 : ℝ) ^ 22 →
          GoalAlphaOneDrisNarrowBandImpossibleStmt)) ∧
    -- (3) BakerExplicitABC + Ochem-Rao Direct Impossibilities (Dris Method 1C, Lock B, 3 ∤ n Tier C & bounded rad(d))
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ((OchemRaoLowerBoundStmt → C ≤ (10 : ℝ) ^ 67 →
          ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → False) ∧
        (OchemRaoUpdatedLowerBoundStmt → C ≤ (10 : ℝ) ^ 100 →
          ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → False)) ∧
      ((∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 9 ≤ P.α →
          (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) <
            20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) ∧
        (OchemRaoUpdatedLowerBoundStmt → C ≤ (10 : ℝ) ^ 10 →
          ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
            ((13 ≤ P.α → P.s ≤ 10 ^ 71 → False) ∧ (17 ≤ P.α → P.s ≤ 10 ^ 107 → False))) ∧
        (OchemRaoUpdatedLowerBoundStmt →
          ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
            ((P.α = 13 → P.s ≤ P.p → C ≤ (10 : ℝ) ^ 21 → False) ∧
             (P.α = 17 → P.s ≤ P.p ^ 2 → C ≤ (10 : ℝ) ^ 25 → False) ∧
             (P.α = 21 → P.s ≤ P.p ^ 3 → C ≤ (10 : ℝ) ^ 28 → False) ∧
             (P.α = 41 → P.s ≤ P.p ^ 8 → C ≤ (10 : ℝ) ^ 33 → False)))) ∧
      (OchemRaoUpdatedLowerBoundStmt →
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ¬ (3 ∣ n) → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          q₀ % 3 = 2 → n ≤ (radical n) ^ 2 →
          (18 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 20 → False) ∧
          (20 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 42 → False) ∧
          (29 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 107 → False)) ∧
      (OchemRaoUpdatedLowerBoundStmt →
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          ¬ (q₀ ∣ P.s * P.v ^ 2) →
          (omega n ≤ 10 → omega P.index = 2 → radical P.index ≤ 1000 → C ≤ 11 → False) ∧
          (omega n ≤ 10 → omega P.index = 3 → radical P.index ≤ 500 → C ≤ 5 → False) ∧
          (omega n ≤ 12 → omega P.index = 2 → radical P.index ≤ 21 → C ≤ 4 → False))) ∧
    -- (4) JointRadicalBound (JRB) Unified Masters: Grand Structural, 5 Smoothness Regimes,
    --     High-v_{q0}(h), T(q0) Cofactor, k-Restrained Finiteness, 1-Restrained Lock B & Zero-abc Tier C Explosion
    (JointRadicalBoundStmt →
      (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → ∀ (δ : ℝ), 0 < δ → ∀ (K₀ : ℕ),
        (¬ MinimalJointRadicalException2Stmt ∧ ¬ MinimalJointRadicalException3Stmt) ∧
        ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ) (B : ℕ),
          (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            (((P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
                ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
              (5 ≤ P.α →
                (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
                (1 ≤ 3 * (P.α : ℝ) * (δ / 2) →
                  (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∧
              ((nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ)) ∧
              (B ≤ n → 5 ≤ P.α → P.m < P.p ^ P.α →
                K₀ < P.α ∧ K₀ < (eulerPreimagesSqfreeS P).card ∧ K₀ < omega P.s ∧
                ∀ q ∈ eulerPreimagesSqfreeS P,
                  ((σ 1 (q ^ 2)).factorization P.p : ℝ) <
                    (P.α : ℝ) / ((max (2 * K₀) 200 : ℕ) : ℝ))) ∨
            ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0) ∧
      (∀ (E₀ : ℕ), 1 ≤ E₀ → ∀ (K₀ : ℕ), 1 ≤ K₀ → ∀ (δ : ℝ), 0 < δ →
        ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
          (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            ((P.v : ℝ) ≤ A * (n : ℝ) ^ δ ∧
              (∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
              (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ) ∧
              (∀ r ∈ n.primeFactors, (r : ℝ) ≤ A * (n : ℝ) ^ (1 / 4 + δ)) ∧
              (5 ≤ P.α →
                (P.p : ℝ) ≤ A * (n : ℝ) ^ (1 / (3 * (P.α : ℝ)) + δ) ∧
                (1 ≤ 3 * (P.α : ℝ) * (δ / 2) →
                  (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∧
              (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
                P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
                P.m.factorization q₀ ≤ E₀ →
                (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
              (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
                P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
                (P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))).card ≤ K₀ →
                (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
              (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
                P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
                ∀ s : ℕ, q₀ - 1 = 2 ^ s →
                (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
              (IsOneRestrained n → P.α = 1 →
                (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∨
            ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0) ∧
      (∀ (θ : ℝ), 0 < θ → θ ≤ 1 →
        ∃ (Poly₁ : MvPolynomial (Fin 2) ℚ) (B : ℝ), Poly₁ ≠ 0 ∧ 0 < B ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
            P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
              P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
              θ * (P.m.factorization q₀ : ℝ) + 2 ≤ ((P.s * P.v ^ 2).factorization q₀ : ℝ) →
              (P.p : ℝ) < B ∨
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ 2))
                  (fun _ : Fin 1 ↦ (1 : ℚ) / ((q₀ : ℚ) ^ (2 * P.m.factorization q₀ + 1))))
                Poly₁ = 0) ∧
      (∃ (c : ℝ) (D : ℕ), 0 < c ∧
        ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), q₀.Prime →
          let T := P.m.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)))
          let b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀
          let u_fn : ℕ → ℕ := fun r ↦ σ 1 (r ^ (2 * P.m.factorization r)) / q₀ ^ b_fn r
          (T.filter (fun r ↦ (u_fn r : ℝ) < c * (q₀ : ℝ) ^ ((4 / 11 : ℝ) * (b_fn r : ℝ)))).card ≤ D) ∧
      (∀ (k V : ℕ),
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n.factorization 3 ≤ V ∧
          (n.primeFactors.filter fun q ↦
            Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ k}.Finite) ∧
      (OchemRao2014RadicalEulerPrimeStmt → ∀ W : ℕ,
        ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (cL : ℝ) (N₀ : ℕ),
          (∀ r, 1 ≤ r → r ≤ 2 ^ (2 * W + 4) - 2 → Poly r ≠ 0) ∧ 0 < cL ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ ≤ n → ∀ (P : OddPerfectParams n),
            n ≤ (radical n) ^ 2 → P.p < nthLargestPrimeFactor P.m 1 →
            (W < omega n ∧
              cL * ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ (2 * W + 2)) < (n : ℝ)) ∨
            ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (2 * W + 4) - 2 ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0)) ∧
    -- (5) Minimal Surviving Tier C Corridor, ZeroOmegaSelberg x abc, GRH/ERH, Pasten x 43/72 & Ochem-Zelinsky
    ((ABCConjectureStmt → JointRadicalBoundStmt → OchemRaoUpdatedLowerBoundStmt →
        OchemRao2014RadicalEulerPrimeStmt → SuperNortonHighExpCountStmt →
        ∀ (W : ℕ), 5 ≤ W → ∀ (δ : ℝ), 0 < δ → ∀ (M : ℝ), 0 < M →
        ∀ (e₀_a0 : ℕ), 5 ≤ e₀_a0 → ∀ (η : ℝ), 0 < η →
        ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
          (N₀ P₀ : ℕ) (A₁ A₂ A₃ C_a0 : ℝ),
          (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
          0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < C_a0 ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ < n → ∀ (P : OddPerfectParams n),
            n ≤ (radical n) ^ 2 →
            (P.α = 1 ∧ 3 ∣ n ∧ 10 ^ 60 < P.p ∧ 10 ^ 60 < nthLargestPrimeFactor n 1 ∧
              28 ≤ bigOmega (P.m / radical P.m) ∧ W < omega n ∧
              1 / (7 * δ) ≤ (P.m.primeFactors.card : ℝ) ∧
              (P₀ ≤ n.minFac → Real.exp (2 * M * (n.minFac : ℝ) ^ 2) < (P.p : ℝ)) ∧
              ((P.v : ℝ) ≤ A₁ * (n : ℝ) ^ δ ∧
                ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A₁ * (n : ℝ) ^ δ) ∧
              (∀ r ∈ n.primeFactors, (r : ℝ) ≤ A₂ * (n : ℝ) ^ (1 / 4 + δ)) ∧
              (∀ B γ : ℝ, 0 < B →
                B * (n : ℝ) ^ (γ + (1 / 4 + δ) / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
                (radical n : ℝ) ≤ (Real.sqrt A₂ / B) * (n : ℝ) ^ (1 / 2 - γ)) ∧
              (∀ A_p B δ_p γ : ℝ, 0 < A_p → 0 < B →
                (P.p : ℝ) ≤ A_p * (n : ℝ) ^ δ_p →
                B * (n : ℝ) ^ (γ + δ_p / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
                (radical n : ℝ) ≤ (Real.sqrt A_p / B) * (n : ℝ) ^ (1 / 2 - γ)) ∧
              ∃ q₀ ∈ P.m.primeFactors,
                P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
                (2 * P.m.factorization q₀ + 1).Prime ∧
                nonGeneratorExcess P q₀ < q₀ ∧
                ((q₀ = 3 ∧ IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1) ∨
                  q₀ % 3 = 1 ∨
                  (q₀ % 3 = 2 ∧ P.m.factorization q₀ ≤ 2 ∧
                    (P.m.factorization q₀ = 2 → ¬ (q₀ ∣ P.s * P.v ^ 2)))) ∧
                ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) ∧
                (P.s * P.v ^ 2).factorization q₀ ≤ 1 ∧
                (2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≤ 28 →
                  q₀ ∣ P.s * P.v ^ 2 →
                  n.minFac ^ (2 * (29 - P.m.factorization q₀)) < q₀ ∧
                  n.minFac ^ ((4 * P.m.factorization q₀ - 2) * (29 - P.m.factorization q₀)) < P.p) ∧
                (P.m.factorization q₀ = e₀_a0 → ¬ (q₀ ∣ P.s * P.v ^ 2) →
                  (P.p : ℝ) < C_a0 * (n : ℝ) ^ (1 / (4 - 4 / (e₀_a0 : ℝ)) + η)) ∧
                (P.m.factorization q₀ = 2 → eulerGeneratorCofactor P q₀ = 1 →
                  (radical n : ℝ) ≤ A₃ * (n : ℝ) ^ (4 / 7 + δ) ∧
                  (radical n : ℝ) ^ 7 ≤ A₃ ^ 7 * (n : ℝ) ^ (4 + δ))) ∨
            ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
              ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
                (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
                MvPolynomial.aeval
                  (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                    (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                  (Poly r) = 0) ∧
      ((SuperNortonHighExpCountStmt → ∀ M : ℝ, 0 < M →
          ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
            P₀ ≤ n.minFac → (P.p : ℝ) ≤ Real.exp (2 * M * (n.minFac : ℝ) ^ 2) →
            (radical n) ^ 2 < n) ∧
        (∀ (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ), ExplicitGRHSuperNortonBridgeStmt P_grh →
          ∀ (c : ℝ), 0 < c → ExplicitGRHThetaAPStmt c →
            ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
              max 18 (P_grh c 1 (3 / 2 : ℝ) (3 / 2 : ℝ)) ≤ n.minFac →
              (P.p : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) * Real.log (n.minFac : ℝ)) →
              (radical n) ^ 2 < n) ∧
        (∀ α c : ℝ, 0 < α → 0 < c → ExplicitGRHBachThetaLowerStmt α c → EffectiveLinnikERHStmt)) ∧
      (ZeroOmegaSelbergHighExpStmt → ABCConjectureStmt →
        (∀ R : ℕ, ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
          ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
            c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤
              ((P.m.primeFactors.filter
                (fun q ↦ q ^ R < radical (σ 1 (q ^ (2 * P.m.factorization q))))).card : ℝ)) ∧
        (∀ (M : ℕ) (D : ℝ), 0 < D → ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
          ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
            (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
            c * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤
              ((P.m.primeFactors.filter
                (fun q ↦ M < omega (σ 1 (q ^ (2 * P.m.factorization q))))).card : ℝ))) ∧
      (∀ C : ℝ, PastenDec2026ABCStmt C → ∀ B : ℝ, 0 < B →
        ∃ cB : ℝ, 0 < cB ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
          cB * (Real.log (n : ℝ)) ^ B ≤ (radical n : ℝ) ∧
          (radical n) ^ 72 < n ^ 43) ∧
      (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        23 * 10 ^ 9 ≤ n.factorization 3 →
        (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) ∧
        (¬ (9 ∣ P.α + 1) → 23 * 10 ^ 9 + 1 ≤ omega n) ∧
        (P.α = 1 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) → (P.p : ℝ) ^ 45 < (n : ℝ)))) := by
  refine ⟨fun K hABC ↦ ⟨lock_b_tightened_zero_poly_master K hABC,
        ⟨granville_rad_phi5_add_one_of_effective_abc K hABC,
          (lock_c_omega_three_tightened_zero_poly_master K hABC).1,
          (lock_c_omega_three_tightened_zero_poly_master K hABC).2.1,
          (lock_c_omega_three_tightened_zero_poly_master K hABC).2.2.1,
          (lock_c_omega_three_tightened_zero_poly_master K hABC).2.2.2.2⟩,
        ⟨(top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.1,
          (top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.2.1,
          (top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.2.2.1,
          (top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.2.2.2.1,
          (top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.2.2.2.2.1,
          (top_prime_sub_cubic_effective_abc_and_unconditional_atlas K hABC).2.2.2.2.2.2.2.2,
          top_prime_sub_cubic_zero_poly_residual_isolation K hABC⟩,
        ⟨one_restrained_bounded_v3_all_alpha_finite_of_effective_abc K hABC,
          fun _ P hodd hperf h1 hα1 hp_dvd hrad he8 _ hε ↦
            one_restrained_repunit_abc_v_bound K hABC P hodd hperf h1 hα1 hp_dvd hrad he8 hε,
          fun _ P hodd hperf h1 hα5 hm_lt ↦
            (one_restrained_lock_b_abc_bound K hABC P hodd hperf h1 hα5 hm_lt).2⟩⟩,
      ⟨fun K hABC hOR ↦
          ⟨lock_b_all_alpha_mod3_eq2_impossible_of_ochem_rao_abc K hABC hOR,
           fun _ _ _ _ _ hodd hperf P ↦
            ⟨(resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc K hABC hOR hodd hperf P).1,
             (resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc K hABC hOR hodd hperf P).2.2.2.2.1,
             (resLockBAlpha5_surplus_and_card4_impossible_of_ochem_rao_abc K hABC hOR hodd hperf P).2.2.2.2.2.1,
             fun hB hK10 ↦
               let h := resLockBAlpha5_full_zero_poly_struct_of_ochem_rao_abc K hABC hOR hK10 hodd hperf P hB
               ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩⟩,
        fun hOR K4 hABC4 hK4 ↦
          dris_narrow_band_impossible_of_ochem_rao_crushed.2 hOR (Or.inr (Or.inl ⟨K4, hABC4, hK4⟩))⟩,
      fun C hC hBaker ↦
        ⟨dris_narrow_band_baker_method1C_impossible C hC hBaker,
         lock_b_bounded_and_subpower_s_baker_impossible C hC hBaker,
         fun hOR n q₀ hodd hperf h3 P hα1 hq₀ hp_dvd hmod2 hfail ↦
           not_three_dvd_q0_mod3_eq2_tier_C_baker_impossible C hC hBaker hOR n q₀ hodd hperf h3 P
             hα1 hq₀ hp_dvd hmod2 hfail,
         fun hOR n q₀ hodd hperf P hα1 hq₀ hp_dvd ha0 ↦
           direct_baker_rad_d_bounded_omega_impossible C hC hBaker hOR n q₀ hodd hperf P hα1 hq₀
             hp_dvd ha0⟩,
      fun hJ ↦
        ⟨fun K hABC δ hδ K₀ ↦ odd_perfect_grand_jrb_abc_structural_master hJ K hABC δ hδ K₀,
         fun E₀ hE₀ K₀ hK₀ δ hδ ↦
           top_prime_jrb_quarter_and_five_smoothness_regimes_master hJ E₀ hE₀ K₀ hK₀ δ hδ,
         opn_alpha_one_high_vq0_h_euler_prime_bounded hJ,
         opn_T_q0_cofactor_n_free_lower hJ,
         finite_k_restrained_bounded_v3_of_jrb hJ,
         fun hORp W ↦ jrb_ochem_rao_tier_C_R_gt_p_omega_gt_any_W hJ hORp W⟩,
      ⟨fun hABC hJ hORu hORp hSN W hW δ hδ M hM e₀_a0 he₀5 η hη ↦
          odd_perfect_minimal_tier_C_corridor_master hABC hJ hORu hORp hSN W hW δ hδ M hM
            e₀_a0 he₀5 η hη,
        ⟨large_minFac_tier_C_of_super_norton_and_grh.1,
         fun _ hBridge _ hc hθ ↦ large_minFac_tier_C_of_super_norton_and_grh.2 hBridge hc hθ,
         fun _ _ hα hc hθ ↦ effectiveLinnikERH_of_bach_theta_lower hα hc hθ⟩,
        fun hSel hABC ↦
          ⟨zero_omega_selberg_abc_component_radical_explosion hSel hABC,
           fun M _ hD ↦ zero_omega_selberg_abc_spread_degree_dichotomy hSel hABC M hD⟩,
        fun _ hPasten _ hB ↦ by
          obtain ⟨cB, hcB, hbd⟩ := opn_global_radical_superpoly_of_pasten_dec2026 hPasten hB
          exact ⟨cB, hcB, fun n hodd hperf ↦
            ⟨(hbd n hodd hperf).1, odd_perfect_radical_pow_72_lt_pow_43 n hodd hperf⟩⟩,
        fun n P hodd hperf h1 hv3 ↦
          (one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1).2.2 hv3⟩⟩

/-- **[Part N — Grand Attack Unified Anti-*Spoof* & Sharpness Filter (`100% ℕ`)]**:
Symbolically certifies on Descartes' odd spoof (`198585576189 = 22021 · 3003² = 3²·7²·11²·13²·22021`,
`rad = 3480477`, `K_spoof = 1`, `IsOneRestrained`, `< 10^12 < 10^1500 < 10^2200`) and concrete
sharpness witnesses (`n = 8128, 6, 496` for `43/72`, `(19, 7)` for `p % 4 = 1`, `1093`/`19531`
for Lock C `e₀ = 3`, `Φ₅(3) = 11²`, `Φ₅(7) = 2801`, Pell-313 `313² + 313 + 1 = 3·181²`, and
exact arithmetic certificates) that every Grand Attack theorem genuinely separates odd perfect
numbers from spoofs (`IMP-02`). -/
theorem descartesSpoof_grand_attack_master_filter :
    -- (1) Descartes spoof core + 43/72 anti-spoof & exact even-perfect sharpness witnesses
    ((let N := (spoofValue descartesSpoof).natAbs
      let F : ℕ := 22021 * 3003
      (IsSpoofPerfect descartesSpoof ∧
        N = 198585576189 ∧ radical N = 3480477 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N) ∧
      (10 ^ 77 * N ^ 43 < F ^ 72 ∧ 10 ^ 87 * N ^ 49 < F ^ 82 ∧ 10 ^ 129 * N ^ 73 < F ^ 122) ∧
      (10 ^ 14 * (radical N) ^ 72 < N ^ 43 ∧ (radical N) ^ 72 < N ^ 43)) ∧
      ((Nat.Perfect 8128 ∧ radical 8128 = 254 ∧ 8128 ^ 43 ≤ (radical 8128) ^ 72) ∧
       (Nat.Perfect 6 ∧ radical 6 = 6 ∧ 2 ^ 74 * 6 ^ 43 ≤ (radical 6) ^ 72) ∧
       (Nat.Perfect 496 ∧ radical 496 = 62 ∧ 496 ^ 43 ≤ (radical 496) ^ 72))) ∧
    -- (2) Tier C, 1-restrained, Top-Prime & Ochem-Rao spoof separation
    (198585576189 = 22021 * 3003 ^ 2 ∧
      22021 = 19 ^ 2 * 61 ∧
      3003 / radical 3003 = 1 ∧
      198585576189 < (radical 198585576189) ^ 2 ∧
      3 * 198585576189 < 22021 ^ 3 ∧
      IsOneRestrained 198585576189 ∧
      (198585576189 : ℕ).minFac = 3 ∧
      (198585576189 : ℕ).factorization 3 = 2 ∧
      ((198585576189 : ℕ).primeFactors.filter fun r ↦ r ≠ 61 ∧ r % 3 = 1).card = 3 ∧
      198585576189 < 10 ^ 12 ∧ 10 ^ 12 < 10 ^ 1500 ∧ 10 ^ 1500 < 10 ^ 2200) ∧
    -- (3) Lock B, Lock C & Top-Prime sharpness witnesses and arithmetic certificates
    ((Nat.Prime 19 ∧ 19 % 4 = 3 ∧ 19 ∣ 7 ^ 2 + 7 + 1 ∧ 7 ^ 2 ∣ σ 1 (19 ^ 5)) ∧
      (Nat.Prime 1093 ∧ 1093 = ∑ i ∈ Finset.range 7, 3 ^ i) ∧
      (Nat.Prime 19531 ∧ 19531 = ∑ i ∈ Finset.range 7, 5 ^ i) ∧
      (∀ m : ℕ, (2 ^ (6 * m + 1) + 1) % 9 = 3) ∧
      (3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 ∧ Nat.Prime 2801 ∧
        7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801) ∧
      (Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
      (79 * 27 ≤ 2200 ∧ 51 * 43 ≤ 2200 ∧ 209 * 10 ≤ 2200) ∧
      (5 * 97 - 4 * 103 = 73 ∧ 15 * 384 ≤ 79 * 73) ∧
      (3 * 97 - 2 * 103 = 85 ∧ 15 * 289 = 51 * 85) ∧
      (97 * 194 - 315 * 51 = 2753 ∧ 15 * 38208 ≤ 209 * 2753) ∧
      (3 ^ (5 - 3) < 5 ^ 3 ∧ 13 ^ 3 < 3 ^ (13 - 3))) :=
  ⟨⟨⟨descartesSpoof_flat_locks_tightened_filter.1,
     descartesSpoof_43_72_anti_spoof_filter.2.1,
     descartesSpoof_43_72_anti_spoof_filter.2.2⟩,
    perfect_radical_43_72_sharpness_witnesses⟩,
   ⟨descartesSpoof_tier_C_corridor_filter.2.2.2.2.2.2.1,
    descartesSpoof_tier_C_corridor_filter.2.2.2.2.2.1,
    descartesSpoof_tier_C_corridor_filter.2.2.2.2.2.2.2.2.2.1,
    descartesSpoof_tier_C_corridor_filter.2.2.2.2.2.2.2.2.2.2.2.2.1,
    descartesSpoof_grand_coupling_filter.2.2.2.2.2.2.1,
    descartesSpoof_tier_C_corridor_filter.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    descartesSpoof_grand_coupling_filter.2.2.2.2.2.2.2,
    descartesSpoof_one_restrained_attack_filter.2.2.2.2.2.1,
    descartesSpoof_one_restrained_attack_filter.2.2.2.2.2.2,
    descartesSpoof_flat_locks_tightened_filter.2.1.1,
    pow_lt_pow_right₀ (by decide : 1 < 10) (by decide : 12 < 1500),
    pow_lt_pow_right₀ (by decide : 1 < 10) (by decide : 1500 < 2200)⟩,
   ⟨descartesSpoof_lockB_alpha5_complete_zero_poly_filter.2.2.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.2.1,
    descartesSpoof_lockC_omega3_zero_poly_filter.2.2.2,
    descartesSpoof_front6_filter.2.1,
    descartesSpoof_front6_filter.2.2,
    descartesSpoof_flat_locks_tightened_filter.2.2.1,
    descartesSpoof_lockB_alpha5_complete_zero_poly_filter.2.2.2.2.1,
    descartesSpoof_lockB_alpha5_complete_zero_poly_filter.2.2.2.2.2.1,
    descartesSpoof_lockB_alpha5_complete_zero_poly_filter.2.2.2.2.2.2.1,
    descartesSpoof_lockB_general_dris_filter.2.2.2.1⟩⟩

end Strategy.Proofs
