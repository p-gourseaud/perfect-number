module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.ResidualLocksTight
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.RadicalRegimeTight
public import Strategy.Proofs.RadicalRegimeEightThirteenths
public import Strategy.Proofs.RadicalRegimeOchemMaster
public import Strategy.Proofs.RadicalRegimeWorldRecord55_92
public import Strategy.Proofs.RadicalRegimeAllPerfect55_92
public import Strategy.Proofs.RadicalRegimeWorldRecord49_82
public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
public import Strategy.Proofs.RadicalRegimeNotThreeDvdNineSixteenths
public import Strategy.Proofs.RadicalRegimeH1Phi5Resultants
public import Strategy.Proofs.RadicalRegimeH1ClassicABC
public import Strategy.Proofs.RadicalWallHalfJointRadical
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockBProductMiracleAndVoletA
public import Strategy.Proofs.LockCOmegaTwoComplete
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.LockCOmegaGeThreeTight
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.LockCEoGeThreeComplete
public import Strategy.Proofs.LockCEoTwoComplete
public import Strategy.Proofs.LockCEoOneCore
public import Strategy.Proofs.LockCEoOneAllKComplete
public import Strategy.Proofs.LockCEoOneGOneVoletADeep
public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete
public import Strategy.Proofs.LockCOmegaThreeEoFourComplete
public import Strategy.Proofs.LockCOmegaThreeEoThreeAndSector2
public import Strategy.Proofs.LockCOmegaThreeEoFourAllQ0Complete
public import Strategy.Proofs.CyclotomicReciprocityAndPurePower
public import Strategy.Proofs.KanoldUniformExponents
public import Strategy.Proofs.KanoldUniformExponentsV2
public import Strategy.Proofs.KanoldUniformExponentsV3
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Unified Master Synthesis — `AssemblyStatus` (Parts 0, A, B, C & D)

Single convergence point of the `Strategy` library (zero `sorry`, zero `axiom`,
zero `native_decide`, zero `instance` [`IMP-06`], anti-`IMP-12`) consolidating all
unconditional and conditional results on the nonexistence of odd perfect numbers:

## Architecture of the 6 flat residual locks (`@[expose] structure`)

1. **`ResLockBNot3`**: `9 ≤ α`, `¬ (3 ∣ (α + 1) / 2)`, `m < p ^ α`, `p % 12 = 1` (`100%` of
   `p % 3 = 2` eliminated under *abc*), `3 ≤ |S_p| ≤ α`, `PadicDualLTECriteria`, product miracle, and
   Kanold uniform-exponent exclusions;
2. **`ResLockBAlpha5`**: `α = 5`, `m < p ^ 5`, pairs `s₁·s₂`, `s₀·s₂`, `s₀·s₁ > S`, Eisenstein
   descent, `PadicDualLTECriteria`, Candidate A (`3 ≤ |S_p| ≤ 5`, `v_p ≤ 2`, `v_p = 2 → e ≤ 2`),
   weighted score `≤ 24`, and Kanold exclusions;
3. **`ResLockBAlphaGe17`**: `17 ≤ α`, `3 ∣ (α + 1) / 2`, `m < p ^ α`, `p % 12 = 1`,
   `4 ≤ |S_p| ≤ α`, individual factors `s₀, s₁, s₂, sA, sB > S`, `sB = s₀ * s₁`, `3 ∣ s₂`,
   Eisenstein descent, `PadicDualLTECriteria`, and Kanold exclusions;
4. **`ResLockCAlphaGe5`**: `5 ≤ α`, `p ^ α < m`, `2621440 * rad(n)^8 < n^5`, `rad(n)^50 < n^31`,
   `759375 * rad(n)^5 < n^3`, `Φ₃` reciprocity, product miracle, and Kanold exclusions;
5. **`ResLockCOmegaGe3G1`**: `α = 1`, `p < m`, `3 ≤ ω(d)`, `g = 1`, `¬ IsLockCOmegaThreeCapturedV3`,
   complete closure of `ω(d) = 3 ∧ e₀ ∈ {1, 4}` (`e₀ = 1 → 4 ≤ ω(d)`, uniqueness `e₀ = 2` when
   `ω(d) = 3 ∧ q₀ = q_max`), `P.s ≠ 1`, `q₀ = 3 ∨ q₀ % 12 = 11`, and `ω(n) + Ω(g) ≤ Ω(d) + 2`;
6. **`ResLockCOmegaGe3GGt1`**: `α = 1`, `p < m`, `3 ≤ ω(d)`, `1 < g`, `¬ IsLockCOmegaThreeCapturedV3`,
   complete closure of `ω(d) = 3 ∧ e₀ ∈ {1, 4}` (`e₀ = 1 → 4 ≤ ω(d)`, `ω(d) = 3 → g ≠ 3`,
   dichotomy `e₀ ∈ {2, 3}` when `ω(d) = 3 ∧ q₀ = q_max`), and `ω(n) + Ω(g) ≤ Ω(d) + 2`.

## 8 exported master theorems

- **Part 0 (`odd_perfect_unconditional_master_summary`)**: 100% unconditional synthesis
  (`10^17 ≤ n`, `6 ≤ ω(n)`, `984555 ≤ m`, `2621440 * rad(n)^8 < n^5`, `2^21 * rad(n)^8 < n^5`
  for every perfect number `n > 33550336`, dichotomy `rad^50 < n^31 ∨ 327 * K^4`, cubic Hagis–McDaniel,
  10 Kanold uniform exponents excluded, pure-`ℕ` `T17-B`, `T27`, `T28a/b`, `T29a`);
- **Part A (*abc* alone, 6 flat locks, 0 `Poly = 0`, anti-`IMP-12`)**:
  `odd_perfect_lt_bound_of_effective_abc_and_locks`,
  `no_odd_perfect_of_effective_abc_and_locks`,
  `no_odd_perfect_of_nterm_abc_and_locks`,
  `odd_perfect_bounded_and_finite_of_baker_abc_and_locks`;
- **Part B (`JointRadicalBoundStmt` alone, 5 flat locks, `4 ≤ ω(d)` & `K_d < ω(d)` on 5/5, 0 `Poly_plane`)**:
  `odd_perfect_bounded_of_joint_radical_and_five_locks` (`ResLockBAlpha5` 100% eliminated!);
- **Part C (`global_captured_odd_perfect_finite_of_abc`)**: global finiteness under all 4 variants
  of *abc* (0 `Poly = 0`);
- **Part D (`descartesSpoof_assembly_status_filter`)**: complete anti-*spoof* filter (`100% ℕ`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

/-! ### Shared predicate for Kanold uniform-exponent exclusions (`10` exponents) -/

/-- Unconditional exclusions of the 10 uniform exponents `e ∈ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}`
(`KanoldUniformExponents`, `V2` & `V3`). -/
@[expose] def KanoldUniformExclusions {n : ℕ} (P : OddPerfectParams n) : Prop :=
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 5) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 25) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 31) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 34) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 49) → False) ∧
  ((∀ q ∈ P.m.primeFactors, P.m.factorization q = 62) → False)

private theorem kanold_uniform_exclusions_as {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : KanoldUniformExclusions P :=
  ⟨no_odd_perfect_all_m_factorization_eq_five n hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_ten n hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_twelve n hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_sixteen n hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_seventeen n hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_twentyfive hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_thirtyone hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_thirtyfour hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_fortynine hodd hperf P,
   no_odd_perfect_all_m_factorization_eq_sixtytwo hodd hperf P⟩

/-- Dual `Padic.log` LTE criterion (`ℓ ∣ P.p - 1` and `ℓ ∣ P.p + 1`) on the two half-equations
`σ 1 (P.p ^ (k - 1)) = sA * x ^ 2` and `P.p ^ k + 1 = 2 * sB * y ^ 2` (`k = (P.α + 1) / 2`). -/
@[expose] def PadicDualLTECriteria {n : ℕ} (P : OddPerfectParams n) (sA sB x y : ℕ) : Prop :=
  (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p - 1 →
    ¬ ℓ ∣ sB ∧ ¬ ℓ ∣ y ∧
    (ℓ ∣ sA ↔ Odd (multiplicity ℓ ((P.α + 1) / 2))) ∧
    (¬ ℓ ∣ (P.α + 1) / 2 → ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x)) ∧
  (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p + 1 →
    ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x ∧
    (ℓ ∣ sB ↔ Odd (multiplicity ℓ (P.p + 1) + multiplicity ℓ ((P.α + 1) / 2))))

/-! ### The 6 flat residual locks (`@[expose] structure`) -/

/-- **Lock B1 (`9 ≤ α`, `¬ (3 ∣ (α + 1) / 2)`, `m < p ^ α`)**: consolidated flat structure. -/
structure ResLockBNot3 (a b R S n : ℕ) (P : OddPerfectParams n) : Prop where
  hα9 : 9 ≤ P.α
  hnot3_k : ¬ (3 ∣ (P.α + 1) / 2)
  hm_lt : P.m < P.p ^ P.α
  hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b
  hrad_gt : R < radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  h15s : 15 * P.s ≤ P.m
  hm984 : 984555 ≤ P.m
  hΩ19 : 19 ≤ bigOmega n
  hrad_sq : 34453125 * (radical n) ^ 2 ≤ n
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad50_31 : (radical n) ^ 50 < n ^ 31
  hhalf : ∃ sA sB x y : ℕ,
    0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
    P.s = sA * sB ∧ P.v = x * y ∧
    ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
    (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
    (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
    (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
    S < sA ∧ S < sB ∧
    PadicDualLTECriteria P sA sB x y
  hpre_val77 : ∀ q ∈ eulerPreimages P,
    77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p < 29 * P.α + 77
  hpre_val_half : ∀ q ∈ eulerPreimages P,
    (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ (P.α - 1) / 2
  hpre_card : 3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α
  hpre_e2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q →
    3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α
  hpre_uv : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u * P.v →
    25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52
  hv_bounds : P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v
  hmiracle :
    P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    (∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
    3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P
  hp_mod12 : P.p % 12 = 1 ∧ ¬ (3 ∣ P.s * P.v)
  hdom :
    97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
    266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
    1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
    1 ≤ (eulerPreimagesSqfreeS P).card ∧
    (21 ≤ P.α → 2 ≤ (eulerPreimagesSqfreeS P).card)
  hkanold : KanoldUniformExclusions P

/-- **Lock B2 (`α = 5`, `m < p ^ 5`)**: consolidated flat structure (100% eliminated in Part B). -/
structure ResLockBAlpha5 (a b R S n : ℕ) (P : OddPerfectParams n) : Prop where
  hα5 : P.α = 5
  hp13 : 13 ≤ P.p
  h3m : 3 ∣ P.m
  h3n : 3 ∣ n
  hn36 : n % 36 = 9
  hm_lt : P.m < P.p ^ 5
  hsb_lt : (P.p ^ 5) ^ a < P.s ^ b
  hrad_gt : R < radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  h217 : 217 ≤ P.s
  h15s : 15 * P.s ≤ P.m
  hm984 : 984555 ≤ P.m
  hΩ19 : 19 ≤ bigOmega n
  hrad_sq : 968877 * (radical n) ^ 2 ≤ n
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad50_31 : (radical n) ^ 50 < n ^ 31
  hthree : ∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
    0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
    Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
    (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
    P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
    sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
    219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧
    S < sB ∧ S < s₁ * s₂ ∧ S < s₀ * s₂ ∧ S < s₀ * s₁ ∧ S ^ 3 < 81 * P.s ^ 2 ∧
    Nat.gcd s₀ s₁ ∣ 3 ∧ sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧
    (P.p % 3 = 1 → 3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧ S ^ 3 < P.s ^ 2) ∧
    (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81)) ∧
    (∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
    (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
    (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
    PadicDualLTECriteria P s₂ sB z₂ y
  hcandA_val : ∀ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ 2
  hcandA_card : 3 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ 5
  hcandA_v2 : ∀ q ∈ eulerPreimages P,
    (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 → P.m.factorization q ≤ 2
  hcandA_p32 : P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q
  hphi3_not_sq : ∀ q : ℕ, q.Prime → q ∣ P.s * P.v → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)
  he1_v2_pure_u : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 →
    (σ 1 (q ^ 2)).factorization P.p = 2 → q ∣ P.u ∧ ¬ (q ∣ P.s * P.v)
  hv_bounds : P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v
  hmiracle :
    P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24
  halpha5_s1 :
    eulerPreimagesValSum P (eulerPreimagesPureU P) ≤ 2 ∧
    (eulerPreimagesPureU P).card ≤ 2 ∧
    3 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s * P.v)) ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧
      (σ 1 (q ^ 2)).factorization P.p = 2)).card ≤ 1 ∧
    ((∀ q ∈ eulerPreimages P, P.m.factorization q = 1) → 4 ≤ (eulerPreimages P).card)
  halpha5_div :
    (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
    ((eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3
  halpha5_score :
    eulerPreimagesWeightedScore P ≤ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 ∧
    (∃ q ∈ eulerPreimages P, q ∣ P.s) ∧
    (∃ q ∈ eulerPreimages P, P.m.factorization q ≤ 5) ∧
    (P.p % 3 = 2 →
      eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 3 ∧
      2 ≤ eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) ∧
      (eulerPreimagesValSum P (eulerPreimagesNotS P) = 3 →
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) = 0 ∧
        eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = 2))
  hkanold : KanoldUniformExclusions P

/-- **Lock B3 (`17 ≤ α`, `3 ∣ (α + 1) / 2`, `m < p ^ α`)**: consolidated flat structure. -/
structure ResLockBAlphaGe17 (a b R S n : ℕ) (P : OddPerfectParams n) : Prop where
  hα17 : 17 ≤ P.α
  hk3 : 3 ∣ (P.α + 1) / 2
  hp13 : 13 ≤ P.p
  h3m : 3 ∣ P.m
  h3n : 3 ∣ n
  hn36 : n % 36 = 9
  hm_lt : P.m < P.p ^ P.α
  hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b
  hrad_gt : R < radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  h217 : 217 ≤ P.s
  h15s : 15 * P.s ≤ P.m
  hm984 : 984555 ≤ P.m
  hΩ19 : 19 ≤ bigOmega n
  hrad_sq : 34453125 * (radical n) ^ 2 ≤ n
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad50_31 : (radical n) ^ 50 < n ^ 31
  hthree : ∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
    0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
    0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
    Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
    P.s = sA * sB ∧ P.v = x * y ∧
    219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
    S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
    (∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
    (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
    (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
    PadicDualLTECriteria P sA sB x y
  hpre_val : ∀ q ∈ eulerPreimages P,
    3 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ≤ P.α - 2
  hpre_card : 4 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α
  hpre_sv_phi3 : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.s * P.v →
    ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)
  hpre_u : ∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → q ∣ P.u →
    25 * (σ 1 (q ^ 2)).factorization P.p < 3 * P.α + 52
  hv_bounds : P.u < 2 * P.v ∧ 15 < 2 * P.v ^ 2 ∧ 3 ≤ P.v
  hmiracle :
    P.p ^ eulerPreimagesValSum P (eulerPreimagesPureU P) < 8 * P.v ^ 2 ∧
    P.p ^ eulerPreimagesValSum P (eulerPreimagesNotS P) < 8 * P.v ^ 4 ∧
    (∀ E : ℕ, 2 ≤ E →
      P.p ^ ((E - 1) * eulerPreimagesValSum P
        ((eulerPreimages P).filter (fun q ↦ E ≤ P.m.factorization q))) <
        2 ^ (3 * E - 1) * P.v ^ (4 * E)) ∧
    2 ^ 23 * P.p ^ eulerPreimagesWeightedScore P < (4 * P.v) ^ 24 ∧
    eulerPreimagesValSum P (eulerPreimagesSqfreeS P) +
      eulerPreimagesValSum P (eulerPreimagesNotS P) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ 3 ≤ P.m.factorization q)) +
      eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s ∧ P.m.factorization q = 2)) = P.α ∧
    3 * (P.α - eulerPreimagesValSum P (eulerPreimagesSqfreeS P)) ≤ eulerPreimagesWeightedScore P
  hp_mod12_dom :
    P.p % 12 = 1 ∧
    1 ≤ eulerPreimagesValSum P (eulerPreimagesSqfreeS P) ∧
    2 ≤ (eulerPreimagesSqfreeS P).card ∧
    (29 ≤ P.α → 3 ≤ (eulerPreimagesSqfreeS P).card) ∧
    97 * eulerPreimagesWeightedScore P < 25 * P.α + 2352 ∧
    266 * P.α < 291 * eulerPreimagesValSum P (eulerPreimagesSqfreeS P) + 2352 ∧
    eulerPreimagesValSum P
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
      (P.α - 2) / 3
  hs012_mod3 : ∀ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
    0 < s₀ → 0 < s₁ → 0 < s₂ → 0 < y₀ → 0 < z₁ → 0 < z₂ →
    0 < sA → 0 < sB → 0 < x → 0 < y →
    Squarefree s₀ → Squarefree s₁ → Squarefree s₂ → Squarefree sA → Squarefree sB →
    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 →
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
    σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
    P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 →
    P.s = sA * sB → P.v = x * y →
    Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧
    ¬ (3 ∣ s₀) ∧ ¬ (3 ∣ s₁) ∧ 3 ∣ s₂ ∧ ¬ (3 ∣ sB)
  hkanold : KanoldUniformExclusions P

/-- **Lock C1 (`5 ≤ α`, `p ^ α < m`)**: consolidated flat structure. -/
structure ResLockCAlphaGe5 (a b R K_d S n : ℕ) (P : OddPerfectParams n) : Prop where
  hα5 : 5 ≤ P.α
  hp_lt : P.p ^ P.α < P.m
  hrad_gt : R < radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  hm984 : 984555 ≤ P.m
  hd157 : 1575289 ≤ P.index
  hbranch :
    K_d < omega P.index ∨
    ((P.p ^ P.α) ^ a < P.s ^ b ∧
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
      (P.α = 5 →
        (∀ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ → 0 < s₂ → 0 < z₁ → 0 < z₂ →
          P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 → P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 → S < s₁ * s₂) ∧
        (∀ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ → 0 < s₂ → 0 < y₀ → 0 < z₂ →
          (P.p + 1) / 2 = s₀ * y₀ ^ 2 → P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 → S < s₀ * s₂)) ∧
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
      (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
        (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
          (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
        (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 → S < s₁) ∧
        (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 → S < s₂)))
  hpre_card : 1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad50_31 : (radical n) ^ 50 < n ^ 31
  hrad35 : 759375 * (radical n) ^ 5 < n ^ 3
  hphi3_div : ∀ q : ℕ, q.Prime → q ∣ P.s * P.v →
    let k := (P.α + 1) / 2
    (3 ∣ k → ¬ (P.p ^ ((P.α + 1) / 3) ∣ q ^ 2 + q + 1)) ∧
    (q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)) ∧
    (q ∣ σ 1 (P.p ^ (k - 1)) → (P.p ^ k ∣ q ^ 2 + q + 1 ↔ q ^ 2 + q + 1 = P.p ^ k)) ∧
    ¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1)
  hmiracle : P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2
  hS0_div : 3 ∣ (P.α + 1) / 2 →
    eulerPreimagesValSum P
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
      (P.α - 2) / 3 ∧
    (P.α = 5 →
      (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
      ((eulerPreimages P).filter
        (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3)
  hkanold : KanoldUniformExclusions P

/-- **Lock C2 (`α = 1`, `p < m`, `3 ≤ ω(d)`, `g = 1`)**: consolidated flat structure,
including complete closure of `ω(d) = 3 ∧ e₀ ∈ {1, 4}` (uniqueness `e₀ = 2` at `q₀ = q_max`). -/
structure ResLockCOmegaGe3G1 (R K_d M n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop where
  hα1 : P.α = 1
  hp_lt : P.p < P.m
  hrad_gt : R < radical P.index
  hω3 : 3 ≤ omega P.index
  hrad345 : 345 ≤ radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  hm984 : 984555 ≤ P.m
  hq₀_m : q₀ ∈ P.m.primeFactors
  hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))
  hg1 : eulerGeneratorCofactor P q₀ = 1
  hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀
  hd_univ : 10989227 ≤ P.index
  he1_bounds : P.m.factorization q₀ = 1 →
    49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index ∧
    403 * q₀ ^ 2 ≤ P.index ∧
    1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
    1402843 * P.p ^ 3 < 7082 * n
  he2_bounds : P.m.factorization q₀ = 2 →
    9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index
  hm14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q₀
  hnot_capV3 : ¬ IsLockCOmegaThreeCapturedV3 P q₀
  hKd_s : omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad_dich : (radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5
  hbigOmega :
    omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
    bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
    n < 2 ^ (4 ^ (bigOmega P.index + 2))
  he1_g1_struct : P.m.factorization q₀ = 1 →
    P.s ≠ 1 ∧ 3 ≤ P.s ∧ (q₀ = 3 ∨ q₀ % 12 = 11) ∧
    (∑ r ∈ P.m.primeFactors \ P.index.primeFactors,
      (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀) ≤ 1
  he1_imp_ω4 : P.m.factorization q₀ = 1 → 4 ≤ omega P.index
  hω3_ge2 : omega P.index = 3 → 2 ≤ P.m.factorization q₀
  hω3_ne4 : omega P.index = 3 → P.m.factorization q₀ ≠ 4
  hω3_qmax_eq2 : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
    P.m.factorization q₀ = 2
  hkanold : KanoldUniformExclusions P

/-- **Lock C3 (`α = 1`, `p < m`, `3 ≤ ω(d)`, `1 < g`)**: consolidated flat structure,
including complete closure of `ω(d) = 3 ∧ e₀ ∈ {1, 4}` (dichotomy `e₀ ∈ {2, 3}` at `q₀ = q_max`). -/
structure ResLockCOmegaGe3GGt1 (R K_d M n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ) : Prop where
  hα1 : P.α = 1
  hp_lt : P.p < P.m
  hrad_gt : R < radical P.index
  hω3 : 3 ≤ omega P.index
  hrad345 : 345 ≤ radical P.index
  hn17 : 10 ^ 17 ≤ n
  hω6 : 6 ≤ omega n
  hm984 : 984555 ≤ P.m
  hq₀_m : q₀ ∈ P.m.primeFactors
  hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))
  hg_gt1 : 1 < eulerGeneratorCofactor P q₀
  hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀
  hd_univ : 32967681 ≤ P.index
  he1_bounds : P.m.factorization q₀ = 1 →
    49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
    ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
    403 * q₀ ^ 2 ≤ P.index ∧
    1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
    1402843 * P.p ^ 3 < 7082 * n
  he2_bounds : P.m.factorization q₀ = 2 →
    9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index
  hg3_spec : eulerGeneratorCofactor P q₀ = 3 →
    P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1
  hg5_spec : eulerGeneratorCofactor P q₀ = 5 →
    P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1
  hm14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q₀
  hnot_capV3 : ¬ IsLockCOmegaThreeCapturedV3 P q₀
  hKd_gs : omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < eulerGeneratorCofactor P q₀ * P.s
  hrad8_tight : 2621440 * (radical n) ^ 8 < n ^ 5
  hrad_dich : (radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5
  hbigOmega :
    omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
    bigOmega P.index ≤ 2 * ∑ q ∈ P.index.primeFactors, P.m.factorization q ∧
    n < 2 ^ (4 ^ (bigOmega P.index + 2))
  he1_imp_ω4 : P.m.factorization q₀ = 1 → 4 ≤ omega P.index
  hω3_ge2 : omega P.index = 3 → 2 ≤ P.m.factorization q₀
  hω3_ne4 : omega P.index = 3 → P.m.factorization q₀ ≠ 4
  hω3_g_ne3 : omega P.index = 3 → eulerGeneratorCofactor P q₀ ≠ 3
  hω3_qmax_eq23 : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
    P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3
  hkanold : KanoldUniformExclusions P

/-! ### Private helpers (`_as`) -/

private theorem exists_effective_abc_of_abc_as (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem real_lt_cube_of_lt_as {x M : ℝ} (hx : 1 ≤ x) (hlt : x < M) : x < M ^ 3 := by
  have hM1 : 1 < M := lt_of_le_of_lt hx hlt
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMle : M ≤ M ^ 3 := by
    have : M ^ 3 = M * M ^ 2 := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hMle

private theorem one_lt_K_24_as (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) : 1 < K (1 / 24) := by
  have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 24 (by decide)
  linarith

private theorem K_24_pow72_le_B_S_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) :
    K (1 / 24) ^ 72 ≤ (B : ℝ) := by
  have hK1 : 1 < K (1 / 24) := one_lt_K_24_as K hABC
  have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
  have h1 : K (1 / 24) ^ 72 ≤ (K (1 / 24) ^ 48) ^ 3 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hK1.le (by decide)
  have h2 : K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ 25 := one_le_pow₀ (by norm_num)
    have hS : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) ^ 25 := one_le_pow₀ hS1
    calc
      K (1 / 24) ^ 48 ≤ (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 := le_mul_of_one_le_left (by positivity) h3
      _ = ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * 1 := (mul_one _).symm
      _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          mul_le_mul_of_nonneg_left hS (by positivity)
  exact le_trans (le_trans h1 (pow_le_pow_left₀ (by positivity) h2 3)) hB_S

private theorem three75_K24_pow144_le_B_S_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (S B : ℕ)
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)) :
    (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (B : ℝ) := by
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hS1 : (1 : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (le_max_right S 1)
  have h1 : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 ≤
      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 := by
    calc
      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 = ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * 1 := (mul_one _).symm
      _ ≤ ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hS1) (by positivity)
  have h3 := pow_le_pow_left₀ (by positivity) h1 3
  have hrew : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48) ^ 3 = (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 := by ring
  exact le_trans (hrew ▸ h3) hB_S

private theorem K_24_pow3240_le_B_s1s2_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (M₀ M₂₃₉ B : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B) :
    K (1 / 24) ^ 3240 ≤ (B : ℝ) := by
  have hK1 : 1 < K (1 / 24) := one_lt_K_24_as K hABC
  have hM₀_gt1 : (1 : ℝ) < (M₀ : ℝ) := lt_trans hK1 hM₀
  have hM₀_ge2 : 2 ≤ M₀ := by exact_mod_cast hM₀_gt1
  have hM₀_ge1 : 1 ≤ M₀ := by omega
  have hnat : ((M₀ ^ 9) ^ 40) ^ 9 ≤ B := by
    have h40 : 40 ≤ 4 * M₀ ^ 28 + 4 := by
      have h28 : 16 ≤ M₀ ^ 28 := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by decide)
          _ ≤ M₀ ^ 28 := Nat.pow_le_pow_left hM₀_ge2 28
      omega
    calc ((M₀ ^ 9) ^ 40) ^ 9
        ≤ ((M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 9 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (pow_pos hM₀_ge1 9) h40) 9
      _ ≤ ((M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 13 :=
          Nat.pow_le_pow_right (pow_pos (pow_pos hM₀_ge1 9) _) (by decide)
      _ ≤ (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) ^ 13 :=
          Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) 13
      _ ≤ (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 :=
          Nat.pow_le_pow_left (le_max_left _ _) 13
      _ ≤ 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 :=
          Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ B := hB_s1s2
  have hK_le_M : K (1 / 24) ^ 3240 ≤ ((((M₀ ^ 9) ^ 40) ^ 9 : ℕ) : ℝ) := by
    have hpow : K (1 / 24) ^ 3240 = ((K (1 / 24) ^ 9) ^ 40) ^ 9 := by
      rw [← pow_mul, ← pow_mul]
    rw [hpow]
    push_cast
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hM₀.le 9) 40) 9
  exact le_trans hK_le_M (by exact_mod_cast hnat)

private theorem K_96_pow6912_le_B_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R B₁ M₉₆ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hR_M96 : M₉₆ ^ 169 ≤ R)
    (hB_rad1 : 10 * (B₁ ^ B₁) ^ 12 < B) :
    K (1 / 96) ^ 6912 ≤ (B : ℝ) := by
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK96_le : K (1 / 96) ≤ (M₉₆ : ℝ) := le_trans (le_max_left _ _) hM₉₆
  have h1_le_M96 : (1 : ℝ) ≤ (M₉₆ : ℝ) := le_trans (le_max_right _ _) hM₉₆
  have hM96_ge1 : 1 ≤ M₉₆ := by exact_mod_cast h1_le_M96
  have hK6_gt1 : 1 < K (1 / 6) := by
    have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 6 (by decide)
    linarith
  have hR_le_B1 : (max R 1 : ℕ) ^ 7 < B₁ := by
    have hR1 : (1 : ℝ) ≤ (max R 1 : ℝ) := le_max_right (R : ℝ) 1
    have hK6_pow : (1 : ℝ) ≤ K (1 / 6) ^ 6 := one_le_pow₀ hK6_gt1.le
    have hle : (max R 1 : ℝ) ^ 7 ≤ K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 :=
      le_mul_of_one_le_left (by positivity) hK6_pow
    have hlt : (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) := lt_of_le_of_lt hle hB₁
    have hcast : (((max R 1 : ℕ) ^ 7 : ℕ) : ℝ) = (max R 1 : ℝ) ^ 7 := by
      push_cast; rfl
    exact Nat.cast_lt.mp (hcast ▸ hlt)
  have hM96_nat : M₉₆ ^ 6912 ≤ B := by
    have hpow_le : M₉₆ ^ 6912 ≤ M₉₆ ^ 14196 :=
      pow_le_pow_right₀ hM96_ge1 (by omega : 6912 ≤ 14196)
    have h169_7 : (M₉₆ ^ 169) ^ 7 ≤ B₁ := by
      have h1 : M₉₆ ^ 169 ≤ max R 1 := le_trans hR_M96 (le_max_left R 1)
      exact le_trans (Nat.pow_le_pow_left h1 7) hR_le_B1.le
    have hB1_pow : B₁ ^ 12 ≤ (B₁ ^ B₁) ^ 12 :=
      Nat.pow_le_pow_left (Nat.le_self_pow (by omega : B₁ ≠ 0) B₁) 12
    calc M₉₆ ^ 6912 ≤ M₉₆ ^ 14196 := hpow_le
      _ = ((M₉₆ ^ 169) ^ 7) ^ 12 := by rw [← pow_mul, ← pow_mul]
      _ ≤ B₁ ^ 12 := Nat.pow_le_pow_left h169_7 12
      _ ≤ (B₁ ^ B₁) ^ 12 := hB1_pow
      _ ≤ 10 * (B₁ ^ B₁) ^ 12 := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ B := hB_rad1.le
  have hK_le_M : K (1 / 96) ^ 6912 ≤ ((M₉₆ ^ 6912 : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ hK96_pos.le hK96_le 6912
  exact le_trans hK_le_M (by exact_mod_cast hM96_nat)

private theorem padic_dual_from_half_eqs_as {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    {sA sB x y : ℕ} (hsA_pos : 0 < sA) (hsB_pos : 0 < sB) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB)
    (hA_fac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_fac : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) :
    PadicDualLTECriteria P sA sB x y := by
  have h := lock_b_half_equations_padic_log_criteria P hα5 hsA_pos hsB_pos hx_pos hy_pos
    hsA_sf hsB_sf hA_fac hB_fac
  refine ⟨fun ℓ hℓ hℓ2 hmod ↦ ?_, fun ℓ hℓ hℓ2 hmod ↦ ?_⟩
  · have h1 := h.1 ℓ hℓ hℓ2 hmod
    exact ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · have h2 := h.2 ℓ hℓ hℓ2 hmod
    exact ⟨h2.1, h2.2.1, h2.2.2.2⟩

private theorem omega_three_q0_max_pair_as {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hω3 : omega P.index = 3)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmax : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    ∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂, q₀} ∧ q₁ < q₂ ∧ q₂ < q₀ := by
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq₀_d : q₀ ∈ P.index.primeFactors := by
    have hd := (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq₀_m, hd, hd_pos.ne'⟩
  have herase_card : (P.index.primeFactors.erase q₀).card = 2 := by
    rw [Finset.card_erase_of_mem hq₀_d]; unfold omega at hω3; omega
  obtain ⟨a, b, hab_ne, herase_eq⟩ := Finset.card_eq_two.mp herase_card
  have ha_mem : a ∈ P.index.primeFactors.erase q₀ := herase_eq.symm ▸ Finset.mem_insert_self a {b}
  have hb_mem : b ∈ P.index.primeFactors.erase q₀ :=
    herase_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have ha_lt : a < q₀ :=
    lt_of_le_of_ne (hmax a (Finset.mem_of_mem_erase ha_mem)) (Finset.ne_of_mem_erase ha_mem)
  have hb_lt : b < q₀ :=
    lt_of_le_of_ne (hmax b (Finset.mem_of_mem_erase hb_mem)) (Finset.ne_of_mem_erase hb_mem)
  have hpf_ab : P.index.primeFactors = {a, b, q₀} := by
    rw [← Finset.insert_erase hq₀_d, herase_eq]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨a, b, hpf_ab, hlt, hb_lt⟩
  · refine ⟨b, a, ?_, hgt, ha_lt⟩
    rw [hpf_ab]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem rad_bound_of_hR_v10_e0_one_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R M₄₈₀ : ℕ)
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_480 : M₄₈₀ ^ 745 ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he0 : P.m.factorization q₀ = 1) :
    radical P.index ≤ R := by
  have hrad := alpha_one_omega_three_e0_one_complete_all_g_n480_abc
    K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he0
  have hK_pos : 0 < K (1 / (480 : ℝ)) := (hABC (1 / 480) (by norm_num)).1
  have hM_ge1 : (1 : ℝ) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_right _ _) hM₄₈₀
  have hK_le : K (1 / (480 : ℝ)) ≤ (M₄₈₀ : ℝ) := le_trans (le_max_left _ _) hM₄₈₀
  have h1 : K (1 / (480 : ℝ)) ^ 317 ≤ (M₄₈₀ : ℝ) ^ 317 :=
    pow_le_pow_left₀ hK_pos.le hK_le 317
  have h2 : (M₄₈₀ : ℝ) ^ 317 ≤ (M₄₈₀ : ℝ) ^ 745 :=
    pow_le_pow_right₀ hM_ge1 (by decide)
  have h3 : (M₄₈₀ : ℝ) ^ 745 ≤ (R : ℝ) := by
    have hcast : ((M₄₈₀ ^ 745 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR_480
    simpa only [Nat.cast_pow] using hcast
  exact Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le hrad (le_trans h1 (le_trans h2 h3))))

private theorem rad_bound_of_hR_v10_e0_four_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R M₀ M₉₆ : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hR_29a : max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169) ≤ R)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω3 : omega P.index = 3) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he4 : P.m.factorization q₀ = 4) :
    radical P.index ≤ R := by
  have hrad := alpha_one_omega_three_e0_four_all_q0_complete_abc
    K hABC hodd hperf P hα1 hω3 hq₀_m hp_dvd he4
  have hK24_gt1 : 1 < K (1 / 24) := one_lt_K_24_as K hABC
  have hmax24_le : max (K (1 / 24)) 1 ≤ (M₀ : ℝ) := max_le hM₀.le (by linarith)
  have h1 : (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33 ≤ (R : ℝ) := by
    have ha : (9 ^ 21 : ℝ) * (max (K (1 / 24)) 1) ^ 33 ≤ (9 ^ 21 : ℝ) * (M₀ : ℝ) ^ 33 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax24_le 33) (by positivity)
    have hb : (9 ^ 21 : ℝ) * (M₀ : ℝ) ^ 33 ≤ (R : ℝ) := by
      have hnat : 9 ^ 21 * M₀ ^ 33 ≤ R := le_trans (le_max_left _ _) hR_29a
      have hcast : ((9 ^ 21 * M₀ ^ 33 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    exact le_trans ha hb
  have h2 : (max (K (1 / 96)) 1) ^ 169 ≤ (R : ℝ) := by
    have ha : (max (K (1 / 96)) 1) ^ 169 ≤ (M₉₆ : ℝ) ^ 169 :=
      pow_le_pow_left₀ (by positivity) hM₉₆ 169
    have hb : (M₉₆ : ℝ) ^ 169 ≤ (R : ℝ) := by
      have hnat : M₉₆ ^ 169 ≤ R := le_trans (le_max_right _ _) hR_29a
      have hcast : ((M₉₆ ^ 169 : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_pow] using hcast
    exact le_trans ha hb
  exact Nat.cast_le.mp (le_of_lt (lt_of_lt_of_le hrad (max_le h1 h2)))

/-- Pointwise Lock B bound (reused in Part A and Part B). -/
private theorem lock_b_effective_bound_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hResB_not3 : ResLockBNot3 a b R S n P → False)
    (hResB_alpha5 : ResLockBAlpha5 a b R S n P → False)
    (hResB_alpha_ge17 : ResLockBAlphaGe17 a b R S n P → False)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    n < B := by
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    have hBn : B ≤ n := Nat.le_of_not_lt hlt
    have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
    have hrad8_262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
      (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
    have hrad50_31 : (radical n) ^ 50 < n ^ 31 :=
      odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5)
    have hkan := kanold_uniform_exclusions_as hodd hperf P
    have h375_le_B : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (B : ℝ) :=
      three75_K24_pow144_le_B_S_as K hABC S B hB_S
    have h375_le_n : (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 ≤ (n : ℝ) :=
      le_trans h375_le_B (by exact_mod_cast hBn)
    have hK72_le_B : K (1 / 24) ^ 72 ≤ (B : ℝ) := K_24_pow72_le_B_S_as K hABC S B hB_S
    have hK72_le_n : K (1 / 24) ^ 72 ≤ (n : ℝ) := le_trans hK72_le_B (by exact_mod_cast hBn)
    have hK24_gt1 : 1 < K (1 / 24) := one_lt_K_24_as K hABC
    have hK96_le_B : K (1 / 96) ^ 6912 ≤ (B : ℝ) :=
      K_96_pow6912_le_B_as K hABC R B₁ M₉₆ B hB₁_pos hB₁ hM₉₆
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_v10))
        (lt_of_le_of_lt (le_max_left _ _) hB_rad)
    have hK96_le_n : K (1 / 96) ^ 6912 ≤ (n : ℝ) := le_trans hK96_le_B (by exact_mod_cast hBn)
    have hK96_gt1 : 1 < K (1 / 96) := by
      have h7 := (abc_witness_seven_and_ten_lt_K K hABC).1 96 (by decide)
      linarith
    have hK192_le_n : K (1 / 192) ^ 1411 ≤ (n : ℝ) := by
      have hK192_pos : 0 < K (1 / 192) := (hABC (1 / 192) (by norm_num)).1
      have hK192_le_M : K (1 / 192) ^ 1411 ≤ (M₁₉₂ : ℝ) ^ 1411 :=
        pow_le_pow_left₀ hK192_pos.le hM₁₉₂.le 1411
      have hM_le_n : (M₁₉₂ : ℝ) ^ 1411 ≤ (n : ℝ) := by
        have hnat : ((M₁₉₂ ^ 1411 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hB_192 hBn
        simpa only [Nat.cast_pow] using hnat
      exact le_trans hK192_le_M hM_le_n
    have hK3240_not_lt : ¬ ((n : ℝ) < K (1 / 24) ^ 3240) := by
      have hle : K (1 / 24) ^ 3240 ≤ (n : ℝ) :=
        le_trans (K_24_pow3240_le_B_s1s2_as K hABC M₀ M₂₃₉ B hM₀ hB_s1s2) (by exact_mod_cast hBn)
      linarith
    by_cases hrad : radical P.index ≤ R
    · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact hlt (lt_of_le_of_lt hle hB_rad)
    · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
      by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
      · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
          5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
        rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
        exact hlt (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s))
      · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
        have hn_rge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
        have hlt_S : ∀ t : ℕ, t ≤ S →
            (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 → n < B := by
          intro t ht hnt
          have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
          have hM_lt : (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            lt_of_lt_of_le hnt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25)
              (by positivity))
          exact Nat.cast_lt.mp (lt_of_lt_of_le (real_lt_cube_of_lt_as hn_rge1 hM_lt) hB_S)
        have hlt_S3 : ∀ t : ℕ, t ≤ S →
            (n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25) ^ 3 → n < B := by
          intro t ht hnt
          have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
          have hbase_le : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 ≤
              (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25) (by positivity)
          exact Nat.cast_lt.mp
            (lt_of_lt_of_le (lt_of_lt_of_le hnt (pow_le_pow_left₀ (by positivity) hbase_le 3)) hB_S)
        have hn17 : 10 ^ 17 ≤ n := by
          by_contra hc; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
        have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
        have hm984 : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
        have h15s : 15 * P.s ≤ P.m := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).1
        have hΩ19 : 19 ≤ bigOmega n := by
          have hΩ := ((odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P).2.2.2.1 hα5).1
          omega
        have hrrt := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5
        have h968 : 968877 * (radical n) ^ 2 ≤ n := hrrt.1
        have h3445 : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := hrrt.2.1
        have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
        dsimp only at hT5
        have hpm_v := lock_b_product_miracle_v_bounds_pure_nat hodd hperf P hm_lt
        by_cases hk3 : 3 ∣ (P.α + 1) / 2
        · have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
          have h3m := hsr.1; have h3n := hsr.2.1; have hn36 := hsr.2.2.1; have hp13 := hsr.2.2.2.2.1
          have hcoup3 := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).2.2.2.2.2.2 hk3
          have h217 : 217 ≤ P.s := hcoup3.1
          have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
          dsimp only at h3f
          rcases h3f with ⟨hr_odd, _, _, _, _, _, _, _, _, _, _, _, _, _,
            s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
            hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
            hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
            hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
          have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
            hs₁_sf hs₂_sf hF1 hF2
          by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
          · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
            rcases alpha_five_lock_b_preimages_volet_a_tight K hABC P hα_eq5 (hα_eq5 ▸ hm_lt) with
              hn_ca | hca_tight
            · exact hlt (Nat.cast_lt.mp (lt_of_lt_of_le hn_ca hK72_le_B))
            · obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, _, hF0', hF1', hF2', hB_fac', hsBy2',
                hPs', hPv', _⟩ := alpha_five_exact_three_factorization n P hα_eq5
              have hpair := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P hα5 hk3
              have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
              have hk3_eq : (P.α + 1) / 2 = 3 := by omega
              by_cases hsB_le : sB' ≤ S
              · exact hlt (hlt_S sB' hsB_le ((hT5.1 sB' y' hsB'_pos hy'_pos (by rwa [hk3_eq])).2.2.2.2.2.2 hm_lt))
              · by_cases hs12_le : s₁' * s₂' ≤ S
                · have hn_lt := (hpair.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
                    (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                  have h1le3 : K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁' * s₂' : ℕ) : ℝ) ^ 25 := by
                    rw [mul_assoc]
                    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt (hlt_S (s₁' * s₂') hs12_le (lt_of_lt_of_le hn_lt h1le3))
                · by_cases hs02_le : s₀' * s₂' ≤ S
                  · have hn_lt := (hpair.2 s₀' s₂' y₀' z₂' hs₀'_pos hs₂'_pos hy₀'_pos hz₂'_pos
                      (by simpa [hQ1] using hF0') (by simpa [hQ1] using hF2')).2.2.2.2 hm_lt
                    exact hlt (hlt_S3 (s₀' * s₂') hs02_le hn_lt)
                  · have hS_B : S < sB' := Nat.lt_of_not_ge hsB_le
                    have hS_12 : S < s₁' * s₂' := Nat.lt_of_not_ge hs12_le
                    have hS_02 : S < s₀' * s₂' := Nat.lt_of_not_ge hs02_le
                    have hstruc := alpha_five_pairwise_product_and_eisenstein_tight P hα_eq5
                      hs₀'_pos hs₁'_pos hs₂'_pos hsB'_pos hy₀'_pos hz₁'_pos hz₂'_pos hy'_pos
                      hs₀'_sf hs₁'_sf hs₂'_sf hsB'_sf hF0' hF1' hF2' hsBy2' hPs'
                    have hS_c := hstruc.2.2.1 S hS_B hS_12 hS_02
                    have h219' := hcoup3.2.2.2.2.2.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
                      hs₁'_sf hs₂'_sf (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')
                    have hA_fac' : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s₂' * z₂' ^ 2 := by
                      rw [hk3_eq, show (3 : ℕ) - 1 = 2 by decide, Assumptions.Proofs.sigma_one_prime_pow P.hp_prime]
                      simpa [Finset.sum_range_succ, add_assoc, add_comm, add_left_comm] using hF2'
                    have hpadic' := padic_dual_from_half_eqs_as P hα5 hs₂'_pos hsB'_pos hz₂'_pos hy'_pos
                      hs₂'_sf hsB'_sf hA_fac' (by rwa [hk3_eq])
                    have hp32' : P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀') → 9 ∣ P.m ∧ n % 324 = 81) := by
                      intro hp32
                      have hT1' := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
                        n hodd hperf P hα5 hk3).2.2 s₀' s₁' s₂' y₀' z₁' z₂' s₂' sB' z₂' y'
                        hs₀'_pos hs₁'_pos hs₂'_pos hy₀'_pos hz₁'_pos hz₂'_pos hs₂'_pos hsB'_pos
                        hz₂'_pos hy'_pos hs₀'_sf hs₁'_sf hs₂'_sf hs₂'_sf hsB'_sf
                        (by simpa [hQ1] using hF0') (by simpa [hQ1] using hF1') (by simpa [hQ1] using hF2')
                        hA_fac' (by rwa [hk3_eq]) hPs' hPv'
                      have h := hT1'.2.2.2.2.2.2.2 hp32
                      exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
                        (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
                    have hT19 := alpha_five_preimages_sharp_volet_a_upgrade K hABC hodd P hα_eq5 (hα_eq5 ▸ hm_lt)
                    have hT7 := lock_b_alpha_five_product_miracle_tight_abc K hABC hodd hperf P hα_eq5 (hα_eq5 ▸ hm_lt)
                    have hK56_le_n : K (1 / 24) ^ 56 ≤ (n : ℝ) :=
                      le_trans (pow_le_pow_right₀ hK24_gt1.le (by decide)) hK72_le_n
                    have hK692_le_n : K (1 / 96) ^ 692 ≤ (n : ℝ) :=
                      le_trans (pow_le_pow_right₀ hK96_gt1.le (by decide)) hK96_le_n
                    have hs1_part := hT7.1.resolve_left (by linarith)
                    have hall1_part := hT7.2.1.resolve_left (by linarith)
                    obtain ⟨_, hp32_le3⟩ := hT7.2.2.2.1.resolve_left (by linarith)
                    obtain ⟨hW24, hex5, hp32_eq3⟩ := hT7.2.2.2.2.resolve_left (by linarith)
                    have hAuv_le4 : eulerPreimagesValSum P (eulerPreimagesNotS P) ≤ 4 := by
                      unfold eulerPreimagesWeightedScore at hW24; omega
                    have hq_s : ∃ q ∈ eulerPreimages P, q ∣ P.s := by
                      have htot5 : eulerPreimagesValSum P (eulerPreimages P) = 5 := hα_eq5 ▸ hS_card.1
                      have hsplit_s : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) +
                          eulerPreimagesValSum P (eulerPreimagesNotS P) = 5 := by
                        unfold eulerPreimagesValSum eulerPreimagesNotS
                        rw [Finset.sum_filter_add_sum_filter_not (eulerPreimages P) (fun q ↦ q ∣ P.s)]
                        exact htot5
                      have hne : ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)).Nonempty := by
                        by_contra hempty
                        rw [Finset.not_nonempty_iff_eq_empty] at hempty
                        have hz : eulerPreimagesValSum P ((eulerPreimages P).filter (fun q ↦ q ∣ P.s)) = 0 := by
                          unfold eulerPreimagesValSum; rw [hempty, Finset.sum_empty]
                        omega
                      obtain ⟨q, hq⟩ := hne
                      exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
                    have hdiv5 := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3).2 hα_eq5
                    exact hResB_alpha5
                      { hα5 := hα_eq5, hp13 := hp13, h3m := h3m, h3n := h3n, hn36 := hn36,
                        hm_lt := hα_eq5 ▸ hm_lt, hsb_lt := hα_eq5 ▸ hsb_lt, hrad_gt := hR_lt,
                        hn17 := hn17, hω6 := hω6, h217 := h217, h15s := h15s, hm984 := hm984,
                        hΩ19 := hΩ19, hrad_sq := h968, hrad8_tight := hrad8_262, hrad50_31 := hrad50_31,
                        hthree := ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                          hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                          hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                          hPs', hPv', h219'.1, h219'.2, hS_B, hS_12, hS_02, hS_c.1, hS_c.2.1,
                          hstruc.1, hstruc.2.1,
                          fun hp31 ↦ let h := hstruc.2.2.2.1 hp31; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 S hS_B hS_12 hS_02⟩,
                          hp32', hstruc.2.2.2.2.1, hstruc.2.2.2.2.2.2.1, hstruc.2.2.2.2.2.2.2.2.1, hpadic'⟩,
                        hcandA_val := hca_tight.1, hcandA_card := hca_tight.2.1,
                        hcandA_v2 := hT19.2.2.resolve_left (fun h ↦ hK3240_not_lt h.1),
                        hcandA_p32 := hca_tight.2.2.2,
                        hphi3_not_sq := hT19.1, he1_v2_pure_u := hT19.2.1,
                        hv_bounds := ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                        hmiracle := ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.2.1⟩,
                        halpha5_s1 := ⟨hs1_part.1, hs1_part.2.1, hs1_part.2.2.1, hs1_part.2.2.2, hall1_part⟩,
                        halpha5_div := hdiv5,
                        halpha5_score := ⟨hW24, hAuv_le4, hq_s, hex5,
                          fun hp32 ↦ ⟨(hp32_le3 hp32).1, (hp32_le3 hp32).2, hp32_eq3 hp32⟩⟩,
                        hkanold := hkan }
          · have hα_ge17 : 17 ≤ P.α := by have := Nat.odd_iff.mp hr_odd; have := P.hα4; omega
            have hT6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds
              K hABC n P hα_ge17 hk3
            dsimp only at hT6
            by_cases hs₀_le : s₀ ≤ S
            · have hn_lt := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.2.2 hm_lt
              have hrew : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ^ 3 =
                  (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75 := by ring
              exact hlt (hlt_S3 s₀ hs₀_le (hrew.symm ▸ hn_lt))
            · by_cases hs₁_le : s₁ ≤ S
              · have hn_lt := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.2 hm_lt
                have h23 : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤
                    (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
                exact hlt (hlt_S s₁ hs₁_le (lt_of_lt_of_le hn_lt h23))
              · by_cases hs₂_le : s₂ ≤ S
                · have hn_lt := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.2 hm_lt
                  have h4le : (n : ℝ) ≤ (4 : ℝ) ^ 25 * (n : ℝ) :=
                    le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
                  have h1le3 : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
                    rw [mul_assoc]
                    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt (hlt_S s₂ hs₂_le (lt_of_le_of_lt h4le (lt_of_lt_of_le hn_lt h1le3)))
                · by_cases hsA_le : sA ≤ S
                  · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 (by omega)).2.2.2 hm_lt
                    have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
                        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
                      rw [mul_assoc]
                      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                    exact hlt (hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3))
                  · by_cases hsB_le : sB ≤ S
                    · exact hlt (hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt))
                    · have hα6 : P.α % 6 = 5 := by
                        rcases hk3 with ⟨r, hr⟩; have := P.hα4; omega
                      have hdiv6 : (P.α + 1) / 2 / 3 = (P.α + 1) / 6 := by omega
                      have heis := lock_b_alpha_mod_six_eq_five_eisenstein_descent P hα6
                        hs₁_pos hs₂_pos (hdiv6 ▸ hF1) (hdiv6 ▸ hF2)
                      have hpadic := padic_dual_from_half_eqs_as P hα5 hsA_pos hsB_pos hx_pos hy_pos
                        hsA_sf hsB_sf hA_fac hB_fac
                      have hT19 := (lock_b_alpha_ge17_preimages_volet_a_tight K hABC hodd P
                        hα_ge17 hk3 hm_lt).resolve_left (by linarith)
                      have hdom := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2
                      obtain ⟨h97W, h266a, h9c, hk3_dom, _⟩ := hdom.resolve_left (by linarith)
                      have hp12 : P.p % 12 = 1 := (h9c (by omega)).2.2
                      have hS0_le := (lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3).1
                      have hs012_mod3 : ∀ s₀' s₁' s₂' y₀' z₁' z₂' sA' sB' x' y' : ℕ,
                          0 < s₀' → 0 < s₁' → 0 < s₂' → 0 < y₀' → 0 < z₁' → 0 < z₂' →
                          0 < sA' → 0 < sB' → 0 < x' → 0 < y' →
                          Squarefree s₀' → Squarefree s₁' → Squarefree s₂' → Squarefree sA' → Squarefree sB' →
                          (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀' * y₀' ^ 2 →
                          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁' * z₁' ^ 2 →
                          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂' * z₂' ^ 2 →
                          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA' * x' ^ 2 →
                          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB' * y' ^ 2 →
                          P.s = sA' * sB' → P.v = x' * y' →
                          Nat.Coprime s₀' s₁' ∧ sB' = s₀' * s₁' ∧ y' = y₀' * z₁' ∧
                          ¬ (3 ∣ s₀') ∧ ¬ (3 ∣ s₁') ∧ 3 ∣ s₂' ∧ ¬ (3 ∣ sB') := by
                        intro s₀' s₁' s₂' y₀' z₁' z₂' sA' sB' x' y'
                          hs₀' hs₁' hs₂' hy₀' hz₁' hz₂' hsA' hsB' hx' hy'
                          hs₀'f hs₁'f hs₂'f hsA'f hsB'f hF0' hF1' hF2' hA' hB' hPs' hPv'
                        have hT1' := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
                          n hodd hperf P hα5 hk3).2.2 s₀' s₁' s₂' y₀' z₁' z₂' sA' sB' x' y'
                          hs₀' hs₁' hs₂' hy₀' hz₁' hz₂' hsA' hsB' hx' hy'
                          hs₀'f hs₁'f hs₂'f hsA'f hsB'f hF0' hF1' hF2' hA' hB' hPs' hPv'
                        have hp31 := hT1'.2.2.2.2.2.2.1 (by omega : P.p % 3 = 1)
                        have hmod3 : ¬ (3 ∣ s₀') ∧ ¬ (3 ∣ s₁') ∧ 3 ∣ s₂' := by
                          rcases (by omega : P.p % 24 = 1 ∨ P.p % 24 = 13) with hp24 | hp24
                          · have h1 := hT1'.2.2.1 hp24
                            exact ⟨by omega, by omega, by omega⟩
                          · have h13 := hT1'.2.2.2.2.1 hp24
                            exact ⟨by omega, by omega, by omega⟩
                        have h3nsB : ¬ (3 ∣ sB') := by
                          rw [hp31.2.1]
                          intro hd
                          rcases (Nat.prime_three.dvd_mul).mp hd with h0 | h1
                          · exact hmod3.1 h0
                          · exact hmod3.2.1 h1
                        exact ⟨hp31.1, hp31.2.1, hp31.2.2.1, hmod3.1, hmod3.2.1, hmod3.2.2, h3nsB⟩
                      exact hResB_alpha_ge17
                        { hα17 := hα_ge17, hk3 := hk3, hp13 := hp13, h3m := h3m, h3n := h3n,
                          hn36 := hn36, hm_lt := hm_lt, hsb_lt := hsb_lt, hrad_gt := hR_lt,
                          hn17 := hn17, hω6 := hω6, h217 := h217, h15s := h15s, hm984 := hm984,
                          hΩ19 := hΩ19, hrad_sq := h3445 (by omega), hrad8_tight := hrad8_262,
                          hrad50_31 := hrad50_31,
                          hthree := ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                            hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                            hx_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                            hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                            h219_5m.1, hs12_dvd, h219_5m.2,
                            Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                            Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le,
                            heis.1, heis.2.2.1, heis.2.2.2.2.1, hpadic⟩,
                          hpre_val := hT19.1, hpre_card := hT19.2.1,
                          hpre_sv_phi3 := hT19.2.2.1, hpre_u := hT19.2.2.2.1,
                          hv_bounds := ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                          hmiracle := ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.1,
                            hpm_v.2.2.2.2.2.2.1, hpm_v.2.2.2.2.2.2.2.1⟩,
                          hp_mod12_dom := ⟨hp12, (h9c (by omega)).1, (hk3_dom hk3).1 hα_ge17,
                            (hk3_dom hk3).2, h97W, h266a, hS0_le⟩,
                          hs012_mod3 := hs012_mod3,
                          hkanold := hkan }
        · have hT3 := alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hk3
          dsimp only at hT3
          have hα9 : 9 ≤ P.α := hT3.1
          obtain ⟨_, _, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
            hsA_sf, hsB_sf, _, _, _, _, _, _, hPs, hPv, hA_fac, hB_fac, _⟩ :=
            alpha_ge_five_cyclotomic_half_factorization n P hα5
          by_cases hsA_le : sA ≤ S
          · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 hα9).2.2.2 hm_lt
            have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
                (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
              rw [mul_assoc]
              exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
            exact hlt (hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3))
          · by_cases hsB_le : sB ≤ S
            · exact hlt (hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt))
            · have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
              have hpadic := padic_dual_from_half_eqs_as P hα5 hsA_pos hsB_pos hx_pos hy_pos
                hsA_sf hsB_sf hA_fac hB_fac
              have hT19 := (lock_b_not3_preimages_volet_a_tight K hABC hodd P hα9 hm_lt).resolve_left
                (by linarith)
              have hdom := (lock_b_sqfree_s_preimage_dominance_abc K hABC hodd hperf P hα5 hm_lt).2
              obtain ⟨h97W, h266a, h9c, _, h21c⟩ := hdom.resolve_left (by linarith)
              have hp12 : P.p % 12 = 1 := (h9c hα9).2.2
              have h3nsv : ¬ (3 ∣ P.s * P.v) :=
                not_three_dvd_sv_of_not_three_dvd_half_and_mod_twelve P hk3 hp12
              exact hResB_not3
                { hα9 := hα9, hnot3_k := hk3, hm_lt := hm_lt, hsb_lt := hsb_lt, hrad_gt := hR_lt,
                  hn17 := hn17, hω6 := hω6, h15s := h15s, hm984 := hm984, hΩ19 := hΩ19,
                  hrad_sq := h3445 hα9, hrad8_tight := hrad8_262, hrad50_31 := hrad50_31,
                  hhalf := ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                    hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                    hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                    Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hpadic⟩,
                  hpre_val77 := hT19.1, hpre_val_half := hT19.2.1, hpre_card := hT19.2.2.1,
                  hpre_e2 := hT19.2.2.2.1, hpre_uv := hT19.2.2.2.2.1,
                  hv_bounds := ⟨hpm_v.1, hpm_v.2.1, hpm_v.2.2.1⟩,
                  hmiracle := ⟨hpm_v.2.2.2.1, hpm_v.2.2.2.2.1, hpm_v.2.2.2.2.2.1,
                    hpm_v.2.2.2.2.2.2.1, hpm_v.2.2.2.2.2.2.2.1⟩,
                  hp_mod12 := ⟨hp12, h3nsv⟩,
                  hdom := ⟨h97W, h266a, (h9c hα9).1, (h9c hα9).2.1, fun h21 ↦ h21c h21 h375_le_n⟩,
                  hkanold := hkan }

/-- Pointwise Lock C bound (`ResLockCAlphaGe5` / `ResLockCOmegaGe3G1` / `ResLockCOmegaGe3GGt1`). -/
private theorem lock_c_effective_bound_as
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hResC_alpha_ge5 : ResLockCAlphaGe5 a b R K_d S n P → False)
    (hResC_g1 : ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False)
    (hcase : (5 ≤ P.α ∧ P.p ^ P.α < P.m) ∨ (P.α = 1 ∧ 3 ≤ omega P.index)) :
    n < B := by
  have hS_card := eulerPreimages_sum_factorization_and_card_bounds P
  have hrad8_262 : 2621440 * (radical n) ^ 8 < n ^ 5 :=
    (odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1
  have hkan := kanold_uniform_exclusions_as hodd hperf P
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
  have hR_v3 : max (max (9 ^ 21 * M₀ ^ 17) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := by
    have h17 : 9 ^ 21 * M₀ ^ 17 ≤ 9 ^ 21 * M₀ ^ 33 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM₀_ge1 (by decide))
    exact max_le
      (max_le (le_trans h17 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v10)))
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR_v10)))
      (le_trans (le_max_right _ _) hR_v10)
  have hR_29a : max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169) ≤ R := le_trans (le_max_left _ _) hR_v10
  have hR_480 : M₄₈₀ ^ 745 ≤ R := le_trans (le_max_right _ _) hR_v10
  by_cases hrad : radical P.index ≤ R
  · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
      hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
    exact lt_of_le_of_lt hle hB_rad
  · have hrad_gt : R < radical P.index := Nat.lt_of_not_ge hrad
    have hn17 : 10 ^ 17 ≤ n := by
      by_contra hlt; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
    have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
    have hT1 := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
    rcases hcase with ⟨hα5, hp_lt⟩ | ⟨hα1, hω3⟩
    · have hd_ge : 1575289 ≤ P.index := (hT1.2.1 hα5 hp_lt).2
      have hmir_full : P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := by
        have h := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P) (Finset.filter_subset _ _)).2
        unfold eulerPreimagesValSum at h
        rwa [hS_card.1] at h
      have hp_sq_le_m : P.p ^ 2 ≤ P.m :=
        le_trans (Nat.pow_le_pow_right P.hp_prime.pos (by omega : 2 ≤ P.α)) (le_of_lt hp_lt)
      have h35_rad : 759375 * (radical n) ^ 5 < n ^ 3 :=
        odd_perfect_radical_three_fifths_of_p_sq_le_m n hodd hperf P hp_sq_le_m
      have hrad50_31 : (radical n) ^ 50 < n ^ 31 :=
        odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H n hodd hperf P (Or.inl hα5)
      have hS0_clause : 3 ∣ (P.α + 1) / 2 →
          eulerPreimagesValSum P
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2)) ≤
            (P.α - 2) / 3 ∧
          (P.α = 5 →
            (∀ q ∈ eulerPreimages P, P.m.factorization q = 1 → ¬ (q ∣ (P.p + 1) / 2)) ∧
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 - P.p + 1)).card ≤ 3 ∧
            ((eulerPreimages P).filter
              (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.p ^ 2 + P.p + 1)).card ≤ 3) :=
        fun hk3 ↦ lock_b_mod_six_eq_five_s0_s1_s2_pure_nat hodd P hα5 hk3
      by_cases hKd : omega P.index ≤ K_d
      · by_cases hs : P.s ^ b ≤ (P.p ^ P.α) ^ a
        · have hn_lt := (hT1.2.2 K hABC |>.1 a b K_d X_s hα5 hb_pos hab hKd hXs hs).2
          exact lt_of_lt_of_le hn_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB_niel))
        · by_cases hhalf :
              (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
              (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
              (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
                ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
                 (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
                    s₁ ≤ S) ∨
                 (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
                    (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
                    s₂ ≤ S)))
          · have hn_lt := (hT1.2.2 K hABC |>.2.1 K_d S X_S hα5 hKd hXS hhalf).2
            exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB_niel))
          · by_cases hpair5 : P.α = 5 ∧
                ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
                    P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
                    s₁ * s₂ ≤ S) ∨
                 (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
                    (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
                    s₀ * s₂ ≤ S))
            · have hn_lt := ((alpha_five_pairwise_nielsen_and_finite_of_abc K_d S).1
                K hABC X_S hXS n hodd hperf P hpair5.1 hKd hpair5.2).2
              exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB_niel))
            · exfalso
              refine hResC_alpha_ge5
                { hα5 := hα5, hp_lt := hp_lt, hrad_gt := hrad_gt, hn17 := hn17, hω6 := hω6,
                  hm984 := hm_ge, hd157 := hd_ge,
                  hbranch := Or.inr ⟨by omega, ?_, ?_, ?_, ?_⟩,
                  hpre_card := ⟨hS_card.2.1, hS_card.2.2.1⟩,
                  hrad8_tight := hrad8_262, hrad50_31 := hrad50_31, hrad35 := h35_rad,
                  hphi3_div := fun q hq hqsv ↦ alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq hqsv,
                  hmiracle := hmir_full, hS0_div := hS0_clause, hkanold := hkan }
              · intro sB y hsB hy hB_eq; by_contra hle
                exact hhalf (Or.inl ⟨sB, y, hsB, hy, hB_eq, by omega⟩)
              · intro hα_eq5
                refine ⟨fun s₁ s₂ z₁ z₂ hs₁ hs₂ hz₁ hz₂ hF1 hF2 ↦ ?_,
                  fun s₀ s₂ y₀ z₂ hs₀ hs₂ hy₀ hz₂ hF0 hF2 ↦ ?_⟩
                · by_contra hle; exact hpair5 ⟨hα_eq5, Or.inl ⟨s₁, s₂, z₁, z₂, hs₁, hs₂, hz₁, hz₂, hF1, hF2, by omega⟩⟩
                · by_contra hle; exact hpair5 ⟨hα_eq5, Or.inr ⟨s₀, s₂, y₀, z₂, hs₀, hs₂, hy₀, hz₂, hF0, hF2, by omega⟩⟩
              · intro hα9 sA x hsA hx hA_eq; by_contra hle
                exact hhalf (Or.inr (Or.inl ⟨hα9, sA, x, hsA, hx, hA_eq, by omega⟩))
              · intro hα17 hk3
                refine ⟨fun s₀ y₀ hs₀ hy₀ h0_eq ↦ ?_, fun s₁ z₁ hs₁ hz₁ h1_eq ↦ ?_,
                  fun s₂ z₂ hs₂ hz₂ h2_eq ↦ ?_⟩
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inl ⟨s₀, y₀, hs₀, hy₀, h0_eq, by omega⟩⟩))
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inr (Or.inl ⟨s₁, z₁, hs₁, hz₁, h1_eq, by omega⟩)⟩))
                · by_contra hle; exact hhalf (Or.inr (Or.inr ⟨hα17, hk3, Or.inr (Or.inr ⟨s₂, z₂, hs₂, hz₂, h2_eq, by omega⟩)⟩))
      · exfalso
        exact hResC_alpha_ge5
          { hα5 := hα5, hp_lt := hp_lt, hrad_gt := hrad_gt, hn17 := hn17, hω6 := hω6,
            hm984 := hm_ge, hd157 := hd_ge, hbranch := Or.inl (by omega),
            hpre_card := ⟨hS_card.2.1, hS_card.2.2.1⟩,
            hrad8_tight := hrad8_262, hrad50_31 := hrad50_31, hrad35 := h35_rad,
            hphi3_div := fun q hq hqsv ↦ alpha_ge_five_sigma_p_divisors_phi3_pure_nat hodd P hα5 hq hqsv,
            hmiracle := hmir_full, hS0_div := hS0_clause, hkanold := hkan }
    · have hp_lt : P.p < P.m :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mpr (by omega)
      obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      by_cases hcap3 : IsLockCOmegaThreeCapturedV3 P q₀
      · exfalso
        have hrad_v3 := lock_c_omega_three_captured_v3_explicit_rad_bound
          K hABC M₀ M₉₆ M₄₈₀ hM₀ hM₉₆ hM₄₈₀ n hodd hperf P q₀ hcap3
        exact absurd (le_trans (le_of_lt hrad_v3) hR_v3) hrad
      · have hcap2 : ¬ IsLockCOmegaThreeCapturedV2 P q₀ := fun h2 ↦ hcap3 (Or.inl h2)
        by_cases hsm : omega P.index ≤ K_d ∧ 3 ≤ P.m.factorization q₀ ∧
              eulerGeneratorCofactor P q₀ * P.s ≤ M
        · have hn_lt := (hT1.2.2 K hABC |>.2.2 K_d M V hα1 hsm.1 hV q₀ hq₀ hp_dvd hsm.2.1 hsm.2.2).2
          exact lt_of_lt_of_le hn_lt (le_trans (le_max_right _ _) hB_niel)
        · exfalso
          have hT2 := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
            n hodd hperf P hα1 q₀ hq₀ hp_dvd
          dsimp only at hT2
          have hT3 := alpha_one_cofactor_lte_decomposition_and_small_rigidity
            n hodd hperf P hα1 q₀ hq₀ hp_dvd
          dsimp only at hT3
          have hdich := odd_perfect_radical_master_dichotomy_v4 n hodd hperf P
          have hT17 := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀ hp_dvd
          have h345 : 345 ≤ radical P.index := (hT2.2.2.2.2.2.1 hω3).1
          have hm₀_3315 : 3315 ≤ nonGeneratorPart P q₀ := hT2.1.2.2.1
          have hd_univ : 10989227 ≤ P.index := hT2.1.2.2.2.2.1
          have he1_403 : P.m.factorization q₀ = 1 →
              403 * q₀ ^ 2 ≤ P.index ∧
              1402843 * P.p ^ 2 < 7082 * P.m ^ 2 ∧
              1402843 * P.p ^ 3 < 7082 * n := fun he1 ↦
            let h := alpha_one_euler_gen_exp_one_index_and_ratio_bounds
              hodd hperf P hα1 hq₀ he1 hp_dvd
            ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
          have hm14 : P.m ≤ 14 * P.p → 2 ≤ P.m.factorization q₀ :=
            (alpha_one_euler_gen_exp_ge_two_of_m_le_fourteen_mul_p
              hodd hperf P hα1 hq₀ hp_dvd).1
          have hω3_ne1 : omega P.index = 3 → P.m.factorization q₀ ≠ 1 := fun hω3_eq he1 ↦
            hrad (rad_bound_of_hR_v10_e0_one_as K hABC R M₄₈₀ hM₄₈₀ hR_480 hodd hperf P
              hα1 hω3_eq hq₀ hp_dvd he1)
          have he1_imp_ω4 : P.m.factorization q₀ = 1 → 4 ≤ omega P.index := fun he1 ↦ by
            by_contra hlt4
            exact hω3_ne1 (by omega) he1
          have hω3_ge2 : omega P.index = 3 → 2 ≤ P.m.factorization q₀ := fun hω3_eq ↦ by
            have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
            have he1_pos : 1 ≤ P.m.factorization q₀ :=
              ((Nat.prime_of_mem_primeFactors hq₀).dvd_iff_one_le_factorization hm_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors hq₀)
            have hne1 := hω3_ne1 hω3_eq
            omega
          have hω3_ne4 : omega P.index = 3 → P.m.factorization q₀ ≠ 4 := fun hω3_eq he4 ↦
            hrad (rad_bound_of_hR_v10_e0_four_as K hABC R M₀ M₉₆ hM₀ hM₉₆ hR_29a hodd hperf P
              hα1 hω3_eq hq₀ hp_dvd he4)
          by_cases hg1 : eulerGeneratorCofactor P q₀ = 1
          · have huniq : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
                P.m.factorization q₀ = 2 := by
              intro hω3_eq hmax
              obtain ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀⟩ :=
                omega_three_q0_max_pair_as hodd hperf P hα1 hω3_eq hq₀ hp_dvd hmax
              have he_ge2 := hω3_ge2 hω3_eq
              have he_ne4 := hω3_ne4 hω3_eq
              have he_ne3 : P.m.factorization q₀ ≠ 3 := fun he3 ↦
                hcap2 (Or.inr ⟨hα1, hω3_eq, hq₀, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inl ⟨he3, hg1⟩⟩⟩)
              have he_lt5 : ¬ (5 ≤ P.m.factorization q₀) := fun he5 ↦
                hcap2 (Or.inr ⟨hα1, hω3_eq, hq₀, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inr he5⟩⟩)
              omega
            refine hResC_g1 q₀
              { hα1 := hα1, hp_lt := hp_lt, hrad_gt := hrad_gt, hω3 := hω3, hrad345 := h345,
                hn17 := hn17, hω6 := hω6, hm984 := hm_ge, hq₀_m := hq₀, hp_dvd := hp_dvd,
                hg1 := hg1, hm₀_3315 := hm₀_3315, hd_univ := hd_univ,
                he1_bounds := fun he1 ↦
                  let h1 := hT2.2.2.2.1 he1; let h403 := he1_403 he1
                  ⟨h1.1, h1.2.2.1, h403.1, h403.2.1, h403.2.2⟩,
                he2_bounds := fun he2 ↦ ⟨(hT2.2.2.2.2.1 he2).1, (hT2.2.2.2.2.1 he2).2.2.1⟩,
                hm14 := hm14, hnot_capV3 := hcap3,
                hKd_s := fun hKd he3 ↦ by
                  by_contra hle; exact hsm ⟨hKd, he3, by rw [hg1, one_mul]; omega⟩,
                hrad8_tight := hrad8_262, hrad_dich := hdich, hbigOmega := hT17,
                he1_g1_struct := fun he1 ↦
                  let h1 := alpha_one_e0_one_g_one_s_ne_one_and_mod_twelve hodd hperf P hα1 hq₀ hp_dvd he1 hg1
                  let h2 := alpha_one_e0_one_g_one_pure_v_val_sum_le_one hodd hperf P hα1 hq₀ hp_dvd he1 hg1
                  ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.1⟩,
                he1_imp_ω4 := he1_imp_ω4, hω3_ge2 := hω3_ge2, hω3_ne4 := hω3_ne4,
                hω3_qmax_eq2 := huniq, hkanold := hkan }
          · have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
              (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
            have hg_gt1 : 1 < eulerGeneratorCofactor P q₀ := by omega
            have hg3_spec : eulerGeneratorCofactor P q₀ = 3 →
                P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1 := fun hg3 ↦
              let h3 := hT3.2.2.2.1 hg3; ⟨h3.1, h3.2.1, h3.2.2.2.1⟩
            have hω3_g_ne3 : omega P.index = 3 → eulerGeneratorCofactor P q₀ ≠ 3 := fun hω3_eq hg3 ↦ by
              have := (hg3_spec hg3).1; have := hω3_ge2 hω3_eq; omega
            have hdich_qmax : omega P.index = 3 → (∀ q ∈ P.index.primeFactors, q ≤ q₀) →
                P.m.factorization q₀ = 2 ∨ P.m.factorization q₀ = 3 := by
              intro hω3_eq hmax
              obtain ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀⟩ :=
                omega_three_q0_max_pair_as hodd hperf P hα1 hω3_eq hq₀ hp_dvd hmax
              have he_ge2 := hω3_ge2 hω3_eq
              have he_ne4 := hω3_ne4 hω3_eq
              have he_lt5 : ¬ (5 ≤ P.m.factorization q₀) := fun he5 ↦
                hcap2 (Or.inr ⟨hα1, hω3_eq, hq₀, hp_dvd, Or.inl ⟨q₁, q₂, hpf_eq, hq₁₂, hq₂₀, Or.inr he5⟩⟩)
              omega
            refine hResC_gt1 q₀
              { hα1 := hα1, hp_lt := hp_lt, hrad_gt := hrad_gt, hω3 := hω3, hrad345 := h345,
                hn17 := hn17, hω6 := hω6, hm984 := hm_ge, hq₀_m := hq₀, hp_dvd := hp_dvd,
                hg_gt1 := hg_gt1, hm₀_3315 := hm₀_3315, hd_univ := (hT2.2.2.1 hg_gt1).1,
                he1_bounds := fun he1 ↦
                  let h1 := hT2.2.2.2.1 he1; let hobs := hT3.2.1 he1; let h403 := he1_403 he1
                  ⟨h1.1, h1.2.2.2 hg_gt1, hobs.2.1, hobs.2.2, h403.1, h403.2.1, h403.2.2⟩,
                he2_bounds := fun he2 ↦
                  let h2 := hT2.2.2.2.2.1 he2; ⟨h2.1, h2.2.2.2 hg_gt1⟩,
                hg3_spec := hg3_spec,
                hg5_spec := fun hg5 ↦ let h5 := hT3.2.2.2.2 hg5; ⟨h5.1, h5.2.1, h5.2.2.2.1⟩,
                hm14 := hm14, hnot_capV3 := hcap3,
                hKd_gs := fun hKd he3 ↦ by by_contra hle; exact hsm ⟨hKd, he3, by omega⟩,
                hrad8_tight := hrad8_262, hrad_dich := hdich, hbigOmega := hT17,
                he1_imp_ω4 := he1_imp_ω4, hω3_ge2 := hω3_ge2, hω3_ne4 := hω3_ne4,
                hω3_g_ne3 := hω3_g_ne3, hω3_qmax_eq23 := hdich_qmax, hkanold := hkan }

/-! ### Part 0 — Unconditional master synthesis (0 *abc*, 0 `Poly = 0`) -/

/-- **[Part 0 — Thm 1: Unconditional master synthesis (0 *abc*, 0 `Poly = 0`)]**:
Consolidates all **100% unconditional** bounds and obstructions proved in Lean 4:
1. `10^17 ≤ n`, `6 ≤ ω(n)` (full Kühnel), `984555 ≤ P.m`, `15 * radical P.m ≤ P.m`,
   `15 ≤ bigOmega n` (and `19 ≤ bigOmega n` if `5 ≤ α`), `¬ (3 ∣ n) → 8 ≤ ω(n)`;
2. Tight radical regime: `2621440 * (radical n)^8 < n^5`, dichotomy
   `(radical n)^50 < n^31 ∨ 327 * (P.m / radical P.m)^4 * (radical n)^8 < n^5`,
   `5 ≤ α → (radical n)^50 < n^31`, and `2^21 * (radical n)^8 < n^5` for **every perfect number `n > 33550336`**;
3. Kanold uniform-exponent exclusions (`e ∉ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}`);
4. Pure-`ℕ` structural lemmas (`T17-B`, nuclear `T27` `σ(t^(2e)) ≠ 3^a`, `T28a` product miracle
   on `ω(d) = 3, q₀ = q_max`, `49 ∤ Φ₇`, and Sector 2 obstructions `T28b` / `T29a`). -/
theorem odd_perfect_unconditional_master_summary (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    -- 1. Unconditional lower bounds (`10^17`, `ω(n) ≥ 6`, `m ≥ 984555`, `Ω(n) ≥ 15`)
    (10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 984555 ≤ P.m ∧
      15 * radical P.m ≤ P.m ∧ 15 ≤ bigOmega n ∧
      (5 ≤ P.α → 19 ≤ bigOmega n) ∧
      (¬ (3 ∣ n) → 8 ≤ omega n)) ∧
    -- 2. Tight radical regime (odd perfect numbers + all perfect numbers > 33550336)
    (2621440 * (radical n) ^ 8 < n ^ 5 ∧
      ((radical n) ^ 50 < n ^ 31 ∨ 327 * (P.m / radical P.m) ^ 4 * (radical n) ^ 8 < n ^ 5) ∧
      (5 ≤ P.α → (radical n) ^ 50 < n ^ 31) ∧
      (∀ N : ℕ, Nat.Perfect N → 33550336 < N → 2097152 * (radical N) ^ 8 < N ^ 5)) ∧
    -- 3. 10 Kanold uniform exponents excluded
    KanoldUniformExclusions P ∧
    -- 4. T17-B (`ω(n) + Ω(g) ≤ Ω(d) + 2`) & T27 (`σ(t^(2e)) ≠ 3^a`)
    (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      omega n + bigOmega (eulerGeneratorCofactor P q₀) ≤ bigOmega P.index + 2 ∧
      n < 2 ^ (4 ^ (bigOmega P.index + 2))) ∧
    (∀ {t e a : ℕ}, t.Prime → 1 ≤ e → σ 1 (t ^ (2 * e)) ≠ 3 ^ a) ∧
    -- 5. T28a: Universal product miracle on `ω(d) = 3, q₀ = q_max`
    (P.α = 1 → ∀ {q₁ q₂ q₀ : ℕ}, q₁ < q₂ → q₂ < q₀ →
      P.index.primeFactors = {q₁, q₂, q₀} →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      let e₁ := P.m.factorization q₁
      let e₂ := P.m.factorization q₂
      let g := eulerGeneratorCofactor P q₀
      let a₀ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₀
      let b₀ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₀
      let a₂ := (σ 1 (q₁ ^ (2 * e₁))).factorization q₂
      let b₁ := (σ 1 (q₂ ^ (2 * e₂))).factorization q₁
      let g₁ := g.factorization q₁
      let g₂ := g.factorization q₂
      g * q₁ ^ (2 * e₁ - g₁ - b₁) * q₂ ^ (2 * e₂ - g₂ - a₂) < q₀ ^ (a₀ + b₀)) ∧
    -- 6. Pure-`ℕ` T28b & T29a (`49 ∤ Φ₇`, `(1,1)/(2,2)/(3,3)`, Sector 2)
    (∀ x : ℕ, ¬ (49 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)) ∧
    (∀ {q₁ q₂ q₀ e a₂ b₁ : ℕ}, q₁.Prime → q₂.Prime → q₀.Prime → q₁ < q₂ → q₂ < q₀ →
      (e = 1 ∨ e = 2 ∨ e = 3) →
      σ 1 (q₁ ^ (2 * e)) = q₂ ^ a₂ * q₀ → σ 1 (q₂ ^ (2 * e)) = q₁ ^ b₁ * q₀ → False) ∧
    (∀ {q₀ q_b q₃ u a₀ : ℕ}, q₀.Prime → q_b.Prime → q₃.Prime →
      3 ≤ q₀ → q_b < q₃ → 1 ≤ u →
      q_b ^ 2 + q_b + 1 = q₀ ^ u * q₃ → q₃ ^ 2 + q₃ + 1 = q₀ ^ a₀ * q_b →
      ((q₀ ^ 2 + q₀ + 1 ∣ q_b * q₃) ∨ (q₀ ^ 6 + q₀ ^ 3 + 1 ∣ q_b * q₃)) → False) := by
  have hn17 : 10 ^ 17 ≤ n := by
    by_contra hlt; exact no_odd_perfect_below_10_pow_17 n (by omega) hodd hperf
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hΩ := odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P
  have hΩ15 : 15 ≤ bigOmega n := by have := hΩ.2.1; omega
  have hΩ19 : 5 ≤ P.α → 19 ≤ bigOmega n := fun hα5 ↦ by have := (hΩ.2.2.2.1 hα5).1; omega
  refine ⟨⟨hn17, hω6, m_ge_984555 n hodd hperf P,
      (fifteen_mul_radical_m_le n hodd hperf P).1, hΩ15, hΩ19,
      eight_le_omega_of_not_three_dvd n hodd hperf⟩,
    ⟨(odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1,
      odd_perfect_radical_master_dichotomy_v4 n hodd hperf P,
      fun hα5 ↦ odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H
        n hodd hperf P (Or.inl hα5),
      fun N hNp hNgt ↦ perfect_radical_pow_eight_tight_v4_all_perfect.2.2.1 N hNp hNgt⟩,
    kanold_uniform_exclusions_as hodd hperf P,
    fun hα1 q₀ hq₀ hp_dvd ↦
      let h := alpha_one_omega_le_bigOmega_index_add_two hodd hperf P hα1 hq₀ hp_dvd
      ⟨h.1, h.2.2⟩,
    fun ht he ↦ sigma_prime_pow_ne_three_pow ht he,
    fun hα1 {_q₁ _q₂ _q₀} h12 h20 hpf hq₀ hp_dvd ↦
      (omega_three_q0_max_universal_product_miracle_pure_nat hodd hperf P hα1 h12 h20 hpf hq₀ hp_dvd).2.2.2.2.2.2.1,
    not_49_dvd_phi7_pure_nat,
    fun hq₁ hq₂ hq₀ h12 h20 he h1 h2 ↦
      omega_three_q0_max_equal_small_exps_impossible_pure_nat hq₁ hq₂ hq₀ h12 h20 he h1 h2,
    fun hq₀ hqb hq3 h3 hlt hu h1 h2 hor ↦
      sector2_v1_eb1_ab1_e0_four_impossible_pure_nat hq₀ hqb hq3 h3 hlt hu h1 h2 hor⟩

/-! ### Part A — Master reductions under *abc* alone (`6` flat locks, 0 `Poly = 0`, anti-`IMP-12`) -/

/-- **[Part A — Thm 2: Universal effective upper bound under `EffectiveABC` + 6 flat locks (0 `Poly = 0`)]**:
Under `EffectiveABCConjectureStmt K` and the absence of the 6 flat residual locks, every odd
perfect number satisfies `n < B` for the single explicit bound `B`. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · have hp_lt_m : P.p < P.m := by rwa [hα1, pow_one] at hp_lt
      have hω2_ge : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt_m
      rcases (by omega : omega P.index = 2 ∨ 3 ≤ omega P.index) with hω2 | hω3
      · have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans (hABC (1 / 24) (by norm_num)).1 hM₀)
        have hR_M₀ : M₀ ^ 9 ≤ R := by
          have h1 : M₀ ^ 9 ≤ 9 ^ 21 * M₀ ^ 33 := by
            calc
              M₀ ^ 9 = 1 * M₀ ^ 9 := (one_mul _).symm
              _ ≤ 9 ^ 21 * M₀ ^ 33 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hM₀_ge1 (by decide))
          exact le_trans h1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR_v10))
        rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
          hrad_lt | hsurv
        · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
            hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P (le_trans (le_of_lt hrad_lt) hR_M₀)
          exact lt_of_le_of_lt hle hB_rad
        · exact lt_of_lt_of_le
            (s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉ n hodd hperf P hα1 hω2 hsurv)
            hB_s1s2
      · exact lock_c_effective_bound_as K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
          X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v10 hXs hXS hV hB_rad hB_niel
          n hodd hperf P (hResC_alpha_ge5 n hodd hperf P)
          (hResC_g1 n hodd hperf P) (hResC_gt1 n hodd hperf P) (Or.inr ⟨hα1, hω3⟩)
    · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact lock_c_effective_bound_as K hABC a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₄₈₀
        X_s X_S V B hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₄₈₀ hR_v10 hXs hXS hV hB_rad hB_niel
        n hodd hperf P (hResC_alpha_ge5 n hodd hperf P)
        (hResC_g1 n hodd hperf P) (hResC_gt1 n hodd hperf P) (Or.inl ⟨hα5, hp_lt⟩)
    · exact lock_b_effective_bound_as K hABC a b hb_pos hab R S B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B
        hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hR_v10 hB_s hB_S hB_rad hB_s1s2 hB_192 n hodd hperf P
        (hResB_not3 n hodd hperf P) (hResB_alpha5 n hodd hperf P) (hResB_alpha_ge17 n hodd hperf P)
        hα5 hm_lt

/-- **[Part A — Thm 3: Master reduction under `EffectiveABC` alone (anti-`IMP-12`, 0 `Poly = 0`)]**:
Under `EffectiveABCConjectureStmt K` and a **single** finite verification `GoalNoOddPerfectBelowStmt B`,
reduces `OddPerfectTarget` to the 6 flat residual locks. -/
theorem no_odd_perfect_of_effective_abc_and_locks
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K (1 / 192) < (M₁₉₂ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False) :
    OddPerfectTarget := fun n hodd hperf ↦
  hBelow n (odd_perfect_lt_bound_of_effective_abc_and_locks K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1 n hodd hperf)
    hodd hperf

/-- **[Part A — Thm 4: Master reduction under `NTermABC` (anti-`IMP-12`, 0 `Poly = 0`)]**:
Specialization of `no_odd_perfect_of_effective_abc_and_locks` via `K 3`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hM₉₆ : max (K 3 (1 / 96)) 1 ≤ (M₉₆ : ℝ))
    (hM₁₉₂ : K 3 (1 / 192) < (M₁₉₂ : ℝ))
    (hM₂₃₉ : K 3 (1 / 239) < (M₂₃₉ : ℝ))
    (hM₄₈₀ : max (K 3 (1 / 480)) 1 ≤ (M₄₈₀ : ℝ))
    (hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R)
    (hXs : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K 3 (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hB_192 : M₁₉₂ ^ 1411 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R K_d M n P q₀ → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₉₆ hM₁₉₂ hM₂₃₉ hM₄₈₀ hR_v10 hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_niel hB_s1s2 hB_192 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17 hResC_alpha_ge5 hResC_g1 hResC_gt1

/-- **[Part A — Thm 5: Finiteness & upper bound under `BakerExplicitABC` + 6 flat locks (0 `Poly = 0`)]**:
Under `BakerExplicitABCStmt` and the 6 flat residual locks (for an arbitrary parameter `R₀`), the set
of odd perfect numbers is bounded and finite. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBNot3 a b R₀ S n P → False)
    (hResB_alpha5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlpha5 a b R₀ S n P → False)
    (hResB_alpha_ge17 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockBAlphaGe17 a b R₀ S n P → False)
    (hResC_alpha_ge5 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ResLockCAlphaGe5 a b R₀ K_d S n P → False)
    (hResC_g1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3G1 R₀ K_d M n P q₀ → False)
    (hResC_gt1 : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀, ResLockCOmegaGe3GGt1 R₀ K_d M n P q₀ → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192))
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  set R : ℕ := max R₀ (max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := le_max_right _ _
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  obtain ⟨X_s, hXs₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b))
  obtain ⟨X_S, hXS₀⟩ :=
    exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
  obtain ⟨V, hV₀⟩ := exists_nat_gt (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_rad : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B_niel : ℕ := max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
    (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))
  set B_s1s2 : ℕ := 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
  set B_192 : ℕ := M₁₉₂ ^ 1411
  set B : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel (max B_s1s2 B_192))
  have hBA_le : B_A ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBs_le : B_s ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBS_le : B_S ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ X_s X_S V B
    (le_max_right _ _) (lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1))
    (lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1))
    (le_max_right _ _) (lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1))
    hM₀ hM₉₆.le hM₁₉₂ hM₂₃₉ hM₄₈₀.le hR_v10 hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (fun n ho hp P h ↦ hResB_not3 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P h ↦ hResB_alpha5 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P h ↦ hResB_alpha_ge17 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P h ↦ hResC_alpha_ge5 n ho hp P { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P q₀ h ↦ hResC_g1 n ho hp P q₀ { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
    (fun n ho hp P q₀ h ↦ hResC_gt1 n ho hp P q₀ { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt })
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Part B — Master assembly under `JointRadicalBoundStmt` ALONE (`5` flat locks, 0 `Poly_plane`) -/

/-- **[Part B — Thm 6: Reduction to 5 flat locks under `JointRadicalBoundStmt` ALONE (`0 Poly_plane`)]**:
Under `JointRadicalBoundStmt` alone (which implies effective *abc* via `exists_effective_abc_of_jointRadicalBound`):
- **`ResLockBAlpha5` is 100% eliminated** (`6 → 5` residual locks);
- **100% of `ω(d) ≤ max K_d 3`** is closed (all `α ≥ 1`, all `e₀ ≥ 1`, all `g ≥ 1`) ⇒
  `4 ≤ omega P.index ∧ K_d < omega P.index` is guaranteed on **5/5** residual locks;
- `K_p < (eulerPreimages P).card` is guaranteed on `ResLockBNot3` and `ResLockBAlphaGe17`. -/
theorem odd_perfect_bounded_of_joint_radical_and_five_locks
    (hJ : JointRadicalBoundStmt)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d K_p S M : ℕ)
    (hResB_not3_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBNot3 a b R₀ S n P →
      4 ≤ omega P.index → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResB_alpha_ge17_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockBAlphaGe17 a b R₀ S n P →
      4 ≤ omega P.index → K_d < omega P.index → K_p < (eulerPreimages P).card → False)
    (hResC_alpha_ge5_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      ResLockCAlphaGe5 a b R₀ K_d S n P →
      4 ≤ omega P.index → K_d < omega P.index →
      (P.α = 5 → P.p ^ 8 ≤ P.m) →
      ((eulerPreimages P).card ≤ K_p →
        (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 ∧
        (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
        (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6)) → False)
    (hResC_g1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3G1 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False)
    (hResC_gt1_J : ∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, ∀ q₀,
      ResLockCOmegaGe3GGt1 R₀ K_d M n P q₀ →
      4 ≤ omega P.index → K_d < omega P.index → False) :
    ∃ (Poly_3A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_3D : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
      (Poly_std : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_ext : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (Poly_B : ∀ k : ℕ, MvPolynomial (Fin k) ℚ)
      (Poly_A : ∀ k : ℕ, MvPolynomial (Fin (k + 1)) ℚ)
      (B : ℕ),
      (∀ k, Poly_3A k ≠ 0) ∧ (∀ r, Poly_3D r ≠ 0) ∧
      (∀ k, Poly_std k ≠ 0) ∧ (∀ k, Poly_ext k ≠ 0) ∧
      (∀ k, Poly_B k ≠ 0) ∧ (∀ k, Poly_A k ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ (P : OddPerfectParams n) (k : ℕ) (q : Fin k → ℕ),
          Function.Injective q →
          Finset.image q Finset.univ = P.index.primeFactors →
          (5 ≤ P.α → k ≤ max K_d 3 →
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1))) (stdDPoint P q))
              (Poly_3A k) ≠ 0) →
          (5 ≤ P.α → (P.α = 5 ∨ (eulerPreimages P).card ≤ K_p) →
            MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_3D (eulerPreimages P).card) ≠ 0) →
          (P.α = 1 → k ≤ max K_d 3 → MvPolynomial.aeval (stdDPoint P q) (Poly_std k) ≠ 0) →
          (P.α = 1 → k ≤ max K_d 3 → ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            MvPolynomial.aeval (stdDExtraPoint P q r) (Poly_ext k) ≠ 0) →
          (P.α = 1 → k ≤ max K_d 3 → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) (Poly_B k) ≠ 0) →
          (P.α = 1 → k ≤ max K_d 3 → ∀ i₀ : Fin k, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) →
            ∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors →
            q i₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
            MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) (Poly_A k) ≠ 0) →
          n < B := by
  classical
  obtain ⟨K, hABC⟩ := exists_effective_abc_of_jointRadicalBound hJ
  obtain ⟨Poly_3A, Poly_std, Poly_ext, Poly_B, Poly_A, B_allK,
    hP3A_ne, hPstd_ne, hPext_ne, hPB_ne, hPA_ne, hallK⟩ :=
    odd_perfect_bounded_omega_d_complete_of_joint_radical hJ (max K_d 3)
  obtain ⟨Poly_3D_base, B_3D_B, B_3D_C1, hP3Db_ne, h3D⟩ :=
    lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound hJ (max K_p 5)
  obtain ⟨Poly_T19, B_T19_JRB, hPT19_ne, hT19_JRB⟩ :=
    lock_b_alpha_ge_nine_and_seventeen_joint_radical_upgrade hJ K_p
  let Poly_3D : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ := fun r ↦ Poly_3D_base r * Poly_T19 r
  have hP3D_ne : ∀ r, Poly_3D r ≠ 0 := fun r ↦ mul_ne_zero (hP3Db_ne r) (hPT19_ne r)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₉₆, hM₉₆⟩ := exists_nat_gt (max (K (1 / 96)) 1)
  obtain ⟨M₁₉₂, hM₁₉₂⟩ := exists_nat_gt (K (1 / 192))
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  obtain ⟨M₄₈₀, hM₄₈₀⟩ := exists_nat_gt (max (K (1 / 480)) 1)
  set R : ℕ := max R₀ (max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745))
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_v10 : max (max (9 ^ 21 * M₀ ^ 33) (M₉₆ ^ 169)) (M₄₈₀ ^ 745) ≤ R := le_max_right _ _
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  obtain ⟨X_s, hXs₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b))
  obtain ⟨X_S, hXS₀⟩ :=
    exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
  obtain ⟨V, hV₀⟩ := exists_nat_gt (K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_rad : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B_niel : ℕ := max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
    (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))
  set B_s1s2 : ℕ := 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
  set B_192 : ℕ := M₁₉₂ ^ 1411
  set B_volA : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max B_niel (max B_s1s2 B_192))
  set B : ℕ := max B_volA (max B_allK (max (max B_3D_B B_3D_C1) B_T19_JRB))
  have hB_volA_le : B_volA ≤ B := le_max_left _ _
  have hB_allK_le : B_allK ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB_3DB_le : B_3D_B ≤ B :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hB_3DC1_le : B_3D_C1 ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hB_T19_le : B_T19_JRB ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Poly_3A, Poly_3D, Poly_std, Poly_ext, Poly_B, Poly_A, B,
    hP3A_ne, hP3D_ne, hPstd_ne, hPext_ne, hPB_ne, hPA_ne,
    fun n hodd hperf P k q hq_inj hq_img hne_3A hne_3D hne_std hne_ext hne_B hne_A ↦ ?_⟩
  have hω_eq : omega P.index = k := by
    unfold omega; rw [← hq_img, Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
  by_cases hlt : n < B
  · exact hlt
  · exfalso
    have hBn : B ≤ n := Nat.le_of_not_lt hlt
    by_cases hk_le : k ≤ max K_d 3
    · have hltK := hallK n hodd hperf P k q hk_le hq_inj hq_img
        (fun hα5 ↦ hne_3A hα5 hk_le) (fun hα1 ↦ hne_std hα1 hk_le)
        (fun hα1 ↦ hne_ext hα1 hk_le) (fun hα1 ↦ hne_B hα1 hk_le) (fun hα1 ↦ hne_A hα1 hk_le)
      exact hlt (lt_of_lt_of_le hltK hB_allK_le)
    · have hω4 : 4 ≤ omega P.index := by omega
      have hKd_lt : K_d < omega P.index := by omega
      have hBA_le : B_A ≤ B_volA := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hBs_le : B_s ≤ B_volA := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hBS_le : B_S ≤ B_volA := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hB_rad_lt : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B_volA :=
        lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
      have hB_niel_le : B_niel ≤ B_volA := le_trans (le_max_left _ _) (le_max_right _ _)
      have hB_s1s2_le : B_s1s2 ≤ B_volA :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hB_192_le : B_192 ≤ B_volA :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hB₁_lt : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
        lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
      have hBp_lt : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
        lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
      have hB₂_lt : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
        lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
      rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
      · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
        · have hn_volA := lock_c_effective_bound_as K hABC a b hb_pos hab R K_d S M B₁ B_p B₂
            M₀ M₉₆ M₄₈₀ X_s X_S V B_volA (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
            hM₀ hM₉₆.le hM₄₈₀.le hR_v10 hXs₀.le hXS₀.le hV₀.le hB_rad_lt hB_niel_le n hodd hperf P
            (fun h ↦ by have := h.hα5; omega)
            (fun q₀ h ↦ hResC_g1_J n hodd hperf P q₀
              { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt } hω4 hKd_lt)
            (fun q₀ h ↦ hResC_gt1_J n hodd hperf P q₀
              { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt } hω4 hKd_lt)
            (Or.inr ⟨hα1, by omega⟩)
          exact hlt (lt_of_lt_of_le hn_volA hB_volA_le)
        · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
          obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
            dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
          have hltA : n < B_volA :=
            Nat.cast_lt.mp (lt_of_lt_of_le hn_lt (le_trans hB_A₀.le (by exact_mod_cast hBA_le)))
          exact hlt (lt_of_lt_of_le hltA hB_volA_le)
      · have hsplit3D : (P.α = 5 ∨ (eulerPreimages P).card ≤ K_p) →
            MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_3D_base (eulerPreimages P).card) ≠ 0 ∧
            MvPolynomial.aeval (eulerPreimagesPoint P) (Poly_T19 (eulerPreimages P).card) ≠ 0 := by
          intro hcond
          have h := hne_3D hα5 hcond
          dsimp only [Poly_3D] at h; rw [map_mul] at h; exact mul_ne_zero_iff.mp h
        rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
        · have hp8_if_5 : P.α = 5 → P.p ^ 8 ≤ P.m := by
            intro hα5_eq; by_contra hm8
            have hcard5 : (eulerPreimages P).card ≤ max K_p 5 := by
              have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
              exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
            have hm5_lt : P.m ^ 5 < (P.p ^ P.α) ^ 8 := by
              have hpow5 : P.m ^ 5 < (P.p ^ 8) ^ 5 := Nat.pow_lt_pow_left (by omega) (by decide)
              rw [hα5_eq]; simpa only [← pow_mul, show 8 * 5 = 5 * 8 by decide] using hpow5
            have hn3D := (h3D n hodd hperf P hα5 hcard5 (hsplit3D (Or.inl hα5_eq)).1).2 hm5_lt
            exact hlt (lt_of_lt_of_le hn3D hB_3DC1_le)
          have hKp_clause : (eulerPreimages P).card ≤ K_p →
              (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 ∧
              (9 ≤ P.α → (P.p ^ P.α) ^ 7 < P.m ^ 4) ∧
              (17 ≤ P.α → (P.p ^ P.α) ^ 11 < P.m ^ 6) := by
            intro hcardKp
            have hsp := hsplit3D (Or.inr hcardKp)
            have hp85 : (P.p ^ P.α) ^ 8 ≤ P.m ^ 5 := by
              by_contra hm5
              have hn3D := (h3D n hodd hperf P hα5 (le_trans hcardKp (le_max_left _ _)) hsp.1).2 (by omega)
              exact hlt (lt_of_lt_of_le hn3D hB_3DC1_le)
            have hT19_upg := hT19_JRB n hodd hperf P hcardKp hsp.2 (le_trans hB_T19_le hBn)
            exact ⟨hp85, hT19_upg.1, hT19_upg.2⟩
          have hn_volA := lock_c_effective_bound_as K hABC a b hb_pos hab R K_d S M B₁ B_p B₂
            M₀ M₉₆ M₄₈₀ X_s X_S V B_volA (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
            hM₀ hM₉₆.le hM₄₈₀.le hR_v10 hXs₀.le hXS₀.le hV₀.le hB_rad_lt hB_niel_le n hodd hperf P
            (fun h ↦ hResC_alpha_ge5_J n hodd hperf P
              { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt } hω4 hKd_lt hp8_if_5 hKp_clause)
            (fun q₀ h ↦ by have := h.hα1; omega)
            (fun q₀ h ↦ by have := h.hα1; omega)
            (Or.inl ⟨hα5, hp_lt⟩)
          exact hlt (lt_of_lt_of_le hn_volA hB_volA_le)
        · by_cases hSp_le : P.α = 5 ∨ (eulerPreimages P).card ≤ K_p
          · have hcard_max : (eulerPreimages P).card ≤ max K_p 5 := by
              rcases hSp_le with hα5_eq | hKp
              · have := (eulerPreimages_sum_factorization_and_card_bounds P).2.2.1
                exact le_trans (by omega : (eulerPreimages P).card ≤ 5) (le_max_right _ _)
              · exact le_trans hKp (le_max_left _ _)
            have hn3D := (h3D n hodd hperf P hα5 hcard_max (hsplit3D hSp_le).1).1 hm_lt
            exact hlt (lt_of_lt_of_le hn3D hB_3DB_le)
          · have hα_ne5 : P.α ≠ 5 := fun h ↦ hSp_le (Or.inl h)
            have hKp_lt : K_p < (eulerPreimages P).card := by
              by_contra hle; exact hSp_le (Or.inr (by omega))
            have hnB : n < B_volA := lock_b_effective_bound_as K hABC a b hb_pos hab R S B₁ B_p B₂ M₀
              M₉₆ M₁₉₂ M₂₃₉ M₄₈₀ B_volA (le_max_right _ _) hB₁_lt hBp_lt (le_max_right _ _) hB₂_lt
              hM₀ hM₉₆.le hM₁₉₂ hR_v10
              (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
              (le_trans hB_S₀.le (by exact_mod_cast hBS_le)) hB_rad_lt hB_s1s2_le hB_192_le n hodd hperf P
              (fun h ↦ hResB_not3_J n hodd hperf P
                { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt } hω4 hKd_lt hKp_lt)
              (fun h ↦ hα_ne5 h.hα5)
              (fun h ↦ hResB_alpha_ge17_J n hodd hperf P
                { h with hrad_gt := lt_of_le_of_lt hR₀_le h.hrad_gt } hω4 hKd_lt hKp_lt)
              hα5 hm_lt
            exact hlt (lt_of_lt_of_le hnB hB_volA_le)

/-! ### Part C — Unified global finiteness (4 *abc* variants, 0 `Poly = 0`) & Part D — Anti-*spoof* filter -/

/-- Unified predicate for the regimes captured without any `Poly = 0` hypersurface under *abc*. -/
@[expose] def IsGloballyCaptured (a b M R K_d S : ℕ) (S_p : Finset ℕ)
    {n : ℕ} (P : OddPerfectParams n) : Prop :=
  -- Dris narrow band, bounded radical, fixed prime support
  P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
  -- Lock B: `s^b ≤ (p^α)^a`, half-equations `sA, sB ≤ S`, individual factors `s₀, s₁, s₂ ≤ S`
  (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
    (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
      (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
      (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
      (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
      (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
            (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
         (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
            (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
            s₁ ≤ S) ∨
         (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
            (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
            s₂ ≤ S))))) ∨
  -- 100% of `α = 1 ∧ ω(d) = 2`
  (P.α = 1 ∧ omega P.index = 2) ∨
  -- `g = 1` with `m₀ ≤ M`
  (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
    P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
    eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
  -- `LockCOmegaGeThreeDeep` strata (`ω(d) ≤ K_d`)
  (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
    ∃ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
      eulerGeneratorCofactor P q₀ ∣ 2 * P.m.factorization q₀ + 1 ∧
      (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
      omega P.index + 4 ≤ 2 * P.m.factorization q₀) ∨
  (P.α = 1 ∧ omega P.index ≤ K_d ∧
    ∃ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
      3 ≤ P.m.factorization q₀ ∧ eulerGeneratorCofactor P q₀ * P.s ≤ M) ∨
  (5 ≤ P.α ∧ omega P.index ≤ K_d ∧
    (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
      (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
      (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∨
      (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
        ((∃ s₀ y₀ : ℕ, 0 < s₀ ∧ 0 < y₀ ∧
            (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧ s₀ ≤ S) ∨
         (∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧
            (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
            s₁ ≤ S) ∨
         (∃ s₂ z₂ : ℕ, 0 < s₂ ∧ 0 < z₂ ∧
            (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
            s₂ ≤ S))))) ∨
  -- `α = 5` pairs (`s₁·s₂`, `s₀·s₂ ≤ S`) & Candidate A
  (P.α = 5 ∧ (P.m < P.p ^ 5 ∨ omega P.index ≤ K_d) ∧
    ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₁ * s₂ ≤ S) ∨
     (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ s₀ * s₂ ≤ S))) ∨
  (P.α = 5 ∧ P.m < P.p ^ 5 ∧
    ∃ q ∈ eulerPreimages P,
      3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∨
      ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧ 4 ≤ P.m.factorization q)) ∨
  -- `IsLockCOmegaThreeCapturedV3` & parametric cuts `k ≤ K_d`
  (∃ q₀ : ℕ, IsLockCOmegaThreeCapturedV3 P q₀) ∨
  (P.α = 1 ∧ 2 ≤ omega P.index ∧ omega P.index ≤ K_d ∧
    ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
      ((∃ q_max ∈ P.index.primeFactors,
          (∀ q ∈ P.index.primeFactors, q ≤ q_max) ∧
          q_max ≠ q₀ ∧ omega P.index + 1 ≤ 2 * P.m.factorization q_max) ∨
       ((∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧
          3 * omega P.index + 3 ≤ 2 * P.m.factorization q₀) ∨
       (omega P.index ≤ 5 ∧ P.m.factorization q₀ = 4 ∧
          (∀ q ∈ P.index.primeFactors, q ≤ q₀) ∧ P.p ∣ q₀ ^ 2 + q₀ + 1))) ∨
  -- Lock B preimages (`T19`) & pure power (`CyclotomicReciprocityAndPurePower`)
  (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
    ((eulerPreimages P).card ≤ 2 ∨
     (17 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧ (eulerPreimages P).card = 3) ∨
     (P.α = 5 ∧ ∃ q ∈ eulerPreimages P,
       (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∧
       P.m.factorization q = 3) ∨
     (13 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 3) ∨
     (17 ≤ P.α ∧ P.p % 3 = 2 ∧ (eulerPreimages P).card ≤ 4) ∨
     (9 ≤ P.α ∧ ∃ q ∈ eulerPreimages P,
       29 * P.α + 77 ≤ 77 * (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p))) ∨
  (P.α = 1 ∧ omega P.index ≤ K_d ∧
    ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
      ∃ q ∈ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧
        σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c) ∨
  -- Product miracle & 100% elimination of `9 ≤ α ∧ p % 3 = 2` (`T22`)
  (P.m < P.p ^ P.α ∧
    ((9 ≤ P.α ∧ P.p % 3 = 2) ∨
     (5 ≤ P.α ∧ 25 * P.α + 2352 ≤ 97 * eulerPreimagesWeightedScore P) ∨
     (P.α = 5 ∧ (3 ≤ eulerPreimagesValSum P (eulerPreimagesPureU P) ∨
                 5 ≤ eulerPreimagesValSum P (eulerPreimagesNotS P) ∨
                 25 ≤ eulerPreimagesWeightedScore P ∨
                 (∀ q ∈ eulerPreimages P, 6 ≤ P.m.factorization q))))) ∨
  -- 100% of `α = 1 ∧ ω(d) = 3 ∧ e₀ = 1` (`T27`) & 100% of `α = 1 ∧ ω(d) = 3 ∧ e₀ = 4` (`T29a`)
  (P.α = 1 ∧ omega P.index = 3 ∧
    ∃ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ P.m.factorization q₀ = 1) ∨
  (P.α = 1 ∧ omega P.index = 3 ∧
    ∃ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ P.m.factorization q₀ = 4)

/-- **[Part C — Thm 7: Unified global finiteness under all 4 *abc* variants (zero `Poly = 0`)]**:
Proves the finiteness of the set of all odd perfect numbers captured by
`IsGloballyCaptured` under `EffectiveABC`, `ABCConjecture`, `NTermABC`, and `BakerExplicitABC`. -/
theorem global_captured_odd_perfect_finite_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (M R K_d S : ℕ) (S_p : Finset ℕ) :
    let Captured : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        IsGloballyCaptured a b M R K_d S S_p P}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → Captured.Finite) ∧
    (ABCConjectureStmt → Captured.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → Captured.Finite) ∧
    (BakerExplicitABCStmt → Captured.Finite) := by
  intro Captured
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → Captured.Finite := by
    intro K hABC
    have hBase := (global_tight_captured_odd_perfect_finite_of_abc a b hb_pos hab R S S_p).1 K hABC
    have hBInd := ((alpha_mod_six_eq_five_individual_factors_captured_finite_of_abc
      a b hb_pos hab R S S_p).1 K hABC).2
    have hW2 := (alpha_one_omega_two_complete_finite_of_abc.1 K hABC).2
    have hM0 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M}.Finite := by
      refine (Set.finite_lt_nat (M ^ 6 + 1)).subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hp_lt, q₀, hq₀, hp_dvd, hg1, hm₀_le⟩
      have hstr := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
      have hn_lt : n < (nonGeneratorPart P q₀) ^ 6 := hstr.2.2.1.2.2.2.2.2.1
      have hpow : (nonGeneratorPart P q₀) ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left hm₀_le 6
      exact Nat.lt_succ_of_lt (lt_of_lt_of_le hn_lt hpow)
    have hT9 := (lock_c_omega_ge_three_captured_finite_of_abc a b hb_pos hab K_d S M).1 K hABC
    have hPair5 := (alpha_five_pairwise_nielsen_and_finite_of_abc K_d S).2.1 K hABC
    have hCandA := alpha_five_lock_b_preimages_finite_of_abc.1 K hABC
    have hV3 := (lock_c_e0_three_four_captured_v3_finite_of_abc K_d).1 K hABC
    have hLB := lock_b_general_alpha_captured_finite_of_abc.1 K hABC
    have hPP : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index ≤ K_d ∧
        ∀ r ∈ P.m.primeFactors \ P.index.primeFactors,
          ∃ q ∈ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧
            σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c}.Finite := by
      classical
      let fB : ℕ → ℕ := fun k ↦ (lock_c_any_k_all_extra_prime_power_nielsen_bound K hABC k).choose
      set B_pp : ℕ := (Finset.range (K_d + 1)).sup fB
      refine (Set.finite_lt_nat B_pp).subset ?_
      rintro n ⟨hodd, hperf, P, hα1, hω_le, hall⟩
      have hspec := (lock_c_any_k_all_extra_prime_power_nielsen_bound K hABC (omega P.index)).choose_spec
      have hlt := hspec n hodd hperf P hα1 rfl hall
      exact lt_of_lt_of_le hlt (Finset.le_sup (f := fB) (Finset.mem_range.mpr (by omega)))
    have hPM := lock_b_product_miracle_captured_finite_of_abc.1 K hABC
    have hT27 := (alpha_one_omega_three_e0_one_complete_finite_of_abc.1 K hABC).2.2
    have hT29a := (alpha_one_omega_three_e0_four_all_q0_finite_of_abc.1 K hABC).2.2
    have hU :=
      ((((((((((((hBase.union hBInd).union hW2).union hM0).union hT9).union hPair5).union
        hCandA).union hV3).union hLB).union hPP).union hPM).union hT27).union hT29a)
    refine hU.subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    simp only [Set.mem_union]
    unfold IsGloballyCaptured at hcap
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_2 | ht9_3 | ht9_4 | hPair |
        hCA | hV3_1 | hV3_2 | hLB_c | hPP_c | hPM_c | hT27_c | hT29a_c
    · left; left; left; left; left; left; left; left; left; left; left; left
      exact ⟨hodd, hperf, P, Or.inl h1⟩
    · left; left; left; left; left; left; left; left; left; left; left; left
      exact ⟨hodd, hperf, P, Or.inr (Or.inl h2)⟩
    · left; left; left; left; left; left; left; left; left; left; left; left
      exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl h3))⟩
    · rcases h4 with ⟨hα5, hm_lt, hsb | ⟨hk3, hsS⟩ | hsB | hsA | ⟨hα17, hk3, hind⟩⟩
      · left; left; left; left; left; left; left; left; left; left; left; left
        exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inl hsb⟩))⟩
      · left; left; left; left; left; left; left; left; left; left; left; right
        exact ⟨hodd, hperf, P, hα5, hk3, Or.inr (Or.inr ⟨hm_lt, Or.inr (Or.inl hsS)⟩)⟩
      · left; left; left; left; left; left; left; left; left; left; left; left
        exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inr (Or.inl hsB)⟩))⟩
      · left; left; left; left; left; left; left; left; left; left; left; left
        exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inr (Or.inr hsA)⟩))⟩
      · left; left; left; left; left; left; left; left; left; left; left; right
        exact ⟨hodd, hperf, P, hα5, hk3, Or.inr (Or.inr ⟨hm_lt,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨hα17, hind⟩)))⟩)⟩
    · left; left; left; left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, hω2⟩
    · left; left; left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, hm0⟩
    · left; left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, Or.inr (Or.inl ht9_2)⟩
    · left; left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl ht9_3))⟩
    · left; left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ht9_4))⟩
    · left; left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, hPair⟩
    · left; left; left; left; left; left; right
      exact ⟨hodd, hperf, P, hCA⟩
    · left; left; left; left; left; right
      exact ⟨hodd, hperf, P, Or.inl hV3_1⟩
    · left; left; left; left; left; right
      exact ⟨hodd, hperf, P, Or.inr hV3_2⟩
    · left; left; left; left; right
      exact ⟨hodd, hperf, P, hLB_c⟩
    · left; left; left; right
      exact ⟨hodd, hperf, P, hPP_c⟩
    · left; left; right
      exact ⟨hodd, hperf, P, hPM_c⟩
    · left; right
      exact ⟨hodd, hperf, P, hT27_c⟩
    · right
      exact ⟨hodd, hperf, P, hT29a_c⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Part D — Thm 8: Unified anti-*spoof* filter (`100% ℕ`)]**:
Symbolically certifies on `descartesSpoof` (`198585576189 = 22021 * 3003^2`, `rad = 3480477`)
and the exact synthesis witnesses (`T18`, `T27`, `T28a`, `T28b`, `T29a`) the absence of any
contradiction with Descartes's *spoof*. -/
theorem descartesSpoof_assembly_status_filter :
    let N := (spoofValue descartesSpoof).natAbs
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ radical N = 3480477) ∧
    (N ^ 5 < 2621440 * (radical N) ^ 8 ∧ (radical N) ^ 50 < N ^ 31) ∧
    (σ 1 (7 ^ 2) ≠ 3 ^ 4 ∧ σ 1 (13 ^ 2) ≠ 3 ^ 5 ∧ σ 1 (5 ^ 4) ≠ 3 ^ 6) ∧
    (Nat.Prime 11 ∧ σ 1 (3 ^ 4) = 11 ^ 2 ∧ 49 ∣ (41 + 7 + 1) ∧ σ 1 (7 ^ 4) % 49 = 8) ∧
    (¬ (49 ∣ 3 ^ 6 + 3 ^ 5 + 3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1)) ∧
    ((13 ^ 2 + 13 + 1 = 3 * 61 ∧ 97 ∣ 61 ^ 2 + 61 + 1 ∧ Nat.Prime 97) ∧
      (3 ^ 2 + 3 + 1 = 13 ∧ 61 ∣ 13 ^ 2 + 13 + 1 ∧ Nat.Prime 61) ∧
      (σ 1 (3 ^ 8) = (3 ^ 2 + 3 + 1) * (3 ^ 6 + 3 ^ 3 + 1) ∧
        σ 1 (5 ^ 8) = (5 ^ 2 + 5 + 1) * (5 ^ 6 + 5 ^ 3 + 1))) :=
  ⟨⟨descartesSpoof_and_b5_complete_filter.1.1,
    descartesSpoof_and_b5_complete_filter.1.2.1,
    descartesSpoof_and_b5_complete_filter.1.2.2,
    descartesSpoof_radical_regime_tight_v4_filter.2.1.1⟩,
   ⟨descartesSpoof_radical_regime_tight_v4_filter.2.1.2.2.2,
    descartesSpoof_radical_regime_tight_v4_filter.2.2⟩,
   descartesSpoof_and_b5_complete_filter.2.1,
   ⟨descartesSpoof_and_t28a_filter.2.1.1, descartesSpoof_and_t28a_filter.2.1.2,
    descartesSpoof_and_t28a_filter.2.2.1, descartesSpoof_and_t28a_filter.2.2.2⟩,
   not_49_dvd_phi7_pure_nat 3,
   descartesSpoof_and_t29a_filter.2⟩

/-- **[Part E — Unconditional `8/13` Radical Bound Synthesis for Odd Perfect Numbers]**:
Bundles the standalone `8/13` odd-perfect theorems from `RadicalRegimeEightThirteenths`
(zero Pocklington certificates in `RadicalRegimeEightThirteenths` / `H2b`):
- `(radical n) ^ 13 < n ^ 8` (kernel-verified zero dependence on `10^17 ≤ n`);
- `2 ^ 21 * (radical n) ^ 13 < n ^ 8` (using `10^17 ≤ n`);
- `3000000 * (radical n) ^ 8 < n ^ 5` (upgrading `2621440` and `2^21`);
- Conditional Ochem–Rao (`10^1500 ≤ n`) amplifications (`10^119` & `2^396`, plus
  `10^115` & `2^383` from the `10^17`-free bound). -/
theorem odd_perfect_radical_eight_thirteenths_master
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 13 < n ^ 8 ∧
    2 ^ 21 * (radical n) ^ 13 < n ^ 8 ∧
    3000000 * (radical n) ^ 8 < n ^ 5 ∧
    (10 ^ 1500 ≤ n →
      10 ^ 119 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 396 * (radical n) ^ 8 < n ^ 5 ∧
      10 ^ 115 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 383 * (radical n) ^ 8 < n ^ 5) :=
  ⟨odd_perfect_radical_pow_thirteen_lt_pow_eight n hodd hperf,
   odd_perfect_radical_pow_thirteen_tight n hodd hperf,
   odd_perfect_radical_pow_eight_upgraded n hodd hperf,
   fun hn ↦
     let h1 := odd_perfect_radical_pow_eight_of_ochem_rao n hodd hperf hn
     let h2 := odd_perfect_radical_pow_eight_of_ochem_rao_elementary n hodd hperf hn
     ⟨h1.1, h1.2, h2.1, h2.2⟩⟩

/-- **[Part F — Unconditional `11/18` Radical Bound & Ochem–Rao Parametric Amplification Master]**:
Bundles the standalone `11/18` odd-perfect radical bounds and Ochem–Rao amplifications from
`RadicalRegimeOchemMaster` (strictly odd perfect numbers, zero Pocklington checks in the
`11/18` modules, zero global axioms):
- `(radical n) ^ 18 < n ^ 11` (kernel-verified zero dependence on `10^17 ≤ n`);
- `10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11`
  (beating Taylor's `73/122` throughout `n < 10 ^ 19409.94`);
- `2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8` (`512×` over `2^21`);
- `2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5` (`4×` over `2^21`);
- Ochem–Rao 2012 (`10^1500 ≤ n` alone): `10^91 / 2^303` at `8/13`, `10^171 / 2^569` at `5/8`;
- Ochem–Rao published (*Math. Comp.* 2012 + 2014a, explicit `...Stmt` hypotheses):
  `10^127 / 2^422` at `11/18`, `10^175 / 2^582` at `8/13`, `10^223 / 2^741` at `5/8`;
- Ochem–Rao updated (`10^2200`, `2ω + 55`, explicit `...Stmt` hypothesis):
  `10^136 / 2^454` at `11/18`, `10^221 / 2^734` at `8/13`, `10^305 / 2^1014` at `5/8`. -/
theorem odd_perfect_radical_ochem_blast_master
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 18 < n ^ 11 ∧
    (10 ^ 11 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 37 * (radical n) ^ 18 < n ^ 11) ∧
    (2 ^ 30 * (radical n) ^ 13 < n ^ 8 ∧ 10 ^ 9 * (radical n) ^ 13 < n ^ 8) ∧
    (2 ^ 23 * (radical n) ^ 8 < n ^ 5 ∧ 8000000 * (radical n) ^ 8 < n ^ 5) ∧
    (10 ^ 1500 ≤ n →
      10 ^ 91 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 303 * (radical n) ^ 13 < n ^ 8 ∧
      10 ^ 171 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 569 * (radical n) ^ 8 < n ^ 5) ∧
    (OchemRaoLowerBoundStmt → OchemRao2014OmegaLinearStmt →
      (10 ^ 127 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 422 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 175 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 582 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 223 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 741 * (radical n) ^ 8 < n ^ 5)) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      (10 ^ 136 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 454 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 221 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 734 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 305 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1014 * (radical n) ^ 8 < n ^ 5)) :=
  ⟨odd_perfect_radical_pow_eighteen_lt_pow_eleven n hodd hperf,
   odd_perfect_radical_pow_eighteen_tight n hodd hperf,
   odd_perfect_radical_pow_thirteen_ochem_blast n hodd hperf,
   odd_perfect_radical_pow_eight_ochem_blast n hodd hperf,
   fun hn ↦ odd_perfect_radical_of_ochem_rao_1500_only n hodd hperf hn,
   fun h12 h14 ↦ odd_perfect_radical_of_ochem_rao_2012_2014 n hodd hperf h12 h14,
   fun hupd ↦ odd_perfect_radical_of_ochem_rao_updated n hodd hperf hupd⟩

/-- **[Part G — Unconditional World-Record `55/92` Radical Bound & Ochem–Rao Amplifications]**:
Bundles the complete 9-branch unconditional world-record odd-perfect radical bound
`(radical n) ^ 92 < n ^ 55` (`55/92 ≈ 0.597826 < 73/122 ≈ 0.598361 < 3/5`) from
`RadicalRegimeWorldRecord55_92` (zero `sorry`, zero `axiom`, zero `native_decide`, zero global
`instance`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
- Unconditional `(radical n) ^ 92 < n ^ 55` (strictly beats Taylor Dec. 2026 in exponent,
  denominator `92 < 122`, and constant `1` vs `2^100049`, zero crossover);
- Unconditional pointwise domination at `73/122` and `3/5`:
  `12 * rad^122 < n^73 ∧ 10 * rad^122 < n^73 ∧ 2^3 * rad^122 < n^73 ∧ rad^5 < n^3`;
- Ochem–Rao `10^1500 ≤ n`: `10^97 / 2^324` (`73/122`), `10^16 / 2^54` (`3/5`),
  `10^358 / 2^1191` (`11/18`), `10^342 / 2^1137` (`8/13`), `10^326 / 2^1083` (`5/8`);
- Ochem–Rao `10^2000 ≤ n`: `10^130 / 2^433` (`73/122`), `10^21 / 2^72` (`3/5`),
  `10^478 / 2^1588` (`11/18`), `10^456 / 2^1516` (`8/13`), `10^434 / 2^1444` (`5/8`);
- Ochem–Rao updated (`OchemRaoUpdatedLowerBoundStmt`, `10^2200`): `10^143 / 2^476` (`73/122`),
  `10^23 / 2^79` (`3/5`), `10^526 / 2^1747` (`11/18`), `10^502 / 2^1668` (`8/13`),
  `10^478 / 2^1588` (`5/8`). -/
theorem odd_perfect_radical_world_record_55_92_master
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (radical n) ^ 92 < n ^ 55 ∧
    (12 * (radical n) ^ 122 < n ^ 73 ∧ 10 * (radical n) ^ 122 < n ^ 73 ∧
      2 ^ 3 * (radical n) ^ 122 < n ^ 73 ∧ (radical n) ^ 5 < n ^ 3) ∧
    (10 ^ 1500 ≤ n →
      (10 ^ 97 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 324 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 16 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 54 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 358 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1191 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 342 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1137 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 326 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1083 * (radical n) ^ 8 < n ^ 5)) ∧
    (10 ^ 2000 ≤ n →
      (10 ^ 130 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 433 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 21 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 72 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 478 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1588 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 456 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1516 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 434 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1444 * (radical n) ^ 8 < n ^ 5)) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      (10 ^ 143 * (radical n) ^ 122 < n ^ 73 ∧ 2 ^ 476 * (radical n) ^ 122 < n ^ 73) ∧
      (10 ^ 23 * (radical n) ^ 5 < n ^ 3 ∧ 2 ^ 79 * (radical n) ^ 5 < n ^ 3) ∧
      (10 ^ 526 * (radical n) ^ 18 < n ^ 11 ∧ 2 ^ 1747 * (radical n) ^ 18 < n ^ 11) ∧
      (10 ^ 502 * (radical n) ^ 13 < n ^ 8 ∧ 2 ^ 1668 * (radical n) ^ 13 < n ^ 8) ∧
      (10 ^ 478 * (radical n) ^ 8 < n ^ 5 ∧ 2 ^ 1588 * (radical n) ^ 8 < n ^ 5)) :=
  ⟨odd_perfect_radical_pow_ninetytwo_lt_pow_fiftyfive n hodd hperf,
   odd_perfect_radical_beats_taylor_unconditionally n hodd hperf,
   fun hn ↦ odd_perfect_radical_of_ochem_rao_1500_world_record n hodd hperf hn,
   fun hn ↦ odd_perfect_radical_of_ochem_rao_2000_world_record n hodd hperf hn,
   fun hupd ↦ odd_perfect_radical_of_ochem_rao_2200_world_record n hodd hperf hupd⟩

/-- **[Part H — Wave 2 Wall-`1/2` Master Synthesis (`49/82` World Record, All-Perfect `49/82` &
`55/92`, Unconditional `3 ∤ n` `9/16`, Branch `H1` `15/26`, Exact Tier C Regimes, Classical *abc*
`H1 e ≥ 3`, and Tier B `JointRadicalBound` `1/2 + δ`)]**:
Bundles all verified Wave 2 radical wall-`1/2` theorems across the `Strategy` library
(zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance`, standard axioms
`[propext, Classical.choice, Quot.sound]` only):
1. **Unconditional World Record `49/82` & All-Perfect `49/82` / `55/92`**:
   - `(radical n) ^ 82 < n ^ 49` for every odd perfect number (`49/82 ≈ 0.597561 < 55/92 < 73/122`);
   - All-perfect (`even ∨ odd`): `(radical n)^82 < n^49` and `(radical n)^92 < n^55` for `n > 8128`,
     and universally `(radical n)^82 < 2^86 * n^49` and `(radical n)^92 < 2^96 * n^55` for all `n`;
   - Unconditional domination `2 * rad^92 < n^55 ∧ 45 * rad^122 < n^73 ∧ rad^5 < n^3`;
2. **Unconditional `3 ∤ n` Breakthrough (`9/16`, `57/100`, `4/7`)**:
   `(radical n)^16 < 2^24 * n^9`, `(radical n)^100 < 2^150 * n^57`, and constant-`1`
   `(radical n)^7 < n^4` for `10^56 ≤ n` (and under `OchemRaoLowerBoundStmt`);
3. **Unconditional Branch `H1` (`e_q ≥ 2`) Breakthrough (`15/26` & `11/20`)**:
   `(radical n)^26 < n^15` unconditionally, and `(radical n)^20 < n^11` when `q ∣ (p + 1) / 2`;
4. **Unconditional Exact Tier C (`(radical n)^2 < n`) Regimes & Product Pinch**:
   composite `2*e+1 ≥ 15`, `e = 4`, `e = 2 ∧ q^2 ∣ (p+1)/2`, non-dominant `M₁`, high-`ω`
   (`51/19` & `78/29`), Tier C product pinch, and `(k = 1, s = 1)` Pell kill;
5. **Classical *abc* (`ABCConjectureStmt`, zero `Poly = 0`)**:
   `rad(n) ≤ C * n^(1/2 + 1/(8e - 4) + ε)` for every `e ≥ 3` in Branch `H1`;
6. **Tier B (`JointRadicalBoundStmt`)**:
   `rad(n) ≤ A * n^(1/2 + δ)` for every `δ > 0`, sub-polynomial smoothness of `σ(m^2)/p^α`
   (and `P₁(n)` for `α = 1, e₀ = 1`), and super-polynomial `N`-free gap `c_L * R^(2*(5/3)^L) < n`
   whenever `n ≤ (radical n)^2` and `p < R`;
7. **Exact Sharpness & Anti-Spoof Certification**:
   sharpness at `n ∈ {6, 496, 8128}` and `descartesSpoof` filters. -/
theorem odd_perfect_radical_wall_half_wave2_master :
    -- (1) Global unconditional 49/82 world record & all-perfect 49/82 + 55/92
    ((∀ n : ℕ, Odd n → Nat.Perfect n →
        (radical n) ^ 82 < n ^ 49 ∧
        2 * (radical n) ^ 92 < n ^ 55 ∧
        45 * (radical n) ^ 122 < n ^ 73 ∧
        (radical n) ^ 5 < n ^ 3) ∧
      (∀ n : ℕ, Nat.Perfect n →
        (8128 < n → (radical n) ^ 82 < n ^ 49 ∧ (radical n) ^ 92 < n ^ 55) ∧
        (radical n) ^ 82 < 2 ^ 86 * n ^ 49 ∧
        (radical n) ^ 92 < 2 ^ 96 * n ^ 55)) ∧
    -- (2) Unconditional 3 ∤ n breakthrough (9/16, 57/100, constant-1 4/7)
    (∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) →
      (radical n) ^ 16 < 2 ^ 24 * n ^ 9 ∧
      (radical n) ^ 100 < 2 ^ 150 * n ^ 57 ∧
      (10 ^ 56 ≤ n → (radical n) ^ 7 < n ^ 4) ∧
      (OchemRaoLowerBoundStmt → (radical n) ^ 7 < n ^ 4)) ∧
    -- (3) Unconditional Branch H1 (e_q ≥ 2) breakthrough (15/26 and 11/20 for f_q ≥ 1)
    (∀ n p m q : ℕ, Odd n → Nat.Perfect n →
      p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
      q ∈ m.primeFactors → p ∣ σ 1 (q ^ (2 * m.factorization q)) →
      2 ≤ m.factorization q →
      (radical n) ^ 26 < n ^ 15 ∧
      (q ∣ (p + 1) / 2 → (radical n) ^ 20 < n ^ 11)) ∧
    -- (4) Unconditional exact Tier C regimes, product pinch & Pell kill
    ((∀ n p m q : ℕ, Odd n → Nat.Perfect n →
        p.Prime → Nat.Coprime p m → n = p * m ^ 2 → q ∈ m.primeFactors →
        (p ∣ σ 1 (q ^ (2 * m.factorization q)) →
          ¬ (2 * m.factorization q + 1).Prime → 15 ≤ 2 * m.factorization q + 1 →
          (radical n) ^ 2 < n) ∧
        (m.factorization q = 4 → p ∣ σ 1 (q ^ 8) →
          (radical n) ^ 2 < 2 * n ∧
          ((∃ r ∈ m.primeFactors, r ≠ q ∧ 2 ≤ m.factorization r) → (radical n) ^ 2 < n) ∧
          (15 ≤ omega n → (radical n) ^ 2 < n) ∧
          (OchemRaoUpdatedLowerBoundStmt → (radical n) ^ 2 < n)) ∧
        (m.factorization q = 2 → p ∣ σ 1 (q ^ 4) → q ^ 2 ∣ (p + 1) / 2 →
          (radical n) ^ 2 < n)) ∧
      (∀ n p α m : ℕ, Odd n → Nat.Perfect n →
        p.Prime → Nat.Coprime p m → α % 4 = 1 → n = p ^ α * m ^ 2 →
        (p ^ 3 * (∏ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1), q) ^ 2 < n →
          (radical n) ^ 2 < n) ∧
        (77 < 13 * omega n → p ^ 19 < n.minFac ^ (13 * omega n - 77) → (radical n) ^ 2 < n) ∧
        (¬ (3 ∣ n) → p ^ 29 < n.minFac ^ (20 * omega n - 40) → (radical n) ^ 2 < n) ∧
        (n ≤ (radical n) ^ 2 →
          α = 1 ∧
          n ≤ p ^ 2 * (nthLargestPrimeFactor m 1) ^ (2 * omega m) ∧
          n.minFac ^ (13 * omega m) ≤ p ^ 19 * n.minFac ^ 64)) ∧
      (∀ n p m q v : ℕ, Odd n → Nat.Perfect n →
        p.Prime → Nat.Coprime p m → p % 4 = 1 → n = p * m ^ 2 →
        q.Prime → p = q ^ 2 + q + 1 → p + 1 = 2 * v ^ 2 → False)) ∧
    -- (5) Classical abc (zero Poly = 0) Branch H1 (e ≥ 3)
    (ABCConjectureStmt → ∀ e : ℕ, 3 ≤ e → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, Odd n → Nat.Perfect n →
          ∀ p m q : ℕ, p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
            q ∈ m.primeFactors → m.factorization q = e → p ∣ σ 1 (q ^ (2 * e)) →
            (radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + 1 / (8 * (e : ℝ) - 4) + ε)) ∧
    -- (6) Tier B JointRadicalBound: rad(n) ≤ A * n^(1/2 + δ), smoothness & super-polynomial gap
    (JointRadicalBoundStmt →
      (∀ δ : ℝ, 0 < δ →
        ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
          (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
          ∀ n : ℕ, Odd n → Nat.Perfect n →
            (radical n : ℝ) ≤ A * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) ∨
            ∃ (p m : ℕ), p.Prime ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ n = p * m ^ 2 ∧
              ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
                ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
                  (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
                  MvPolynomial.aeval
                    (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                    (Poly r) = 0) ∧
      (∀ δ : ℝ, 0 < δ →
        ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
          (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
          ∀ n : ℕ, Odd n → Nat.Perfect n →
            ∀ (p α m : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
              n = p ^ α * m ^ 2 →
              ((∀ r : ℕ, r.Prime → r ∣ σ 1 (m ^ 2) / p ^ α → (r : ℝ) ≤ A * (n : ℝ) ^ δ) ∧
                (α = 1 → ∀ q₀ ∈ m.primeFactors,
                  p ∣ σ 1 (q₀ ^ (2 * m.factorization q₀)) →
                  m.factorization q₀ = 1 →
                  (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ)) ∨
              ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
                ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
                  (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
                  MvPolynomial.aeval
                    (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1)))
                      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                    (Poly r) = 0) ∧
      (∀ L : ℕ, 1 ≤ L →
        ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (cL : ℝ),
          (∀ r, 1 ≤ r → r ≤ 2 ^ (L + 2) - 2 → Poly r ≠ 0) ∧ 0 < cL ∧
          ∀ n : ℕ, Odd n → Nat.Perfect n →
            n ≤ (radical n) ^ 2 →
            ∀ (p m R : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → n = p * m ^ 2 →
              R ∈ m.primeFactors → p < R →
              cL * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ) ∨
              ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (L + 2) - 2 ∧
                ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
                  (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
                  MvPolynomial.aeval
                    (Fin.cases ((1 : ℚ) / ((p + 1 : ℕ) : ℚ))
                      (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                    (Poly r) = 0)) ∧
    -- (7) Exact sharpness (n ∈ {6, 496, 8128}) & Descartes anti-spoof certification
    ((Nat.Perfect 8128 ∧ radical 8128 = 254 ∧
        8128 ^ 49 ≤ (radical 8128) ^ 82 ∧ 8128 ^ 55 ≤ (radical 8128) ^ 92) ∧
      (Nat.Perfect 6 ∧ radical 6 = 6 ∧
        2 ^ 85 * 6 ^ 49 ≤ (radical 6) ^ 82 ∧ 2 ^ 95 * 6 ^ 55 ≤ (radical 6) ^ 92) ∧
      (3 ∣ (spoofValue descartesSpoof).natAbs ∧
        15 * 10 ^ 16 * (radical (spoofValue descartesSpoof).natAbs) ^ 82 <
          (spoofValue descartesSpoof).natAbs ^ 49 ∧
        (spoofValue descartesSpoof).natAbs <
          (radical (spoofValue descartesSpoof).natAbs) ^ 2)) := by
  refine ⟨⟨fun n hodd hperf ↦ ?_, fun n hperf ↦ ?_⟩, fun n hodd hperf hnot3 ↦ ?_,
    fun n p m q hodd hperf hp hcop hn hq hp_dvd he2 ↦ ?_,
    ⟨fun n p m q hodd hperf hp hcop hn hq ↦ ?_,
      fun n p α m hodd hperf hp hcop hα hn ↦ ?_,
      fun n p m q v hodd hperf hp hcop hp4 hn hq hp_eq hv_eq ↦
        no_odd_perfect_euler_prime_eq_phi3_and_two_sq_sub_one
          n p m q v hodd hperf hp hcop hp4 hn hq hp_eq hv_eq⟩,
    fun hABC e he ε hε ↦ odd_perfect_branch_H1_e_ge_three_of_abc hABC e he ε hε,
    fun hJ ↦ ⟨fun δ hδ ↦ odd_perfect_radical_tier_B_of_joint_radical hJ δ hδ,
      fun δ hδ ↦ odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ δ hδ,
      fun L hL ↦ odd_perfect_superpoly_of_rad_ge_sqrt_and_P1_gt_p hJ L hL⟩,
    ⟨⟨perfect_radical_49_82_sharpness_witnesses.1.1,
      perfect_radical_49_82_sharpness_witnesses.1.2.1,
      perfect_radical_49_82_sharpness_witnesses.1.2.2,
      perfect_radical_55_92_sharpness_witnesses.1.2.2⟩,
     ⟨perfect_radical_49_82_sharpness_witnesses.2.1.1,
      perfect_radical_49_82_sharpness_witnesses.2.1.2.1,
      perfect_radical_49_82_sharpness_witnesses.2.1.2.2,
      perfect_radical_55_92_sharpness_witnesses.2.1.2.2⟩,
     ⟨descartesSpoof_three_dvd.2,
      descartesSpoof_fortynine_eightyseconds_filter.2.2.1,
      descartesSpoof_radical_wall_half_anti_spoof.2.2.2.2.2.1⟩⟩⟩
  · have hb := odd_perfect_radical_49_82_beats_55_92_and_taylor n hodd hperf
    exact ⟨odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf,
      hb.1, hb.2.2.1, hb.2.2.2.2⟩
  · exact ⟨fun hgt ↦
      ⟨perfect_radical_pow_eightytwo_lt_pow_fortynine_of_gt_8128 n hperf hgt,
       perfect_radical_pow_ninetytwo_lt_pow_fiftyfive_of_gt_8128 n hperf hgt⟩,
     perfect_radical_pow_eightytwo_lt_two_pow_86_mul_pow_fortynine n hperf,
     perfect_radical_pow_ninetytwo_lt_two_pow_96_mul_pow_fiftyfive n hperf⟩
  · exact ⟨odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf hnot3,
     odd_perfect_not_three_dvd_radical_pow_100_lt_const_mul_pow_57 n hodd hperf hnot3,
     fun h56 ↦ odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_large n hodd hperf hnot3 h56,
     fun hOR ↦ odd_perfect_not_three_dvd_radical_pow_seven_lt_pow_four_of_ochem_rao_stmt
       hOR n hodd hperf hnot3⟩
  · exact ⟨odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq hp_dvd he2,
     fun hq_dvd ↦ odd_perfect_branch_H1_f_ge_one_radical_pow_20_lt_pow_11
       n p m q hodd hperf hp hcop hn hq he2 hp_dvd hq_dvd⟩
  · exact ⟨fun hp_dvd hcomp h15 ↦
      odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp
        n hodd hperf p m q hp hcop hn hq hp_dvd hcomp h15,
     fun he4 hp_dvd ↦
      odd_perfect_radical_sq_of_euler_gen_exp_four n hodd hperf p m q hp hcop hn hq he4 hp_dvd,
     fun he2 hp_dvd hq2_h ↦
      odd_perfect_radical_sq_lt_self_of_e2_f_ge_two n p m q hodd hperf hp hcop hn hq he2 hp_dvd hq2_h⟩
  · exact ⟨fun hdom ↦
      odd_perfect_radical_sq_lt_self_of_non_dominant_sqfree_part n hodd hperf p α m hp hcop hα hn hdom,
     fun hω hp_lt ↦
      odd_perfect_radical_sq_lt_self_of_high_omega n hodd hperf p α m hp hcop hα hn hω hp_lt,
     fun hnot3 hp_lt ↦
      odd_perfect_not_three_dvd_radical_sq_lt_self_of_high_omega
        n hodd hperf hnot3 p α m hp hcop hα hn hp_lt,
     fun hfail ↦
      let hpinch := odd_perfect_tier_C_product_pinch n p α m hodd hperf hp hcop hα hn hfail
      ⟨hpinch.1, hpinch.2.1, hpinch.2.2.1⟩⟩

end Strategy.Proofs
