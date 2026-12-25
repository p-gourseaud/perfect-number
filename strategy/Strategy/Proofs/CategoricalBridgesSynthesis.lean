module

public import Assumptions.ExternalConjectures
public import Strategy.Proofs.FourTermMinimalExceptionTopPrime
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.ImagQuadRedeiFourRank
public import Strategy.Proofs.HyperellipticInvolutionSplitting
public import Strategy.Proofs.LockBFreyCurve
public import Strategy.Proofs.CyclotomicInDegreeBarrier
public import Strategy.Proofs.AsymmetricScaleBipartiteJRBKill
public import Strategy.Proofs.LegendreTernaryMinkowskiCylinder
public import Strategy.Proofs.LockCEoTwoHirzebruchDeepCollapse
public import Strategy.Proofs.UniversalPowerResidueAndCubicSigmaGraph
public import Strategy.Proofs.RedeiLegendreUnconditionalQRBridge
public import Strategy.Proofs.H1UnboundedGHirzebruchAtlas
public import Strategy.Proofs.LockBHyperellipticInvolutionSplitting
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions

/-!
# Categorical & Arithmetic-Geometric Bridges Synthesis — `CategoricalBridgesSynthesis` (Parts U, V & W)

Top-level convergence module strictly above all **14 audited pure-Mathlib `v4.37.0` modules** of the
Categorical & Arithmetic-Geometric Bridges campaign (zero circular imports, zero `sorry`, zero `axiom`,
zero `admit`, zero `unsafe`, zero `native_decide`, zero new global `instance` [`IMP-06`], strictly
anti-`IMP-12`, all files `< 800` lines):

1. **Pillar 1A (`FourTermMinimalExceptionTopPrime`)**: Exact 4-term `σ`-pivot identity, `q₀^{e₀}`
   radical cancellation, `2/7 + ε` micro-poche collapse, and global `4/13 + δ` off a single plane curve
   under `MinimalFourTermExceptionStmt + EffectiveABCConjectureStmt`.
2. **Pillar 1B (`LockCHirzebruchTruncatedVojta`)**: Unconditional blown-up Hirzebruch Picard lattice
   `(K + D̃)² = 4 e₀ > 0` & strict log-hyperbolicity; complete closure of Structural Wall #2 (`k = 3,
   e₀ = 3`) and all `k ≥ 3, 3 ≤ e₀ ≤ E₀` (all unbounded `g`), plus **global `0-Poly` `4/13 + δ`
   largest-prime bound** under `TruncatedVojtaSigmaSurfaceStmt`.
3. **Pillar 2 (`ImagQuadRedeiFourRank`)**: Exact Kronecker/prime-discriminant Rédei matrix over `𝔽₂`,
   unconditional 4-torsion subgroup product `|G[4]| = |G[2]|·|G[2]∩G²| ∣ |G|`, pure-`CommRing`
   ideal-factorization criterion for ambiguous squares, and GRH Littlewood class-group bounds.
4. **Pillar 3A (`HyperellipticInvolutionSplitting`)**: Palindromic involution splitting
   `C_{3,d} → E_{3,d}^+ × E_{3,d}^-` (`disc = 49`, `Δ = 2⁴·7²·d⁶`, `2⁴·7⁴·d⁶`) and DGH–Kühne
   `UniformMordellHyperellipticTwistStmt` prime-count bound for `e = 3`.
5. **Pillar 3C (`LockBFreyCurve`)**: Bennett–Skinner Frey curve in Mathlib `WeierstrassCurve ℤ`
   (`Δ = 512 s_B³ X^{2ℓ}`, genuine order-2 point `(0,0)`), full reduction atlas, and Wiles–Ribet /
   Bennett–Skinner Lock B exponent smoothness.
6. **Pillar 4A (`CyclotomicInDegreeBarrier`)**: Exact root count `gcd(w-1, L) - 1` in `(ZMod w)ˣ`,
   odd-prime `2w`-spaced factorial product barrier, and unconditional cubic `L = 3` OPN barrier.
7. **Pillar 4B (`AsymmetricScaleBipartiteJRBKill`)**: Unconditional shared-prime radical compression,
   bipartite alternating chain/cycle existence, uniform `JointRadicalBoundStmt` kill of all
   asymmetric-scale bounded-exponent bipartite `σ`-subgraphs, and the canonical iso-scalar `(6, 10)`
   Wall-1 frontier witness `29 ∣ σ(397⁶)`.
8. **Wave 3 #1 (`LegendreTernaryMinkowskiCylinder`)**: 100% unconditional pure-Mathlib Mordell 3D
   Minkowski Cylinder proof of Legendre's Ternary Quadratic Form Theorem (`a x² + b y² = z²` and
   `x² + d y² = 2 z²`).
9. **Wave 3 #2 (`LockCEoTwoHirzebruchDeepCollapse`)**: Powerful & cube-powerful `e₀ = 2` Hirzebruch
   collapse, including `0-JRB / 0-Poly` direct kill for full `IsCubePowerful g` and uniform prime-power
   closure even when `q₀ ∣ P.s`.
10. **Wave 3 #3 (`UniversalPowerResidueAndCubicSigmaGraph`)**: Universal maximal power-residue
    orientation on `r ↦ (ZMod r)ˣ`, `12`-th power Euler-preimage bridge, pure-`ℤ[ω]` cubic Jacobi sum
    `4 p = L² + 27 M²`, and `61 ≤ P.p` when `3 ∈ eulerPreimages P`.
11. **Wave 3 #4 (`RedeiLegendreUnconditionalQRBridge`)**: Unconditional witness-free `4 ∣ h(-p)` for
    all primes `p ≡ 1 [8]`, `2^t ∣ h(-d)` for all QR-splittings `d = a * b`, OPN Lock B & `σ`-digraph
    QR-clique trigger, explicit jumps (`85 ≤ d`, `132 ≤ d`), and GRH Littlewood coupling.
12. **Wave 4 #1 (`H1UnboundedGHirzebruchAtlas`)**: Complete removal of `g ≤ G₀` on the infinite `H1`
    atlas (`rad(n) ≤ C n^{2e₀/(4e₀-1) + ε} → 1/2 + ε` and `P.p ≤ C n^{e₀/(4e₀-1) + ε} → 1/4 + ε`,
    all `f ≥ 0`, `0-Poly` under Hirzebruch; single-curve joint atlas under `MinimalFourTermException`).
13. **Wave 4 #2 (`LockBHyperellipticInvolutionSplitting`)**: Exact palindromic involution splitting of
    `Φ₁₀` (`5 ∣ k`) and `Φ₁₄` (`7 ∣ k`) into smooth `WeierstrassCurve ℤ` elliptic curves `E_{14,s₁}^±`
    (`Δ = 38416 s₁⁶`, `784 s₁⁶`) and Lock B OPN specializations.
14. **Wave 4 #3 (`GlobalHilbertBrauerOPNObstructions`)**: Global Hilbert symbols `(a, b)_v`, full
    unconditional Hilbert–Brauer–Hasse–Noether product formula `∏_v (a, b)_v = 1` in `Br₂(ℚ)`, conic
    local triviality, OPN `P.p % 8 = 5` non-preimage exclusion, and exact cohomological anti-Voight
    separation (`hilbertSymInf (-d) (-127) = -1 ≠ +1`).

Note: A 15th exploratory module (`PolyPlaneEliminationTwoVar`) was honestly falsified & archived
outside `strategy/` (`proofs_or_notes/scratch/PolyPlaneEliminationTwoVar_IMP12_ARCHIVED.lean`) after
devil's-advocate auditing revealed that its auxiliary hypothesis `SiegelTwoVarPowerCurveStmt` is
violated by twin-prime pairs `(q₀, q₁) = (p + 2, p)` on `P(X, Y) = (Y - X - 8 X Y)³ - 216 X² Y²`.

- **Part U (`odd_perfect_categorical_bridges_unconditional_master`)**: 100% unconditional theorems.
- **Part V (`odd_perfect_categorical_bridges_conditional_master`)**: Conditional theorems with
  explicit standard literature hypotheses (zero global `axiom`, strictly anti-`IMP-12`).
- **Part W (`descartes_and_voight_categorical_bridges_master_filter`)**: Unified dual anti-spoof
  certificates separating genuine OPNs from BOTH Descartes's spoof (`22021 · 3003²`) AND Voight's
  spoof (`(-127) · (3² · 7 · 11 · 19)²`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset Strategy
open scoped sigma

/-- **[Part U — Categorical & Arithmetic-Geometric Bridges Unconditional Master Synthesis]**:
Consolidates core 100% unconditional theorems proved across all 14 pure-Mathlib modules (`0 abc`,
`0 Vojta`, `0 JRB`, `0 GRH`, `0 Mordell`, `0 Wiles–Ribet`). -/
theorem odd_perfect_categorical_bridges_unconditional_master :
    -- (1) Blown-up Hirzebruch Picard lattice & strict log-hyperbolicity
    ((∀ {e₀ : ℕ}, 1 ≤ e₀ → 0 < hirzebruchInter e₀ (logCanonicalClass e₀) (logCanonicalClass e₀)) ∧
     (∀ e₀ g : ℕ, 2 * (e₀ : ℤ) ≤ 2 * (g : ℤ) - 2 + (2 + 2 * (e₀ : ℤ)) ∧
        (1 ≤ e₀ → 0 < 2 * (g : ℤ) - 2 + (2 + 2 * (e₀ : ℤ))))) ∧
    -- (2) Mordell 3D Minkowski Cylinder proof of Legendre's Ternary Quadratic Form Theorem
    ((∀ {a b : ℕ}, Odd a → Odd b → Nat.Coprime a b → Squarefree a → Squarefree b →
        (∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1) →
        (∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1) →
        ∃ x y z : ℕ, 0 < z ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 ∧
          Nat.Coprime (a * x) (b * y) ∧ (a % 4 = 1 → b % 4 = 1 → Odd z)) ∧
     (∀ {d : ℕ}, d % 4 = 1 → Squarefree d →
        (∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) →
        ∃ x y z : ℕ, Odd x ∧ Odd y ∧ Odd z ∧ Nat.Coprime x (d * y) ∧
          x ^ 2 + d * y ^ 2 = 2 * z ^ 2)) ∧
    -- (3) Rédei 4-rank & unconditional witness-free class-number bridge (`4 ∣ h(-p)` for `p ≡ 1 [8]`)
    ((∀ {d : ℕ}, 2 ≤ d → Squarefree d →
        ∏ p ∈ imagQuadRamifiedPrimes d, primeDiscOf d p = fundDiscOfSqfree d) ∧
     (∀ {p : ℕ} (hp : p.Prime), p % 8 = 1 → 4 ∣ imagQuadClassNumber p hp.pos) ∧
     (∀ {d a b : ℕ}, Squarefree d → (hab : d = a * b) → (ha1 : 1 < a) → (hb1 : 1 < b) →
        Nat.Coprime a b → a % 4 = 1 → b % 4 = 1 →
        (∀ p ∈ a.primeFactors, ∀ [Fact p.Prime], legendreSym p (b : ℤ) = 1) →
        (∀ q ∈ b.primeFactors, ∀ [Fact q.Prime], legendreSym q (a : ℤ) = 1) →
        2 ^ (imagQuadRamifiedPrimes d).card ∣ imagQuadClassNumber d (by nlinarith)) ∧
     (∀ {t k d : ℕ}, 16 ^ t * k ^ 4 < 69 * d ^ 3 →
        (3 ≤ t → 5 ≤ k → 34 ≤ d) ∧ (3 ≤ t → 7 ≤ k → 53 ≤ d) ∧
        (4 ≤ t → 3 ≤ k → 43 ≤ d) ∧ (4 ≤ t → 5 ≤ k → 85 ≤ d) ∧ (4 ≤ t → 7 ≤ k → 132 ≤ d))) ∧
    -- (4) Universal maximal power-residue orientation & pure-`ℤ[ω]` cubic Jacobi sum (`61 ≤ P.p`)
    ((∀ {p : ℕ}, p.Prime → p % 3 = 1 →
        ∃ L M : ℤ, 4 * (p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1) ∧
     (∀ {n : ℕ} (P : OddPerfectParams n), P.p % 3 = 1 → 3 ∈ eulerPreimages P →
        ¬ (3 ∣ 2 * P.m.factorization 3 + 1) →
        61 ≤ P.p ∧ (∃ y : ZMod P.p, y ^ 12 = (3 : ZMod P.p)) ∧
        ∃ L M : ℤ, 4 * (P.p : ℤ) = L ^ 2 + 27 * M ^ 2 ∧ L % 3 = 1)) ∧
    -- (5) Global Hilbert–Brauer–Hasse–Noether product formula & conic local triviality
    ((∀ {a b : ℤ}, a ≠ 0 → b ≠ 0 →
        hilbertSymInf a b * hilbertSymTwo a b *
          (∏ p ∈ (a.natAbs.primeFactors ∪ b.natAbs.primeFactors).erase 2,
            if hp : p.Prime then @hilbertSymOdd p ⟨hp⟩ a b else 1) = 1) ∧
     (∀ {a b x y z : ℤ}, a ≠ 0 → b ≠ 0 → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        x ^ 2 - a * y ^ 2 = b * z ^ 2 →
        hilbertSymInf a b = 1 ∧ hilbertSymTwo a b = 1 ∧
        ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → hilbertSymOdd p a b = 1)) ∧
    -- (6) Palindromic involution elliptic splittings (`C_{3,d} → E_{3,d}^±`, `Φ₁₄ → E_{14,s}^±`)
    ((cubicDiscriminant 1 (-2) (-1) = 49 ∧
      (∀ d : ℤ, 16 * cubicDiscriminant 0 (-7 * d ^ 2) (7 * d ^ 3) = 2 ^ 4 * 7 ^ 2 * d ^ 6 ∧
        16 * cubicDiscriminant (14 * d) (49 * d ^ 2) (49 * d ^ 3) = 2 ^ 4 * 7 ^ 4 * d ^ 6)) ∧
     (∀ s : ℤ, (phi14WeierstrassPlus s).Δ = 38416 * s ^ 6 ∧
        (phi14WeierstrassMinus s).Δ = 784 * s ^ 6 ∧
        (s ≠ 0 → ((phi14WeierstrassPlus s).baseChange ℚ).IsElliptic ∧
          ((phi14WeierstrassMinus s).baseChange ℚ).IsElliptic))) ∧
    -- (7) Exact cyclotomic in-degree root count in `(ZMod w)ˣ`
    (∀ {w L : ℕ}, w.Prime → 1 ≤ L → ∀ [NeZero w],
      (cyclotomicRootSet w L).card = Nat.gcd (w - 1) L - 1) := by
  refine ⟨⟨fun h ↦ logCanonical_self_intersection_pos h, horizontal_curve_strict_log_hyperbolicity⟩,
    ⟨fun ha hb hcop hsqa hsqb hba hab ↦
        legendre_ternary_exists_primitive_sol ha hb hcop hsqa hsqb hba hab,
     fun hd4 hsq hqr ↦ legendre_two_sq_exists_primitive_sol hd4 hsq hqr⟩,
    ⟨fun hd2 hsq ↦ prod_primeDiscOf_eq_fundDisc hd2 hsq,
     fun hp hp8 ↦ imagQuad_four_dvd_classNumber_of_prime_mod_eight_eq_one hp hp8,
     fun hsq hab ha1 hb1 hcop ha4 hb4 hba hab_l ↦
        imagQuad_two_pow_ramified_dvd_of_qr_splitting hsq hab ha1 hb1 hcop ha4 hb4 hba hab_l,
     fun h ↦ opn_redei_legendre_explicit_d_jumps h⟩,
    ⟨fun hp hp3 ↦ prime_four_mul_eq_sq_add_27_sq hp hp3,
     fun P hp3 h3 hnd3 ↦ opn_euler_prime_ge_61_of_three_in_preimages P hp3 h3 hnd3⟩,
    ⟨fun ha hb ↦ hilbert_product_formula ha hb,
     fun ha hb hxyz heq ↦ hilbertSym_eq_one_of_conic_sol ha hb hxyz heq⟩,
    ⟨⟨cubic_involution_factor_discriminant_49.1, weierstrass_twists_discriminants⟩,
     fun s ↦
       let h := phi14Weierstrass_discriminants_and_bad_primes s
       ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩⟩,
    fun hw hL _ ↦ card_cyclotomicRootSet_eq hw hL⟩

/-- **[Part V — Categorical & Arithmetic-Geometric Bridges Conditional Master Synthesis]**:
Consolidates the headline conditional breakthroughs across all 4 pillars + Wave 3/4, with every
standard literature conjecture passed explicitly as a hypothesis (zero global `axiom`, strictly
anti-`IMP-12`):
1. Global `0-Poly` `4/13 + δ` largest-prime bound (`TruncatedVojtaSigmaSurfaceStmt + EffectiveABC`);
2. Infinite unbounded-`g`, all-`f`, `0-Poly` `H1` radical (`→ 1/2 + ε`) & Euler-prime (`→ 1/4 + ε`)
   atlases (`TruncatedVojtaSigmaSurfaceStmt`);
3. DGH–Kühne `e = 3` OPN prime-count bound (`UniformMordellHyperellipticTwistStmt`);
4. Wiles–Ribet / Bennett–Skinner Lock B exponent smoothness;
5. Asymmetric-scale `(4, 2)`-biregular bipartite `σ`-subgraph bound (`JointRadicalBoundStmt`). -/
theorem odd_perfect_categorical_bridges_conditional_master :
    -- (1) Global 0-Poly 4/13 + δ largest-prime bound under Hirzebruch Vojta + EffectiveABC
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → TruncatedVojtaSigmaSurfaceStmt →
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ)) ∧
    -- (2) Infinite unbounded-g, all-f, 0-Poly H1 radical & Euler-prime atlases under Hirzebruch Vojta
    ((∀ (_hTV : TruncatedVojtaSigmaSurfaceStmt) (e₀ : ℕ), 2 ≤ e₀ → ∀ {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 * (e₀ : ℝ)) / (4 * (e₀ : ℝ) - 1) + ε)) ∧
     (∀ (_hTV : TruncatedVojtaSigmaSurfaceStmt) (e₀ : ℕ), 2 ≤ e₀ → ∀ {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → ¬ q₀ ∣ P.p + 1 →
          (P.p : ℝ) ≤ C * (n : ℝ) ^ ((e₀ : ℝ) / (4 * (e₀ : ℝ) - 1) + ε))) ∧
    -- (3) DGH–Kühne uniform Mordell–Lang bound on e = 3 primes in OPNs
    (UniformMordellHyperellipticTwistStmt →
      ∃ c : ℕ, 2 ≤ c ∧ ∀ (n : ℕ) (P : OddPerfectParams n),
        (P.m.primeFactors.filter fun q ↦ P.m.factorization q = 3).card ≤
          2 ^ (omega P.index + 1) * c ^ (21 + 4 * omega P.index)) ∧
    -- (4) Wiles–Ribet & Bennett–Skinner Lock B Euler-exponent smoothness
    (∀ s_B : ℕ, 0 < s_B → Squarefree s_B → Odd s_B →
      (WilesRibetFreyNewformBoundStmt →
        ∃ L₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
          ∀ y : ℕ, 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 →
            ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ L₀) ∧
      (BennettSkinnerModularityExclusionStmt s_B →
        ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
          ∀ y : ℕ, 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * s_B * y ^ 2 →
            (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ = 3 ∨ ℓ = 5) ∧
            ∃ a b : ℕ, (P.α + 1) / 2 = 3 ^ a * 5 ^ b)) ∧
    -- (5) Asymmetric-scale (4, 2)-biregular bipartite σ-subgraph bound under JRB
    (JointRadicalBoundStmt →
      ∃ (M : ℝ) (P₂ : MvPolynomial (Fin 2) ℚ) (P₃ : MvPolynomial (Fin 3) ℚ),
        0 < M ∧ P₂ ≠ 0 ∧ P₃ ≠ 0 ∧
        ∀ (n : ℕ), Odd n → Nat.Perfect n →
          ∀ (A B : Finset ℕ), Disjoint A B → B.Nonempty →
            A ⊆ n.primeFactors → B ⊆ n.primeFactors →
            (∀ r ∈ B, 1 ≤ n.factorization r / 2 ∧ n.factorization r / 2 ≤ 2 ∧
              Even (n.factorization r)) →
            (∀ r ∈ B, 2 ≤ (A.filter (fun q ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
            (∀ q ∈ A, 2 ≤ (B.filter (fun r ↦ q ∣ σ 1 (r ^ n.factorization r))).card) →
            (∀ r ∈ B, ∀ q ∈ A, r ^ 2 ≤ q) →
            (∃ r : Fin 2 → ℕ, Function.Injective r ∧ (∀ i, r i ∈ B) ∧ MvPolynomial.aeval
              (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (n.factorization (r i) + 1))) P₂ = 0) ∨
            (∃ r : Fin 3 → ℕ, Function.Injective r ∧ (∀ i, r i ∈ B) ∧ MvPolynomial.aeval
              (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (n.factorization (r i) + 1))) P₃ = 0) ∨
            (∃ r ∈ B, (r : ℝ) ≤ M)) := by
  refine ⟨fun K hABC hTV δ hδ ↦
      odd_perfect_largest_prime_four_thirteenths_global_zero_poly_of_hirzebruch_vojta K hABC hTV δ hδ,
    ⟨fun hTV e₀ he₀ {_} hε ↦ hirzebruch_h1_unbounded_g_radical_atlas_all_f hTV e₀ he₀ hε,
     fun hTV e₀ he₀ {_} hε ↦ hirzebruch_h1_unbounded_g_euler_prime_atlas hTV e₀ he₀ hε⟩,
    opn_exp_three_prime_count_bound_of_uniform_mordell,
    opn_lock_b_euler_exponent_smooth_of_sB_bound,
    opn_biregular_four_two_chain_bounded_of_jrb⟩

/-- **[Part W — Unified Dual Anti-Spoof Filter (Descartes `22021 · 3003²` AND Voight `(-127) · 13167²`)]**:
Certifies simultaneous separation of genuine odd perfect numbers from BOTH Descartes's non-prime spoof
and Voight's negative-Euler spoof across every pillar (algebraic, cyclotomic, class-group, Hirzebruch,
elliptic-involution, and global Hilbert–Brauer cohomology in `Br₂(ℚ)`). -/
theorem descartes_and_voight_categorical_bridges_master_filter :
    -- (1) Descartes spoof primality, cyclotomic-root, and Rédei 4-rank separation
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
      (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧
      3 ≤ (cyclotomicRootSet 22021 3).card ∧
      redeiFourRank 61 = 0 ∧ ¬ RedeiLegendreSplit 61) ∧
    -- (2) Voight spoof exact Archimedean + Brauer-Hilbert cohomological separation in Br₂(ℚ)
    (IsSpoofPerfect voightSpoof ∧ (-127 : ℤ) + 1 < 0 ∧
      (∀ d : ℕ, 0 < d → hilbertSymInf (-(d : ℤ)) (-127) = -1) ∧
      hilbertSymInf (-3) (-127) = -1 ∧ hilbertSymTwo (-3) (-127) = 1 ∧
      @hilbertSymOdd 3 ⟨Nat.prime_three⟩ (-3) (-127) = -1 ∧
      hilbertProd (-3) (-127) = 1) ∧
    -- (3) Sharp witness certificates across pillars (Hirzebruch, Rédei, Lock B Φ₁₄, Wall-1 iso-scalar)
    (hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
      hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12 ∧
      4 ∣ imagQuadClassNumber 17 (by decide) ∧ 8 ∣ imagQuadClassNumber 145 (by decide) ∧
      phi14Nat 3 = 547 ∧ Nat.Prime 547 ∧
      Nat.Prime 29 ∧ Nat.Prime 397 ∧ 29 ∣ σ 1 (397 ^ 6)) := by
  have hH := descartes_and_voight_hirzebruch_filter
  have hC := descartesSpoof_cyclotomic_in_degree_filter
  have hR := descartes_and_redei_four_rank_filter
  have hRL := descartes_and_redei_legendre_filter
  have hB := voight_and_descartes_brauer_hilbert_separation
  have hL := descartes_and_voight_lock_b_involution_filter
  have hW := wall1_isoscalar_frontier_and_descartes_filter
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.1, hH.2.2.2.1, hC.2.2.2.2, hR.2.2.2.2.2.2.2.1, hRL.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hB.1, hH.2.2.2.2.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1⟩,
    ⟨hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2, hRL.1, hRL.2.2.2.2.2.1,
     hL.1.1, hL.1.2.1, hW.2.2.1.1, hW.2.2.2.1.1, hW.2.2.2.1.2.2.2.2.2.2⟩⟩

end Strategy.Proofs
