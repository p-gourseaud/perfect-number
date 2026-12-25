module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.IsoScalarCyclotomicPeelingAndAvalanche
public import Strategy.Proofs.IsoScalarDirectedExcessAndJRBKill
public import Strategy.Proofs.LockCOmegaThreeZeroPolyHirzebruch
public import Strategy.Proofs.RadicalWallHalfZeroPolyHirzebruch
public import Strategy.Proofs.PolyDimThreeTrinomialAndRefutation
public import Strategy.Proofs.LockBTelescopingAndCofactorGraph
public import Strategy.Proofs.CyclotomicOrderABCSmoothWall
public import Strategy.Proofs.GRHSuperNortonDischargeAndSmoothFiniteness
public import Strategy.Proofs.LockCHirzebruchTruncatedVojta
public import Strategy.Proofs.SuperNortonPastenCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wall 1 Conditional & Unconditional Convergence Synthesis (`WallOneConditionalSynthesis`)

Capstone convergence module (zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance` [`IMP-06`], strictly anti-`IMP-12`) unifying all 8 Wall 1 campaign modules across all
4 research fronts together with `LockCHirzebruchTruncatedVojta` and `SuperNortonPastenCoupling`:

- **Front 1**: `IsoScalarCyclotomicPeelingAndAvalanche`, `IsoScalarDirectedExcessAndJRBKill`;
- **Front 2**: `LockCOmegaThreeZeroPolyHirzebruch`, `RadicalWallHalfZeroPolyHirzebruch`,
  `PolyDimThreeTrinomialAndRefutation`;
- **Front 3**: `LockBTelescopingAndCofactorGraph`;
- **Front 4**: `CyclotomicOrderABCSmoothWall`, `GRHSuperNortonDischargeAndSmoothFiniteness`.

## 4 Exported Theorems

1. `wall_one_global_zero_poly_prime_corridor_and_discharged_grh_trilemma` — Cross-front synergy
   under standard literature conjectures alone (ZERO OPN-specific bridge hypotheses): global
   zero-`Poly` two-sided largest-prime corridor `c₁ (log n)^{2/3-δ} ≤ P₁(n) ≤ C₂ n^{4/13+δ}` with
   `v_q(n)+1 ≤ C₂ P₁(n)^{1/2+δ}`, plus fully discharged `SuperNortonConcentrationStmt`,
   `SuperNortonHighExpCountStmt`, and explicit GRH × Pasten × `EffectiveABC` trilemma.
2. **Part X** (`wall_one_campaign_unconditional_master`) — 100% unconditional synthesis across all
   4 fronts.
3. **Part Y** (`wall_one_campaign_conditional_master`) — Unified conditional synthesis across all
   4 fronts under explicit standard literature hypotheses.
4. **Part Z** (`wall_one_campaign_antispoof_master`) — Unified pure-`ℕ`/`ℤ` anti-spoof and
   concrete-witness certification (`descartesSpoof`, Voight `-127`, `(397, 29)`, `p = 1801`,
   CE-5 `(5, 31)` / `(17, 307)`, and 3-AP `(3, 5, 7)`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Finset
open scoped sigma

private lemma opn_ge_three_and_P1_ge_three {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n ∧ 3 ≤ nthLargestPrimeFactor n 1 ∧ 1 ≤ Real.log (n : ℝ) := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne1 : n ≠ 1 := by
    intro h1; rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨hmf_pr, hmf_dvd⟩
  have hmf3 : 3 ≤ n.minFac := by
    have hne2 : n.minFac ≠ 2 := by
      intro h2; rw [h2] at hmf_dvd; rcases hodd with ⟨k, hk⟩; rcases hmf_dvd with ⟨m, hm⟩; omega
    have := hmf_pr.two_le; omega
  have hn3 : 3 ≤ n := le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd)
  have hY3 : 3 ≤ nthLargestPrimeFactor n 1 :=
    le_trans hmf3 (le_nthLargestPrimeFactor_one_of_mem hmf_mem)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  exact ⟨hn3, hY3, hlog1⟩

/-! ### 1. Cross-Front Synergy Theorem (Zero OPN-Specific Bridge Hypotheses) -/

/-- **Cross-Front Convergence Gem** under standard literature statements alone
(`EffectiveABCConjectureStmt K`, `TruncatedVojtaSigmaSurfaceStmt`, `ExplicitGRHThetaAPStmt c`,
`PastenDec2026ABCStmt C` — zero OPN-specific bridge hypotheses):
1. **Global zero-`Poly` two-sided largest-prime corridor**: for every `δ > 0`, there exist
   `c₁, C₂ > 0` such that every odd perfect number `n` satisfies
   `c₁ · (log n)^(2/3 - δ) ≤ P₁(n) ≤ C₂ · n^(4/13 + δ)` and
   `v_q(n) + 1 ≤ C₂ · P₁(n)^(1/2 + δ)` for all `q ∣ n`.
2. **Completely discharged GRH Super-Norton × Pasten × `EffectiveABC` trilemma**:
   `ExplicitGRHThetaAPStmt c` directly discharges `SuperNortonConcentrationStmt`,
   `SuperNortonHighExpCountStmt`, and `ExplicitGRHSuperNortonBridgeStmt` inside
   `SuperNortonPastenCoupling.explicit_grh_super_norton_pasten_trilemma`. -/
theorem wall_one_global_zero_poly_prime_corridor_and_discharged_grh_trilemma
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (hTV : TruncatedVojtaSigmaSurfaceStmt)
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) :
    (∀ δ : ℝ, 0 < δ → ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      c₁ * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3 - δ) ≤ (nthLargestPrimeFactor n 1 : ℝ) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₂ * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) ∧
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) ≤ C₂ * (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + δ)) ∧
    (SuperNortonConcentrationStmt ∧ SuperNortonHighExpCountStmt ∧
      ∃ P_grh : ℝ → ℕ → ℝ → ℝ → ℕ, ExplicitGRHSuperNortonBridgeStmt P_grh ∧
        ∀ (M : ℕ) {β A D R : ℝ}, β < 2 → 0 < A → 0 < D → 0 < R →
          (∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q → ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
            (p : ℝ) ≤ (20 * Real.sqrt c + 2) ^ 8 * ((q.totient : ℝ) * Real.log (q : ℝ) ^ 2) ^ 2) ∧
          (∀ n : ℕ, Odd n → Nat.Perfect n →
            max (grhPastenSpreadRadicalThreshold P_grh c C β D R)
                (grhABCSpreadDegreeThreshold P_grh c K M β A D) ≤ n.minFac →
            ((n.minFac : ℝ) ^ β < ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ∨
              (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
              ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ)) ∧
            ((n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
              (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
              (n.minFac : ℝ) ^ β <
                ((n.primeFactors.filter
                  (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card)).card : ℝ)))) := by
  refine ⟨fun δ hδ ↦ ?_, super_norton_concentration_of_grh hc hθ,
    super_norton_high_exp_count_of_grh hc hθ, ?_⟩
  · obtain ⟨C_lo, hClo_pos, hlo⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ
    obtain ⟨C_hi, hChi_pos, hhi⟩ :=
      odd_perfect_largest_prime_four_thirteenths_global_zero_poly_of_hirzebruch_vojta K hABC hTV δ hδ
    set C₂ : ℝ := max C_lo C_hi
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le hClo_pos (le_max_left _ _)
    have hupper : ∀ n : ℕ, Odd n → Nat.Perfect n →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C₂ * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) ∧
        ∀ q ∈ n.primeFactors,
          ((n.factorization q + 1 : ℕ) : ℝ) ≤ C₂ * (nthLargestPrimeFactor n 1 : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
      fun n hodd hperf ↦
        ⟨(hhi n hodd hperf).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
         fun q hq ↦ ((hlo n hodd hperf).1 q hq).1.trans
           (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    by_cases hα : 0 < (2 : ℝ) / 3 - δ
    · set α : ℝ := (2 : ℝ) / 3 - δ
      refine ⟨(C_lo ^ α)⁻¹, C₂, inv_pos.mpr (Real.rpow_pos_of_pos hClo_pos α), hC₂_pos,
        fun n hodd hperf ↦ ?_⟩
      obtain ⟨_, hY3, hlog1⟩ := opn_ge_three_and_P1_ge_three hodd hperf
      have hY1 : (1 : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
        have : (3 : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by exact_mod_cast hY3
        linarith
      have hprod_le : ((3 : ℝ) / 2 + δ) * α ≤ 1 := by dsimp only [α]; nlinarith
      have hrpow_le : (Real.log (n : ℝ)) ^ α ≤ C_lo ^ α * (nthLargestPrimeFactor n 1 : ℝ) := by
        calc (Real.log (n : ℝ)) ^ α
            ≤ (C_lo * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2 + δ)) ^ α :=
              Real.rpow_le_rpow (by linarith) (hlo n hodd hperf).2.2 (le_of_lt hα)
          _ = C_lo ^ α * ((nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2 + δ)) ^ α :=
              Real.mul_rpow (le_of_lt hClo_pos) (by positivity)
          _ = C_lo ^ α * (nthLargestPrimeFactor n 1 : ℝ) ^ (((3 : ℝ) / 2 + δ) * α) := by
              rw [← Real.rpow_mul (by linarith)]
          _ ≤ C_lo ^ α * (nthLargestPrimeFactor n 1 : ℝ) ^ (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 hprod_le)
                (Real.rpow_pos_of_pos hClo_pos α).le
          _ = C_lo ^ α * (nthLargestPrimeFactor n 1 : ℝ) := by rw [Real.rpow_one]
      have hpos : 0 < C_lo ^ α := Real.rpow_pos_of_pos hClo_pos α
      have hlow : (C_lo ^ α)⁻¹ * (Real.log (n : ℝ)) ^ α ≤ (nthLargestPrimeFactor n 1 : ℝ) :=
        calc (C_lo ^ α)⁻¹ * (Real.log (n : ℝ)) ^ α
            ≤ (C_lo ^ α)⁻¹ * (C_lo ^ α * (nthLargestPrimeFactor n 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow_le (inv_pos.mpr hpos).le
          _ = (nthLargestPrimeFactor n 1 : ℝ) := inv_mul_cancel_left₀ hpos.ne' _
      exact ⟨hlow, (hupper n hodd hperf).1, (hupper n hodd hperf).2⟩
    · refine ⟨1, C₂, zero_lt_one, hC₂_pos, fun n hodd hperf ↦ ?_⟩
      obtain ⟨_, hY3, hlog1⟩ := opn_ge_three_and_P1_ge_three hodd hperf
      have hle1 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3 - δ) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)).trans (Real.rpow_zero _).le
      have hY3' : (3 : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by exact_mod_cast hY3
      exact ⟨by linarith, (hupper n hodd hperf).1, (hupper n hodd hperf).2⟩
  · obtain ⟨P_grh, hBridge⟩ := explicit_grh_super_norton_bridge_exists
    exact ⟨P_grh, hBridge, fun M {_β _A _D _R} hβ hA hD hR ↦
      explicit_grh_super_norton_pasten_trilemma hBridge hc hθ hPasten hABC M hβ hA hD hR⟩

/-! ### 2. Part X — Unconditional Master Synthesis Across All 4 Fronts -/

/-- **Part X — 100% Unconditional Wall 1 Master Synthesis** (`0 abc`, `0 JRB`, `0 GRH`,
`0 Vojta`, `0 Pasten`) bundling the headline unconditional theorems across all 4 fronts. -/
theorem wall_one_campaign_unconditional_master :
    -- Front 1: iso-scalar max barrier, dyadic peeling, ℓ-avalanche, forced bipartite, compression
    ((∀ {A A_leak B : Finset ℕ} {e_A : ℕ}, 1 ≤ e_A → (hBne : B.Nonempty) →
        (B.max' hBne).Prime → Odd (B.max' hBne) → ¬ B.max' hBne ∣ 2 * e_A + 1 →
        (∀ q ∈ A, q.Prime ∧ Odd q) →
        (∀ q ∈ A \ A_leak, ∃ L_q M_q : ℕ, M_q.primeFactors ⊆ B ∧ L_q * M_q = σ 1 (q ^ (2 * e_A)) ∧
          L_q ≤ 2 ^ (2 * e_A) ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) →
        let rMax := B.max' hBne; let S := A.filter fun q ↦ rMax ∣ σ 1 (q ^ (2 * e_A))
        S.card ≤ Nat.gcd (rMax - 1) (2 * e_A + 1) - 1 + A_leak.card ∧ S.card ≤ 2 * e_A + A_leak.card) ∧
      (∀ {A A_leak B : Finset ℕ} {e_A K L : ℕ}, 1 ≤ e_A → (hBne : B.Nonempty) → 2 * e_A + 1 ≤ K →
        (∀ q ∈ A, q.Prime ∧ Odd q ∧ 2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) →
        (∀ r ∈ B, r.Prime ∧ Odd r ∧ ¬ r ∣ 2 * e_A + 1) →
        (∀ r ∈ B, K ≤ (A.filter fun q ↦ r ∣ σ 1 (q ^ (2 * e_A))).card) →
        (∀ q ∈ A \ A_leak, (σ 1 (q ^ (2 * e_A))).primeFactors ⊆ B) → B.max' hBne < 2 ^ L * B.min' hBne →
        let Δ := K - 2 * e_A
        2 * e_A * Δ ^ L * B.card ≤ ((Δ + 4 * e_A ^ 2) ^ L - Δ ^ L) * A_leak.card) ∧
      (∀ {n e : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 1 ≤ e → ∀ {V₀ : Finset ℕ},
        V₀ ⊆ P.m.primeFactors → (∀ q ∈ V₀, n.factorization q = 2 * e) →
        (∀ r ∈ V₀, ∃ q ∈ V₀, r ∣ σ 1 (q ^ (2 * e))) →
        V₀.card ≤ omega (2 * e + 1) + ∑ ℓ ∈ (2 * e + 1).primeFactors, n.factorization ℓ) ∧
      (∀ {n e₁ e₂ : ℕ}, Odd n → Nat.Perfect n → (2 * e₁ + 1).Prime → (2 * e₂ + 1).Prime →
        2 * e₁ + 1 < 2 * e₂ + 1 → ¬ (2 * e₁ + 1) ∣ n → ¬ (2 * e₂ + 1) ∣ n →
        let V₁ := n.primeFactors.filter fun q ↦ n.factorization q = 2 * e₁
        let V₂ := n.primeFactors.filter fun q ↦ n.factorization q = 2 * e₂
        Disjoint V₁ V₂ ∧ (∀ q ∈ V₁, ∀ r ∈ V₁, ¬ r ∣ σ 1 (q ^ (2 * e₁))) ∧
          (∀ q ∈ V₂, ∀ r ∈ V₂, ¬ r ∣ σ 1 (q ^ (2 * e₂)))) ∧
      (∀ {k : ℕ}, 0 < k → ∀ (q e d : Fin k → ℕ), Function.Injective q → (∀ j, (q j).Prime) →
        (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) →
        let b : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (2 * e i))
        let c : Fin k → ℕ := fun i ↦ (q i) ^ (2 * e i + 1)
        radical (∏ i : Fin k, 1 * b i * c i) * (∏ j : Fin k, (q j) ^ (d j)) <
          (∏ j : Fin k, q j) * (∏ i : Fin k, c i))) ∧
    -- Front 2: Pattern-A q-adic, Archimedean, Zhang/vdC/CE-5 refutations, 3 ∤ n decomp & Slice (i)
    ((∀ {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (q L : Fin k → ℕ), (∀ j, (q j).Prime) →
        Function.Injective q → (∀ j, 1 ≤ L j) →
        MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0 →
        ∀ (i : Fin k) (αs : Fin k →₀ ℕ), αs ∈ P.support → αs i = P.degreeOf i →
        (∀ β ∈ P.support, β ≠ αs → β i < P.degreeOf i) →
        q i ^ L i ∣ (P.coeff αs).natAbs ∧ q i ^ L i ≤ (P.coeff αs).natAbs) ∧
      (∀ {k : ℕ} (P : MvPolynomial (Fin k) ℤ), P.coeff 0 ≠ 0 → ∀ (q L : Fin k → ℕ),
        (∀ j, (q j).Prime) → MvPolynomial.aeval (fun j : Fin k ↦ ((q j ^ L j : ℚ)⁻¹)) P = 0 →
        ∃ i : Fin k, q i ^ L i ≤ ∑ α ∈ P.support.erase 0, (P.coeff α).natAbs) ∧
      ((∃ H : ℕ, Set.Infinite {p : ℕ | p.Prime ∧ ∃ d ∈ Finset.Icc 1 H, (p + d).Prime}) →
        ¬ (∀ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 → ∃ M : ℕ, ∀ q₀ q₁ : ℕ, q₀.Prime → q₁.Prime →
          q₀ ≠ q₁ → MvPolynomial.aeval
            (fun i : Fin 2 ↦ if i = 0 then ((q₀ ^ 3 : ℚ)⁻¹) else ((q₁ ^ 3 : ℚ)⁻¹)) P = 0 →
          q₀ ≤ M ∨ q₁ ≤ M)) ∧
      ((∀ M : ℕ, ∃ q₀ q₁ q₂ : ℕ, M < q₀ ∧ q₀ < q₁ ∧ q₁ < q₂ ∧
          q₀.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ q₀ + q₂ = 2 * q₁) →
        ¬ (∀ P : MvPolynomial (Fin 3) ℤ, P ≠ 0 → ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) →
          Function.Injective q → MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ 3 : ℚ)⁻¹)) P = 0 →
          ∃ i : Fin 3, q i ≤ M)) ∧
      (¬ ∃ C : ℝ, 0 < C ∧ ∀ (a b c : Fin 2 → ℕ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
        (∀ i, a i + b i = c i) → (∀ i, Nat.Coprime (a i) (b i)) →
        (∏ i : Fin 2, (c i : ℝ)) ^ (1 - (1 / 18 : ℝ)) ≤
          C * (radical (∏ i : Fin 2, a i * b i * c i) : ℝ)) ∧
      (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 → ¬ (3 ∣ n) →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 1 →
        let e₀ := P.m.factorization q₀; let g := eulerGeneratorCofactor P q₀
        let K' := nonGeneratorExcess P q₀; let s₀ := if q₀ ∣ P.s then P.s / q₀ else P.s
        2 ≤ e₀ ∧ ∃ s_g s_rem : ℕ, 0 < s_g ∧ 0 < s_rem ∧ s₀ = s_g * s_rem ∧
          Nat.Coprime s_g s_rem ∧ s_g.primeFactors ⊆ g.primeFactors ∧ s_g ∣ radical g ∧
          s_g ≤ radical g ∧ s_rem < 2 * K' ^ 5 ∧ s₀ < 2 * radical g * K' ^ 5) ∧
      (∀ {n : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 →
        3 ∈ P.m.primeFactors → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        2 * (radical n) ^ 2 < 27 * n)) ∧
    -- Front 3: ℤ_p-branch telescoping, cofactor-graph U_out, bipartite obstruction, q ∤ (p+1)/2
    ((∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ (A : Finset ℕ), A.Nonempty → (∀ q ∈ A, Odd q) →
        (∀ q ∈ A, 1 ≤ (q ^ 2 + q + 1).factorization p) →
        let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization p
        let m_lo := (phi3BranchLo p A).sup v; let m_hi := (phi3BranchHi p A).sup v
        let V_A := ∑ q ∈ A, v q; let L_A := A.image v
        let r_A : ℕ → ℕ := fun t ↦ (A.filter (fun q ↦ v q = t)).card
        4 ^ A.card * (∏ t ∈ L_A, ((r_A t - 2) / 2).factorial ^ 4) * p ^ (2 * V_A + 1) <
          64 * (∏ q ∈ A, q) ^ 2 * p ^ (2 * (m_lo + m_hi))) ∧
      (∀ {n : ℕ} (P : OddPerfectParams n), P.m < P.p ^ P.α →
        let S1 := eulerPreimagesSqfreeS P; let Q := ∏ q ∈ S1, q
        let V := eulerPreimagesValSum P S1; let T := ∏ q ∈ S1, lockBCofactor P q
        let U_out := (P.s * P.u ^ 2) / T
        T ∣ P.s * P.u ^ 2 ∧ (P.p - 1) * U_out * Q ^ 2 < 2 * P.p ^ (P.α + V + 1) ∧
          P.p ^ V < 2 * U_out * Q) ∧
      (∀ {n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), P.m < P.p ^ P.α →
        (eulerPreimagesSqfreeS P).Nonempty →
        (∀ q_a ∈ eulerPreimagesSqfreeS P, ∀ q_b ∈ eulerPreimagesSqfreeS P,
          ∀ q_c ∈ eulerPreimagesSqfreeS P, ¬ (q_a ∣ lockBCofactor P q_b ∧ q_b ∣ lockBCofactor P q_c)) →
        let S1 := eulerPreimagesSqfreeS P; let v : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1).factorization P.p
        let Q := ∏ q ∈ S1, q; let V := eulerPreimagesValSum P S1
        let T := ∏ q ∈ S1, lockBCofactor P q; let U_out := (P.s * P.u ^ 2) / T
        let S_in := S1.filter (fun q ↦ q ∣ T); let S_out := S1.filter (fun q ↦ ¬ (q ∣ T))
        let D_in := ∏ q ∈ S_in, q; let V_out := eulerPreimagesValSum P S_out
        let Δ_Q := (phi3BranchLo P.p S1).sup v + (phi3BranchHi P.p S1).sup v
        let Δ_in := (phi3BranchLo P.p S_in).sup v + (phi3BranchHi P.p S_in).sup v
        P.p ^ V_out * D_in < 2 * U_out ^ 2 ∧
        (P.p - 1) ^ 2 * P.p ^ V_out * Q ^ 4 * D_in < 8 * P.p ^ (2 * P.α + 2 * V + 2) ∧
        (P.p - 1) ^ 4 * 4 ^ (4 * S1.card + S_in.card) * P.p ^ (6 * V) <
          64 ^ 6 * P.p ^ (4 * P.α + 8 * Δ_Q + 2 * Δ_in)) ∧
      (∀ {p q : ℕ}, p.Prime → q.Prime → Odd p → Odd q → p ∣ q ^ 2 + q + 1 → ¬ (q ∣ (p + 1) / 2))) ∧
    -- Front 4: cyclotomic order-split bound, Non-Tier-C superexp wall & finiteness, Regime II e_min
    ((∀ {q L Y : ℕ}, q.Prime → 3 ≤ q → 2 ≤ L → q ≤ Y →
        (∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) →
        Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤ Real.log (L : ℝ) +
          (L.divisors.card : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ))) ∧
      (∀ (n : ℕ), Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 → ∀ (P : OddPerfectParams n),
        P.p ≤ n.minFac ^ (3 * n.minFac) → n.minFac ≤ 356 ∧ omega n ≤ 1554) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ n ≤ (radical n) ^ 2 ∧
        ∃ P : OddPerfectParams n, P.p ≤ n.minFac ^ (3 * n.minFac)}.Finite ∧
      (∀ (n : ℕ) (P : OddPerfectParams n) {D : ℝ} {e_min : ℕ},
        1 ≤ e_min → (∀ q ∈ P.m.primeFactors, e_min ≤ P.m.factorization q) →
        let T : ℚ := ∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)
        (2 < T → P.m.minFac ^ (2 * e_min) < P.p ∧ n.minFac ^ (2 * e_min) < P.p) ∧
        ((nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D → D ≤ (2 * e_min : ℝ) → T < 2))) :=
  ⟨⟨@iso_scalar_cyclotomic_max_barrier, @iso_scalar_dyadic_bandwidth_peeling,
    @opn_uniform_exp_ell_avalanche, @opn_two_prime_exp_forced_bipartite,
    @directed_indegree_radical_compression⟩,
   ⟨@pattern_A_q_adic_bound, @nonzero_const_term_min_coord_bounded,
    blackbox_two_var_poly_elim_refuted_by_bounded_prime_gaps,
    blackbox_three_var_poly_elim_refuted_by_van_der_corput,
    not_poly_free_jrb_dim2_at_one_eighteenth, @not_three_dvd_s_coprime_decomp,
    tier_C_slice_i_unconditional_sqrt_and_slice_iii_case1b_half_plus_delta.1⟩,
   ⟨@two_branch_telescoping_factorial_bound, @lockB_cofactor_Uout_master_pure_nat,
    @lockB_no_length_two_path_obstruction_pure_nat, @not_dvd_half_add_one_of_dvd_phi3_odd_primes⟩,
   ⟨@log_radical_sigma_prime_pow_le_order_split, opn_non_tierC_superexp_euler_prime_unconditional,
    finite_opn_non_tierC_superexp_euler_prime_unconditional,
    @opn_poly_spread_regime_two_forces_small_emin⟩⟩

/-! ### 3. Part Y — Conditional Master Synthesis Across All 4 Fronts -/

/-- **Part Y — Unified Conditional Wall 1 Master Synthesis** under explicit standard literature
hypotheses (`EffectiveABCConjectureStmt K`, `JointRadicalBoundStmt`, `TruncatedVojtaSigmaSurfaceStmt`,
`ExplicitGRHThetaAPStmt c`, `PastenDec2026ABCStmt C_p`, `OchemRaoUpdatedLowerBoundStmt`) bundling
the headline conditional theorems across all 4 fronts. -/
theorem wall_one_campaign_conditional_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hJ : JointRadicalBoundStmt)
    (hTV : TruncatedVojtaSigmaSurfaceStmt) {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {C_p : ℝ} (hPasten : PastenDec2026ABCStmt C_p) (hOR : OchemRaoUpdatedLowerBoundStmt) :
    -- Front 1: arbitrary-valuation (6, 10) monster kill, K_{2,3} bipartite excess, directed 2-core
    ((∀ e_A a b : ℕ, 1 ≤ e_A → 1 ≤ a → 1 ≤ b → b < 2 * a → ∃ M : ℝ, 0 < M ∧
        ∀ q r : ℕ, q.Prime → r.Prime → q ^ a ≤ r ^ b → r ^ 3 ∣ σ 1 (q ^ (2 * e_A)) → (r : ℝ) ≤ M) ∧
      (∀ (k s E_B a b : ℕ) (d : Fin s → ℕ), 1 ≤ k → 1 ≤ E_B → 1 ≤ b → (∀ j, 1 ≤ d j) →
        k * b < (∑ j : Fin s, (d j - 1)) * a → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ),
        P ≠ 0 ∧ 0 < C ∧ ∀ (r e : Fin k → ℕ) (q : Fin s → ℕ), (∀ i, (r i).Prime) →
          (∀ i, e i ≤ E_B) → Function.Injective q → (∀ j, (q j).Prime) →
          (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (r i - 1) * σ 1 ((r i) ^ (2 * e i))) →
          (∀ i j, (r i) ^ a ≤ (q j) ^ b) →
          MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((r i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
          (∏ i : Fin k, (r i : ℝ)) ≤ C ^ (2 * k * b)) ∧
      (∀ e_A a b : ℕ, 1 ≤ e_A → 1 ≤ a → 1 ≤ b → 2 * b < 3 * a →
        ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (C : ℝ), P₂ ≠ 0 ∧ 0 < C ∧ ∀ q₁ q₂ r : ℕ,
          q₁.Prime → q₂.Prime → r.Prime → q₁ ≠ q₂ → q₁ ^ a ≤ r ^ b → q₂ ^ a ≤ r ^ b →
          r ^ 2 ∣ σ 1 (q₁ ^ (2 * e_A)) → r ^ 2 ∣ σ 1 (q₂ ^ (2 * e_A)) →
          MvPolynomial.aeval
            (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
            P₂ = 0 ∨ (r : ℝ) ≤ C ^ (2 * a)) ∧
      (∀ e_A e_B a b : ℕ, 1 ≤ e_A → e_A < e_B → 1 ≤ a → 1 ≤ b → 2 * b < 3 * a →
        ∃ (P₂ : MvPolynomial (Fin 2) ℚ) (M : ℝ), P₂ ≠ 0 ∧ 0 < M ∧
          ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (A A_leak B : Finset ℕ) (hBne : B.Nonempty),
            A ⊆ n.primeFactors → B ⊆ n.primeFactors → ¬ B.max' hBne ∣ 2 * e_A + 1 →
            (∀ q ∈ A, n.factorization q = 2 * e_A) →
            2 * e_B ≤ ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization (B.max' hBne) →
            A_leak.card + 2 * e_A + 1 < 2 * e_B →
            (∀ q ∈ A \ A_leak, ∃ L_q M_q : ℕ, M_q.primeFactors ⊆ B ∧
              L_q * M_q = σ 1 (q ^ (2 * e_A)) ∧ L_q ≤ 2 ^ (2 * e_A) ∧
              2 * q ^ (2 * e_A) ≤ (B.min' hBne) ^ (2 * e_A + 1)) →
            (∀ q ∈ A, q ^ a ≤ (B.max' hBne) ^ b) →
            (∃ q₁ ∈ A, ∃ q₂ ∈ A, q₁ ≠ q₂ ∧ MvPolynomial.aeval
              (fun i : Fin 2 ↦ (1 : ℚ) / (((if i = 0 then q₁ else q₂ : ℕ) : ℚ) ^ (2 * e_A + 1)))
              P₂ = 0) ∨ ((B.max' hBne : ℝ) ≤ M)) ∧
      (∀ k E : ℕ, 1 ≤ k → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (q e d : Fin k → ℕ), Function.Injective q → (∀ i, (q i).Prime) → (∀ i, e i ≤ E) →
          (∀ j, 2 ≤ d j) →
          (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) →
          MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
          (∏ i : Fin k, (q i : ℝ)) ≤ C ^ 2) ∧
      (∀ k E M : ℕ, 1 ≤ k → 1 ≤ M → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
        ∀ (q e d : Fin k → ℕ) (j₀ : Fin k), Function.Injective q → (∀ i, (q i).Prime) →
          (∀ i, e i ≤ E) → (∀ j, 1 ≤ d j) → 2 ≤ d j₀ →
          (∀ j, (q j) ^ (d j) ∣ ∏ i : Fin k, (q i - 1) * σ 1 ((q i) ^ (2 * e i))) →
          (∀ i, q i ≤ (q j₀) ^ M) →
          MvPolynomial.aeval (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * e i + 1))) P ≠ 0 →
          (q j₀ : ℝ) ≤ C ^ 2)) ∧
    -- Front 2: Lock C ω(d)=3 zero-Poly collapse, H1 radical atlas, Slice (ii)/(iii), trinomial Poly=0
    ((∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → 2 ≤ P.m.factorization q₀ →
        P.m.factorization q₀ ≠ 4 → (∀ q ∈ P.index.primeFactors, q₀ ≤ q) → n < B) ∧
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → omega P.index = 3 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.m.factorization q₀ ≠ 2 → n < B) ∧
      (∀ R K_d M : ℕ, ∃ B : ℕ,
        (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3G1 R K_d M n P q₀ → omega P.index = 3 → n < B) ∧
        (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
          ResLockCOmegaGe3GGt1 R K_d M n P q₀ → omega P.index = 3 → B ≤ n →
          P.m.factorization q₀ = 2 ∧ ∃ q₁ r : ℕ, q₁ < q₀ ∧ q₁ < r ∧ q₀ ≠ r ∧
            P.index.primeFactors = {q₁, q₀, r} ∧ P.m.factorization r = 1 ∧
            6 ≤ P.m.factorization q₁ ∧ (eulerGeneratorCofactor P q₀).factorization r = 1 ∧
            q₀ ∣ r ^ 2 + r + 1 ∧ q₁ ∣ r ^ 2 + r + 1 ∧ (q₀ ∣ P.s ∨ r ∣ P.s))) ∧
      (∀ (e : ℕ), 2 ≤ e → ∀ {δ : ℝ}, 0 < δ → ∃ A : ℝ, 0 < A ∧
        ∀ (n : ℕ) (P : OddPerfectParams n) (q₀ : ℕ), P.α = 1 → q₀ ∈ P.m.primeFactors →
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          let g := σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p
          (P.m.factorization q₀ = e → (P.v : ℝ) * ((g : ℝ) / (radical g : ℝ)) ≤ A * (q₀ : ℝ) ^ (1 + δ)) ∧
          (e ≤ P.m.factorization q₀ →
            (radical n : ℝ) ≤ A * (n : ℝ) ^ ((2 * (e : ℝ)) / (4 * (e : ℝ) - 1) + δ)) ∧
          (P.m.factorization q₀ = e → q₀ ∣ P.p + 1 →
            (radical n : ℝ) ≤ A * (n : ℝ) ^ ((4 * (e : ℝ) - 3) / (8 * (e : ℝ) - 7) + δ)) ∧
          (P.m.factorization q₀ = e → ¬ (q₀ ∣ P.p + 1) →
            (P.p : ℝ) ≤ A * (n : ℝ) ^ ((e : ℝ) / (4 * (e : ℝ) - 1) + δ))) ∧
      (∀ e₀ : ℕ, 5 ≤ e₀ → ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) →
        n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → n ≤ B) ∧
      ((∀ e₀ : ℕ, 5 ≤ e₀ → ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) →
          n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → q₀ ∣ P.s * P.v ^ 2 → n ≤ B) ∧
        (∀ e₀ : ℕ, 6 ≤ e₀ → ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) →
          n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → ¬ (q₀ ∣ P.s * P.v ^ 2) → n ≤ B)) ∧
      (K (1 / 24) ≤ (10 : ℝ) ^ 10 → ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ¬ (3 ∣ n) →
        n ≤ (radical n) ^ 2 → ∀ (P : OddPerfectParams n), P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        ((q₀ ∣ P.s * P.v ^ 2 ∧ 5 ≤ P.m.factorization q₀) → False) ∧
        ((¬ (q₀ ∣ P.s * P.v ^ 2) ∧ 6 ≤ P.m.factorization q₀) → False)) ∧
      ((∀ (e₀ : ℕ), 3 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 5 → ∃ B : ℕ, ∀ n : ℕ, Odd n →
          Nat.Perfect n → n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 →
          ∀ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          q₀ ∣ P.s * P.v ^ 2 → ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B) ∧
        (∀ (e₀ : ℕ), 3 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 4 → ∃ B : ℕ, ∀ n : ℕ, Odd n →
          Nat.Perfect n → n ≤ (radical n) ^ 2 → ∀ P : OddPerfectParams n, P.α = 1 →
          ∀ q₀ ∈ P.m.primeFactors, P.m.factorization q₀ = e₀ → P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          ¬ (q₀ ∣ P.s * P.v ^ 2) → (P.s : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B) ∧
        (∀ (θ : ℝ), θ < 2 → ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
          ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = 2 → P.p ∣ σ 1 (q₀ ^ 4) → IsPowerful (eulerGeneratorCofactor P q₀) →
          ((¬ (q₀ ∣ P.s * P.v ^ 2) ∧ (P.s : ℝ) ≤ (q₀ : ℝ) ^ θ) ∨
           (q₀ ∣ P.s * P.v ^ 2 ∧ ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ (θ - 1))) → n ≤ B)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ (q₀ r : ℕ), q₀ ∈ P.m.primeFactors →
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 → r ∈ P.m.primeFactors →
          P.m.factorization r = 2 → q₀ ^ 2 ∣ σ 1 (r ^ 4) →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ∧
      (∀ (P : MvPolynomial (Fin 3) ℤ), P ≠ 0 → P.support.card ≤ 3 → ∀ (L : Fin 3 → ℕ),
        (∀ i, 3 ≤ L i) → L 1 * L 2 + L 0 * L 2 + L 0 * L 1 < L 0 * L 1 * L 2 →
        ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) → Function.Injective q →
          MvPolynomial.aeval (fun i : Fin 3 ↦ ((q i ^ L i : ℚ)⁻¹)) P = 0 → ∃ i : Fin 3, q i ≤ M) ∧
      (∀ (P : MvPolynomial (Fin 3) ℤ), P ≠ 0 → P.support.card ≤ 3 → ∀ e₀ e₁ e₂ : ℕ,
        2 ≤ e₀ → 1 ≤ e₁ → 1 ≤ e₂ → ∃ M : ℕ, ∀ q : Fin 3 → ℕ, (∀ i, (q i).Prime) →
        Function.Injective q → MvPolynomial.aeval
          (fun i : Fin 3 ↦ ((q i ^ (![2 * e₀ + 1, 2 * e₁ + 1, 2 * e₂ + 1] i) : ℚ)⁻¹)) P = 0 →
        ∃ i : Fin 3, q i ≤ M)) ∧
    -- Front 3: ResLockBAlphaGe17 halved valuation cap, both half-factors nonempty, k = 2, 3 JRB
    ((∀ {a b R S n : ℕ}, Odd n → ∀ (P : OddPerfectParams n), ResLockBAlphaGe17 a b R S n P →
        let r := (P.α + 1) / 6
        ∀ q ∈ eulerPreimagesSqfreeS P, (q ∣ σ 1 (P.p ^ (r - 1)) ∨ q ∣ (P.p ^ r + 1) / 2) →
          (P.p : ℝ) ^ (194 * (q ^ 2 + q + 1).factorization P.p) <
            K (1 / 96) ^ 324 * (P.p : ℝ) ^ (99 * r + 194)) ∧
      (∀ {a b R S n : ℕ}, Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        ResLockBAlphaGe17 a b R S n P →
        let k := (P.α + 1) / 2
        let S_sv1 := (eulerPreimages P).filter (fun q ↦ P.m.factorization q = 1 ∧ q ∣ P.s * P.v)
        let S_sv1_A := S_sv1.filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)))
        let S_sv1_B := S_sv1.filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)
        let S_A := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ σ 1 (P.p ^ (k - 1)))
        let S_B := (eulerPreimagesSqfreeS P).filter (fun q ↦ q ∣ (P.p ^ k + 1) / 2)
        (K (1 / 96) ^ 1152 ≤ (n : ℝ) →
          1 ≤ eulerPreimagesValSum P S_sv1_A ∧ 1 ≤ eulerPreimagesValSum P S_sv1_B) ∧
        (89 ≤ P.α → K (1 / 96) ^ 350 ≤ (n : ℝ) →
          1 ≤ eulerPreimagesValSum P S_A ∧ 1 ≤ eulerPreimagesValSum P S_B)) ∧
      (∀ η : ℝ, 0 < η → ∃ (Poly : MvPolynomial (Fin 2) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q_i q_j : ℕ),
          q_i ∈ eulerPreimagesSqfreeS P → q_j ∈ eulerPreimagesSqfreeS P → q_i ≠ q_j →
          q_j ∣ lockBCofactor P q_i → MvPolynomial.aeval
            (fun idx : Fin 2 ↦ match idx with
              | 0 => (1 : ℚ) / (q_i : ℚ) ^ 3 | 1 => (1 : ℚ) / (q_j : ℚ) ^ 3) Poly ≠ 0 →
          let v_i := (q_i ^ 2 + q_i + 1).factorization P.p
          let v_j := (q_j ^ 2 + q_j + 1).factorization P.p
          (P.p : ℝ) ^ (v_i + v_j - 1) < (C / 2) * (q_i : ℝ) ^ (1 + 3 * η) * (q_j : ℝ) ^ (3 * η)) ∧
      (∀ η : ℝ, 0 < η → ∃ (Poly : MvPolynomial (Fin 3) ℚ) (C : ℝ), Poly ≠ 0 ∧ 0 < C ∧
        ∀ (n : ℕ), Odd n → ∀ (P : OddPerfectParams n) (q_a q_b q_c : ℕ),
          q_a ∈ eulerPreimagesSqfreeS P → q_b ∈ eulerPreimagesSqfreeS P →
          q_c ∈ eulerPreimagesSqfreeS P → q_a ≠ q_b → q_b ≠ q_c → q_a ≠ q_c →
          q_a ∣ lockBCofactor P q_b → q_b ∣ lockBCofactor P q_c → MvPolynomial.aeval
            (fun idx : Fin 3 ↦ match idx with
              | 0 => (1 : ℚ) / (q_a : ℚ) ^ 3 | 1 => (1 : ℚ) / (q_b : ℚ) ^ 3
              | 2 => (1 : ℚ) / (q_c : ℚ) ^ 3) Poly ≠ 0 →
          let v_a := (q_a ^ 2 + q_a + 1).factorization P.p
          let v_b := (q_b ^ 2 + q_b + 1).factorization P.p
          let v_c := (q_c ^ 2 + q_c + 1).factorization P.p
          (P.p : ℝ) ^ (v_a + v_b + v_c - 1) <
            (C / 2) * (q_c : ℝ) * ((q_a * q_b * q_c : ℕ) : ℝ) ^ (3 * η))) ∧
    -- Front 4: 2/3 m-smooth finiteness, Pasten log log n, GRH PS-smooth, (1-ε) p₁², D < 2 finiteness
    ((∀ {C₀ θ : ℝ}, 0 < C₀ → θ < 2 / 3 →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite) ∧
      (∀ T₀ : ℕ, 1 ≤ T₀ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
        (∀ q ∈ n.primeFactors, (n.factorization q + 1).divisors.card ≤ T₀) →
        Real.log (Real.log (n : ℝ)) ≤
          c₀ * Real.sqrt (nthLargestPrimeFactor n 1 : ℝ) * Real.log (nthLargestPrimeFactor n 1 : ℝ)) ∧
      (∀ (PS : Finset ℕ), (∀ r ∈ PS, r.Prime ∧ Odd r) → ∀ {β A : ℝ}, β < 2 → 0 < A →
        ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
          ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            (n.minFac : ℝ) ^ β → (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ)) ∧
      (∀ (PS : Finset ℕ), (∀ r ∈ PS, r.Prime ∧ Odd r) → ∀ {C β A : ℝ}, 0 < C → β < 2 → 0 < A →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ (omega n : ℝ) ≤ C * (n.minFac : ℝ) ^ A ∧
          ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
            (n.minFac : ℝ) ^ β}.Finite) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < 1 →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ (1 - ε) * (n.minFac : ℝ) ^ 2}.Finite) ∧
      (∀ {C D : ℝ}, 0 < C → D < 2 →
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ D}.Finite)) := by
  have hABC_std : ABCConjectureStmt := fun ε hε ↦ ⟨K ε, hABC ε hε⟩
  refine ⟨⟨iso_scalar_sigma_valuation_le_two_of_abc hABC_std,
    isoscalar_bipartite_excess_kill_of_jrb hJ, iso_scalar_shared_square_kill_of_jrb_rank2 hJ,
    opn_isoscalar_asymmetric_exp_bipartite_kill_of_abc_jrb hABC_std hJ,
    directed_two_core_scale_free_kill_of_jrb hJ, directed_excess_wide_band_kill_of_jrb hJ⟩,
   ⟨lock_c_omega_three_qmin_total_zero_poly_of_effective_abc K hABC,
    lock_c_omega_three_e0_ne_two_total_zero_poly_of_hirzebruch_vojta K hABC hTV,
    lock_c_omega_three_zero_poly_hirzebruch_collapse_master K hABC hTV,
    fun e he {_δ} hδ ↦ hirzebruch_vojta_unbounded_g_v_pinch_and_H1_radical_atlas_zero_poly hTV e he hδ,
    slice_ii_not3_total_finite_of_truncated_vojta hTV,
    slice_ii_not3_total_finite_of_effective_abc_alone K hABC,
    fun hK10 {_n _q0} hodd hperf h3 htierC P hα1 hq0 hpdvd ↦
      slice_ii_not3_direct_false_of_effective_abc_and_ochem_rao
        hOR K hABC hK10 hodd hperf h3 htierC P hα1 hq0 hpdvd,
    tier_C_slice_ii_unbounded_g_hirzebruch_vojta_crush hTV,
    tier_C_slice_i_unconditional_sqrt_and_slice_iii_case1b_half_plus_delta.2 K hABC,
    mvPolynomial_fin3_le_three_terms_elim_of_effective_abc K hABC,
    lock_c_omega_three_trinomial_poly_elim_of_effective_abc K hABC⟩,
   ⟨fun hodd P hB ↦ resLockBAlphaGe17_F1_F2_halved_val_cap_96 K hABC hodd P hB,
    fun hodd hperf P hB ↦ resLockBAlphaGe17_both_half_factors_nonempty K hABC hodd hperf P hB,
    fun η hη ↦ by
      obtain ⟨Poly, C, hP, hC, h⟩ := lockB_k2_edge_jrb hJ η hη
      exact ⟨Poly, C, hP, hC, fun n hodd P qi qj hi hj hne hdvd hne0 ↦
        (h n hodd P qi qj hi hj hne hdvd hne0).1⟩,
    lockB_k3_path_jrb hJ⟩,
   ⟨@finite_m_smooth_opn_lt_two_thirds_of_abc K hABC,
    opn_bounded_tau_largest_prime_loglog_sq_of_pasten hPasten,
    @explicit_grh_smooth_super_norton c hc hθ,
    @finite_opn_of_grh_poly_omega_and_smooth_exp c hc hθ,
    @finite_opn_of_grh_sharp_quadratic_spread c hc hθ,
    @finite_opn_of_grh_spread_lt_two c hc hθ⟩⟩

/-! ### 4. Part Z — Unified Anti-Spoof & Concrete-Witness Certification -/

/-- **Part Z — Unified Pure-`ℕ`/`ℤ` Anti-Spoof & Concrete-Witness Master Certification**
bundling all anti-spoof filters and concrete witness verifications across all 8 Wall 1 campaign
modules (`descartesSpoof`, Voight `-127`, `(397, 29)`, `p = 1801`, CE-5 `(5, 31)` / `(17, 307)`,
and 3-AP `(3, 5, 7)`). -/
theorem wall_one_campaign_antispoof_master :
    ((IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 3 ^ 2 ∣ σ 1 (7 ^ 2) * σ 1 (13 ^ 2)) ∧
      ((13167 : ℕ) = 3 ^ 2 * 7 * 11 * 19 ∧ (∀ q : ℕ, (13167 : ℕ).factorization q ≤ 2) ∧
        (-127 : ℤ) < 0 ∧ 3 ^ 2 ∣ σ 1 (7 ^ 2) * σ 1 (19 ^ 2)) ∧
      (Nat.Prime 29 ∧ Nat.Prime 397 ∧ 29 < 397 ∧
        29 ∣ σ 1 (397 ^ 6) ∧ 7 ∣ σ 1 (29 ^ 6) ∧ 11 ∣ σ 1 (397 ^ 10))) ∧
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61 ∧
      (∀ q : ℕ, (3003 : ℕ).factorization q ≤ 1) ∧ ((-127 : ℤ) + 1 < 0) ∧
      (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      hirzebruchInter 2 (logCanonicalClass 2) (logCanonicalClass 2) = 8 ∧
      hirzebruchInter 3 (logCanonicalClass 3) (logCanonicalClass 3) = 12) ∧
    (let N : ℕ := 198585576189;
      IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Perfect N ∧ 3 ∣ N ∧ radical N = 3480477 ∧
      27 * N < 2 * (radical N) ^ 2 ∧ 27 * N < 2 * (3 * 7 * 11 * 13 * 22021) ^ 2) ∧
    ((Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ 3 + 7 = 2 * 5 ∧
        MvPolynomial.aeval (fun i : Fin 3 ↦ ((![(3 : ℕ), 5, 7] i ^ 3 : ℚ)⁻¹))
          threeAPPolyThreeVar = 0) ∧
      (MvPolynomial.aeval
        (fun i : Fin 2 ↦ if i = 0 then ((3 ^ 3 : ℚ)⁻¹) else ((5 ^ 3 : ℚ)⁻¹))
        (gapPolyTwoVar 2) = 0) ∧
      (Nat.Prime 5 ∧ Nat.Prime 31 ∧ 31 = 5 ^ 2 + 5 + 1 ∧ radical 4 = 2) ∧
      (Nat.Prime 17 ∧ Nat.Prime 307 ∧ 307 = 17 ^ 2 + 17 + 1 ∧ radical 16 = 2) ∧
      (IsSpoofPerfect descartesSpoof ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021)) ∧
    (IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 198585576189 ∧
      (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021 ∧
      ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
      Nat.Prime 1801 ∧ 1801 % 12 = 1 ∧ 73 ^ 2 + 73 + 1 = 3 * 1801 ∧
      let a_4 : ℕ := 73 + 147 * 1801 + 441 * 1801 ^ 2 + 1470 * 1801 ^ 3;
      1801 ^ 4 ∣ a_4 ^ 2 + a_4 + 1) ∧
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧ 198585576189 = 22021 * 3003 ^ 2 ∧
      ¬ Nat.Prime 22021 ∧ (127 ∣ σ 1 (19 ^ 2) ∧ ¬ 127 ∣ 198585576189) ∧
      (31 ∣ σ 1 61 ∧ ¬ 31 ∣ 198585576189)) ∧
    (let N := descartesSpoofNat;
      N = 198585576189 ∧ N.minFac = 3 ∧ omega N = 6 ∧ N ≤ (radical N) ^ 2 ∧
      61 ≤ N.minFac ^ (3 * N.minFac) ∧
      (N.primeFactors.filter (fun q ↦ ∀ r ∈ ({3} : Finset ℕ), ¬ (r ∣ N.factorization q + 1))).card = 1 ∧
      N.primeFactors.filter (fun q ↦ 2 < N.factorization q) = ∅ ∧
      N.minFac ^ 113 < N.minFac ^ (20 * omega N) ∧ ¬ Nat.Perfect N) :=
  ⟨wall1_peeling_avalanche_antispoof_filter,
   ⟨descartes_and_voight_lock_c_omega3_hirzebruch_filter.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.2.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.2.2.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.2.2.2.2.1,
    descartes_and_voight_lock_c_omega3_hirzebruch_filter.2.2.2.2.2.2.2.1⟩,
   ⟨descartes_and_voight_radical_wall_half_filter.1,
    descartes_and_voight_radical_wall_half_filter.2.1,
    descartes_and_voight_radical_wall_half_filter.2.2.1,
    descartes_and_voight_radical_wall_half_filter.2.2.2.1,
    descartes_and_voight_radical_wall_half_filter.2.2.2.2.1,
    descartes_and_voight_radical_wall_half_filter.2.2.2.2.2.1⟩,
   concrete_witnesses_and_descartes_anti_spoof_filter,
   descartes_and_p1801_lockB_filter,
   descartesSpoof_cyclotomic_order_anti_spoof,
   descartes_grh_super_norton_anti_spoof⟩

end Strategy.Proofs
