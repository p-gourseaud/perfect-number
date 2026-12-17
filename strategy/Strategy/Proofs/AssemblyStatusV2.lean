module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.LockCAlphaOneStrata
public import Strategy.Proofs.OmegaSixAndLowerBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Synthèse d'assemblage v2 vers `OddPerfect` (`R12`)

Ce module consolide, sans `sorry` ni `axiom` et sans nouvelle `instance`, l'état avancé de
l'attaque vers `OddPerfectTarget` (`∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) en assemblant les verrous
stratifiés de `LockBFactorization`, `LockCAlphaOneStrata`, `ResidualLocksTight`,
`ZelinskyAndRoberts`, `EvenExponentsObstructions` et `OmegaSixAndLowerBound` :

## Bloc 0 — Auxiliaires privés (`_as2`)
- `m_pos_as2`, `exists_effective_abc_of_abc_as2` ;
- `lock_b_split_dispatch_as2` : répartiteur exact du Verrou B (`¬ (3 ∣ k)`, `α = 5`, `17 ≤ α`) ;
- `lock_c_strata_dispatch_as2` : répartiteur exact du Verrou C en 4 strates (`ω(d) = 2`,
  `3 ≤ ω(d) ∧ g = 1`, `3 ≤ ω(d) ∧ 1 < g`, `5 ≤ α`) ;
- `close_locks_bc_v2` : fermeture paramétrique conjointe `(GoalNoOddPerfectSmallEulerPowerStmt,
  GoalNoOddPerfectAlphaGeFiveStmt)` sous `EffectiveABCConjectureStmt K` et une unique borne
  `GoalNoOddPerfectBelowStmt B` (strictement anti-`IMP-12`).

## Bloc 1 — Socle inconditionnel v2, réduction aux 8 verrous et ponts classiques
- `odd_perfect_unconditional_master_summary_v2` (26 bornes et invariants inconditionnels,
  `19538715893697 ≤ n`, `57915 ≤ P.m`, `66875 ≤ P.index` pour `α = 1`, Kühnel, Norton, Grün,
  Nielsen, Zelinsky, Roberts, Brauer `15 * rad(m) ≤ m`, `bigOmega`, Klurman, Luca–Pomerance) ;
- `odd_perfect_unconditional_locks_reduction_v2` : réduction inconditionnelle de `OddPerfectTarget`
  aux 8 verrous disjoints et exhaustifs (Lock A + Lock B en 3 branches + Lock C en 4 strates) ;
- `iannucci_goto_ohno_master_bounds` : agrégation conditionnelle des bornes de Iannucci (1999,
  2000) et Goto–Ohno (2008).

## Bloc 2 — Réductions effectives v2 anti-`IMP-12` & Hiérarchie *abc*
- `no_odd_perfect_alpha_one_of_effective_abc_below_19538715893697` ;
- `no_odd_perfect_of_effective_abc_and_locks_v2` ;
- `no_odd_perfect_of_effective_abc_threshold_and_locks_v2` ;
- `no_odd_perfect_of_nterm_abc_and_locks_v2` ;
- `odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v2` (`∃ B, ∀ n, ...` et `.Finite`).

## Bloc 3 — Finitude globale unifiée v2 & Filtre anti-*spoof* (`IMP-04`)
- `global_captured_odd_perfect_finite_v2_of_abc` : finitude unifiée sous `EffectiveABC`, `ABC`,
  `NTermABC` et `BakerExplicitABC` ;
- `descartesSpoof_assembly_status_v2_filter` : certification 100 % symbolique sur `descartesSpoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_as2`) -/

private theorem m_pos_as2 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem exists_effective_abc_of_abc_as2 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem n_lt_euler_pow_cube_as2 {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

private theorem lock_b_split_dispatch_as2 (a b R S : ℕ)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False) :
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False := by
  intro n hodd hperf P hα5 hm_lt hsb hrad hsB hsA
  by_cases hk3 : 3 ∣ (P.α + 1) / 2
  · have hα_odd_r : Odd ((P.α + 1) / 2 / 3) := by
      have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
      have := P.hα4
      rw [Nat.odd_iff]
      omega
    by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
    · have hα_eq5 : P.α = 5 := by
        have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
        have := P.hα4
        omega
      obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
          hPs, hPv, _⟩ := alpha_five_exact_three_factorization n P hα_eq5
      have hk_eq3 : (P.α + 1) / 2 = 3 := by omega
      have hS_sB : S < sB := hsB sB y hsB_pos hy_pos (by rwa [hk_eq3])
      refine hResB_alpha5 n hodd hperf P hα_eq5 (hα_eq5 ▸ hm_lt) (hα_eq5 ▸ hsb) hrad
        ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
          hPs, hPv, hS_sB⟩
    · have hα_ge17 : 17 ≤ P.α := by
        have hr_ge3 : 3 ≤ (P.α + 1) / 2 / 3 := by
          have := Nat.odd_iff.mp hα_odd_r
          omega
        have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
        have := P.hα4
        omega
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
          s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
          hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd, _⟩ :=
        alpha_mod_six_eq_five_three_factorization n P hα5 hk3
      have hS_sB : S < sB := hsB sB y hsB_pos hy_pos hB_fac
      have hS_sA : S < sA := hsA (by omega : 9 ≤ P.α) sA x hsA_pos hx_pos hA_fac
      exact hResB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hm_lt hsb hrad
        ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
          hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd, hS_sB, hS_sA⟩
  · exact hResB_not3 n hodd hperf P hα5 hk3 hm_lt hsb hrad hsB hsA

private theorem lock_c_strata_dispatch_as2 (R : ℕ)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False := by
  intro n hodd hperf P hlt hrad hω_imp
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
    have hω2 : 2 ≤ omega P.index := hω_imp hα1
    have hω_cases : omega P.index = 2 ∨ 3 ≤ omega P.index := by omega
    rcases hω_cases with h2 | h3
    · exact hResC_omega2 n hodd hperf P hα1 hp_lt hrad h2
    · obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
        (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
      have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
        omega
      rcases hg_cases with hg1 | hg_gt1
      · exact hResC_omega_ge3_g1 n hodd hperf P hα1 hp_lt hrad h3 q₀ hq₀ hp_dvd hg1
      · exact hResC_omega_ge3_g_gt1 n hodd hperf P hα1 hp_lt hrad h3 q₀ hq₀ hp_dvd hg_gt1
  · exact hResC_alpha_ge5 n hodd hperf P hα5 hlt hrad

private theorem close_locks_bc_v2 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    GoalNoOddPerfectSmallEulerPowerStmt ∧ GoalNoOddPerfectAlphaGeFiveStmt := by
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  have hResB := lock_b_split_dispatch_as2 a b R S hResB_not3 hResB_alpha5 hResB_alpha_ge17
  have hResC := lock_c_strata_dispatch_as2 R hResC_omega2 hResC_omega_ge3_g1
    hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt := by
    intro n hodd hperf P hlt
    by_cases hrad : radical P.index ≤ R
    · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact hBelow n (lt_of_le_of_lt hn_le hB_C) hodd hperf
    · refine hResC n hodd hperf P hlt (Nat.lt_of_not_ge hrad) fun hα1 ↦ ?_
      have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
      exact (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt := by
    intro n hodd hperf P hα5
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
    · exact hSmall n hodd hperf P hlt
    · by_cases hrad : radical P.index ≤ R
      · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
          hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
        exact hBelow n (lt_of_le_of_lt hn_le hB_C) hodd hperf
      · by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
        · have hn_lt :=
            ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
              5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
          have h9 : 9 * 5 * b = 45 * b := by ring
          have h54 : 5 + 4 = 9 := by decide
          rw [h9, h54] at hn_lt
          exact hBelow n (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s)) hodd hperf
        · by_cases hsB_ex : ∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
              P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S
          · obtain ⟨sB, y, hsB_pos, hy_pos, hB_eq, hsB_le⟩ := hsB_ex
            have hpα_lt := ((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).1 sB y
              hsB_pos hy_pos hB_eq).2.2.2.2
            have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
              exact_mod_cast le_trans hsB_le (le_max_left S 1)
            have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) <
                (2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42 :=
              lt_of_lt_of_le hpα_lt
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 42)
                  (by positivity))
            have hn_r : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
              have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
                exact_mod_cast n_lt_euler_pow_cube_as2 P hm_lt
              rwa [Nat.cast_pow] at hcast
            have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
            exact hBelow n (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_sB)) hodd hperf
          · by_cases hsA_ex : 9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
                σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S
            · obtain ⟨hα9, sA, x, hsA_pos, hx_pos, hA_eq, hsA_le⟩ := hsA_ex
              have hpα_lt := (((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).2 sA x
                hsA_pos hx_pos hA_eq).2 hα9).2.2.2.2
              have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
                exact_mod_cast le_trans hsA_le (le_max_left S 1)
              have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45 :=
                lt_of_lt_of_le hpα_lt
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 45)
                    (pow_nonneg hK8_pos.le 80))
              have hn_r : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
                have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
                  exact_mod_cast n_lt_euler_pow_cube_as2 P hm_lt
                rwa [Nat.cast_pow] at hcast
              have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
              exact hBelow n (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_sA)) hodd hperf
            · refine hResB n hodd hperf P hα5 hm_lt (Nat.lt_of_not_ge hsb) (Nat.lt_of_not_ge hrad)
                (fun sB y hsB hy hB_eq ↦ ?_) (fun hα9 sA x hsA hx hA_eq ↦ ?_)
              · by_contra hle
                exact hsB_ex ⟨sB, y, hsB, hy, hB_eq, Nat.le_of_not_lt hle⟩
              · by_contra hle
                exact hsA_ex ⟨hα9, sA, x, hsA, hx, hA_eq, Nat.le_of_not_lt hle⟩
  exact ⟨hSmall, hAlpha5⟩

private theorem global_captured_v2_of_parts (a b R S : ℕ) (S_p : Finset ℕ) (D M M₂ : ℕ)
    (h1 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
      (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
        (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
          (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
          (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite)
    (h2 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2 ∧
      (radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨ P.s ≤ S ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))))}.Finite)
    (h3 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M}.Finite)
    (h4 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D}.Finite)
    (h5 : {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
        (3 ≤ P.m.factorization q₀ ∨
          (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
        P.u / q₀ ^ P.u.factorization q₀ ≤ M₂}.Finite) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
      (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
        (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
          (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
          (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
          (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
      (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
      (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
      (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
        (3 ≤ P.m.factorization q₀ ∨
          (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
        P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite := by
  refine ((((h1.union h2).union h3).union h4).union h5).subset ?_
  rintro n ⟨hodd, hperf, P, hcap⟩
  rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hB⟩ | hC1 | hC2 | hC3
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inl hm_lt⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl hrad)⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl hsub))⟩)))
  · rcases hB with hsb | ⟨hk3, hsS⟩ | hsB | hsA
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inl hsb⟩))⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨hodd, hperf, P, hα5, hk3, Or.inr (Or.inr ⟨hm_lt, Or.inr (Or.inl hsS)⟩)⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inr (Or.inl hsB)⟩))⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt, Or.inr (Or.inr hsA)⟩))⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨hodd, hperf, P, hC1⟩))
  · exact Or.inl (Or.inr ⟨hodd, hperf, P, hC2⟩)
  · exact Or.inr ⟨hodd, hperf, P, hC3⟩

/-! ### Bloc 1 — Socle inconditionnel v2, réduction aux 8 verrous & ponts classiques -/

/-- **[Bloc 1 — T1.1 (Socle inconditionnel v2 unifié)]** :
Agrège 26 bornes et invariants arithmétiques 100 % inconditionnels sur tout nombre parfait impair
`n` muni de sa paramétrisation canonique `P : OddPerfectParams n` (Kühnel, Norton, Grün, Nielsen,
Zelinsky, Roberts, Brauer `15 * rad(m) ≤ m`, `bigOmega`, Klurman, Luca–Pomerance, `57915 ≤ P.m`,
`66875 ≤ P.index` pour `α = 1`, `19538715893697 ≤ n`). -/
theorem odd_perfect_unconditional_master_summary_v2
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    19538715893697 ≤ n ∧
    5 ≤ omega n ∧
    (¬ (3 ∣ n) → 8 ≤ omega n) ∧
    (¬ (5 ∣ n) → 6 ≤ omega n) ∧
    (¬ (3 ∣ n) → ¬ (5 ∣ n) → 15 ≤ omega n) ∧
    (¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n) ∧
    3 * n.minFac < 2 * omega n + 6 ∧
    n < 2 ^ (4 ^ omega n) ∧
    P.p ^ 3 < 3 * n ∧
    (nthLargestPrimeFactor n 2) ^ 5 < n ∧
    (nthLargestPrimeFactor n 1) ^ 2 * (nthLargestPrimeFactor n 2) ^ 2 < n ∧
    (nthLargestPrimeFactor n 3) ^ 6 < n ∧
    (∀ k : ℕ, 1 ≤ k → (nthLargestPrimeFactor n k) ^ (2 * k - 1) < n) ∧
    (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
    (¬ (3 ∣ n) → P.p % 12 = 1 ∧ n % 12 = 1) ∧
    (3 ∣ n → n % 36 = 9 ∧
      (P.m.factorization 3 = 1 → 13 ∣ n ∧ n % 468 = 117) ∧
      (2 ≤ P.m.factorization 3 → n % 324 = 81)) ∧
    15 * radical P.m ≤ P.m ∧
    225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
    (2 * omega n + 3 ≤ bigOmega n ∧ 13 ≤ bigOmega n) ∧
    57915 ≤ P.m ∧
    15 ≤ P.index ∧
    15 * P.p ^ P.α < 2 * P.m ^ 2 ∧
    (radical n) ^ 14 < n ^ 9 ∧
    (radical n) ^ 26 < n ^ 17 ∧
    (P.α = 1 → 66875 ≤ P.index ∧ 66875 * P.p < 2 * P.m ^ 2 ∧ 4 * n < 5 * P.index ^ 3) ∧
    (5 ≤ P.α → 3 ≤ P.s ∧ ¬ (P.s ∣ P.p + 1) ∧ P.p ^ 2 < P.m ∧ 6125 * (radical n) ^ 2 ≤ n) := by
  have hge_n : 19538715893697 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_19538715893697 n (by omega) hodd hperf
  have hRob := roberts_touchard_congruence_refinement n hodd hperf P
  have h15rad := fifteen_mul_radical_m_le n hodd hperf P
  have hBO := odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P
  refine ⟨hge_n,
    sylvester_omega_ge_five n hodd hperf,
    eight_le_omega_of_not_three_dvd n hodd hperf,
    six_le_omega_of_not_five_dvd n hodd hperf,
    fifteen_le_omega_of_not_three_five_dvd n hodd hperf,
    twentyseven_le_omega_of_not_three_five_seven_dvd n hodd hperf,
    grun_minFac_bound n hodd hperf,
    nielsen_upper_bound n hodd hperf,
    euler_prime_cube_bound_unconditional n hodd hperf P,
    zelinsky_second_prime_pow_five_lt n hodd hperf,
    zelinsky_first_two_primes_sq_mul_lt n hodd hperf,
    zelinsky_third_prime_pow_six_lt n hodd hperf,
    zelinsky_kth_prime_pow_two_mul_sub_one_lt n hodd hperf,
    hRob.1,
    fun h3 ↦ ⟨(hRob.2.1 h3).1, (hRob.2.1 h3).2.1⟩,
    fun h3 ↦ ⟨(hRob.2.2 h3).1,
      fun hm3 ↦ ⟨((hRob.2.2 h3).2.1 hm3).1, ((hRob.2.2 h3).2.1 hm3).2.1⟩,
      (hRob.2.2 h3).2.2⟩,
    h15rad.1,
    h15rad.2.1,
    ⟨hBO.2.1, hBO.2.2.1⟩,
    m_ge_57915 n hodd hperf P,
    fifteen_le_index n hodd hperf P,
    fifteen_mul_euler_pow_lt_two_mul_m_sq n hodd hperf P,
    klurman_odd_perfect_radical_bound n hodd hperf,
    luca_pomerance_odd_perfect_upper_bound n hodd hperf,
    fun hα1 ↦ ⟨(alpha_one_index_ge_66875 n hodd hperf P hα1).1,
      (alpha_one_index_ge_66875 n hodd hperf P hα1).2,
      (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).1⟩,
    fun hα5 ↦ ?_⟩
  have hs3 : 3 ≤ P.s := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndvd, _, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  have hp2_lt : P.p ^ 2 < P.m := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
  have hrad_α5 : 6125 * (radical n) ^ 2 ≤ n :=
    (small_euler_power_parametric_radical_bound n hodd hperf P).2.2.2 hα5
  exact ⟨hs3, hndvd, hp2_lt, hrad_α5⟩

/-- **[Bloc 1 — T1.2 (Réduction inconditionnelle aux 8 verrous structurés)]** :
Réduit inconditionnellement `OddPerfectTarget` aux 8 sous-verrous disjoints et exhaustifs :
Verrou A serré (`α = 1, m < p`), Verrou B en 3 branches (`¬ (3 ∣ k)`, `α = 5`, `17 ≤ α`), et
Verrou C en 4 strates (`ω(d) = 2`, `3 ≤ ω(d) ∧ g = 1`, `3 ≤ ω(d) ∧ 1 < g`, `5 ≤ α`). -/
theorem odd_perfect_unconditional_locks_reduction_v2
    (hLockA : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.m < P.p → P.s = 1 → P.v < P.u → P.u < 2 * P.v →
      omega P.index = 1 → 13 ^ 16 ≤ P.index → 10 ^ 53 < n → P.p % 16 = 1 →
      2 * (radical n) ^ 48 < 25 * n ^ 25 →
      (∃ q ∈ P.m.primeFactors, 8 ≤ P.m.factorization q ∧ P.u = q ^ P.m.factorization q ∧
        P.p = σ 1 (q ^ (2 * P.m.factorization q))) → False)
    (hLockB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      3 ≤ P.s → ¬ (P.s ∣ P.p + 1) → P.p ^ 2 < P.m → 6125 * (radical n) ^ 2 ≤ n → False)
    (hLockB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → P.p ^ 2 < P.m → 6125 * (radical n) ^ 2 ≤ n →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ 13 ≤ s₁ ∧ 3 ≤ s₂ ∧ 7 ≤ sB ∧
        39 ≤ P.s ∧ 2 ≤ omega P.s) → False)
    (hLockB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α → P.p ^ 2 < P.m →
      6125 * (radical n) ^ 2 ≤ n →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧
        13 ≤ s₁ ∧ 3 ≤ s₂ ∧ 3 ≤ sA ∧ 7 ≤ sB ∧ 39 ≤ P.s ∧ 2 ≤ omega P.s) → False)
    (hLockC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → omega P.index = 2 → 38611 ≤ P.index → 66875 ≤ P.index →
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ 3 ≤ q₁ ∧ 7 ≤ q₂ ∧ 21 ≤ q₁ * q₂ ∧
        P.index.primeFactors = {q₁, q₂}) → False)
    (hLockC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → 3 ≤ omega P.index → 66875 ≤ P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        139 ≤ nonGeneratorPart P q₀ ∧ n < (nonGeneratorPart P q₀) ^ 6 → False)
    (hLockC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → 3 ≤ omega P.index → 66875 ≤ P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hLockC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) → P.p ^ 2 < P.m →
      6125 * (radical n) ^ 2 ≤ n → False) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt' | hm_lt'
    · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hp_lt'
      have hω2 : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
      have hd66875 : 66875 ≤ P.index := (alpha_one_index_ge_66875 n hodd hperf P hα1).1
      have hω_cases : omega P.index = 2 ∨ 3 ≤ omega P.index := by omega
      rcases hω_cases with hω2_eq | hω3
      · obtain ⟨⟨_, _, _, hd38611, _⟩, q₁, q₂,
            ⟨hq₁_p, hq₂_p, _, _, hq12, hq1_3, hq2_7, _, h21, hpf, _⟩, _⟩ :=
          alpha_one_omega_index_eq_two_classification n hodd hperf P hα1 hω2_eq
        exact hLockC_omega2 n hodd hperf P hα1 hp_lt hω2_eq hd38611 hd66875
          ⟨q₁, q₂, hq₁_p, hq₂_p, hq12, hq1_3, hq2_7, h21, hpf⟩
      · obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
        have hst := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
        have hg_pos : 0 < eulerGeneratorCofactor P q₀ := hst.1
        have hg_odd : Odd (eulerGeneratorCofactor P q₀) := hst.2.2.1
        have hg_lt : 3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) :=
          hst.2.2.2.2.2.2.2.1
        have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
          omega
        rcases hg_cases with hg1 | hg_gt1
        · have hco := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀
            hp_dvd hg1
          exact hLockC_omega_ge3_g1 n hodd hperf P hα1 hp_lt hω3 hd66875 q₀ hq₀ hp_dvd hg1
            ⟨hco.2.2.1.2.1, hco.2.2.1.2.2.2.2.2.1⟩
        · exact hLockC_omega_ge3_g_gt1 n hodd hperf P hα1 hp_lt hω3 hd66875 q₀ hq₀ hp_dvd hg_gt1
            ⟨hg_odd, hg_lt⟩
    · have hm_lt : P.m < P.p := by rwa [hα1, pow_one] at hm_lt'
      have hch := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
      have hω1 : omega P.index = 1 :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.1.mp hm_lt
      have hti := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
      obtain ⟨q, hq_mem, _, he8, _, _, hu_eq, _, hp_eq, _⟩ := hti.2.2.2.2.2.2.2.2.2.2
      exact hLockA n hodd hperf P hα1 hm_lt hch.1 hch.2.1 hch.2.2.1 hω1
        hti.2.2.1 hti.2.2.2.2.2.2.1 hti.1 hti.2.2.2.2.2.2.2.1
        ⟨q, hq_mem, he8, hu_eq, hp_eq⟩
  · have hs3 : 3 ≤ P.s := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndvd, _, _⟩ :=
      alpha_ge_five_s_half_factorization n P hα5
    have hp2_lt : P.p ^ 2 < P.m := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
    have hrad_α5 : 6125 * (radical n) ^ 2 ≤ n :=
      (small_euler_power_parametric_radical_bound n hodd hperf P).2.2.2 hα5
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact hLockC_alpha_ge5 n hodd hperf P hα5 hp_lt hs3 hndvd hp2_lt hrad_α5
    · by_cases hk3 : 3 ∣ (P.α + 1) / 2
      · have hα_odd_r : Odd ((P.α + 1) / 2 / 3) := by
          have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
          have := P.hα4
          rw [Nat.odd_iff]
          omega
        by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
        · have hα_eq5 : P.α = 5 := by
            have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
            have := P.hα4
            omega
          obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
              hPs, hPv, hs1_13, hs2_3, _, _, _, _, hsB_7, hs_39, hω_s, _⟩ :=
            alpha_five_exact_three_factorization n P hα_eq5
          exact hLockB_alpha5 n hodd hperf P hα_eq5 (hα_eq5 ▸ hm_lt) hp2_lt hrad_α5
            ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
              hPs, hPv, hs1_13, hs2_3, hsB_7, hs_39, hω_s⟩
        · have hα_ge17 : 17 ≤ P.α := by
            have hr_ge3 : 3 ≤ (P.α + 1) / 2 / 3 := by
              have := Nat.odd_iff.mp hα_odd_r
              omega
            have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
            have := P.hα4
            omega
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
              s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
              hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd, _,
              hs1_13, hs2_3, _, _, hsA_3, hsB_7, _, _, hs_39, _, _, hω_s, _⟩ :=
            alpha_mod_six_eq_five_three_factorization n P hα5 hk3
          exact hLockB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hm_lt hp2_lt hrad_α5
            ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
              hF0_fac, hF1_fac, hF2_fac, hA_fac, hB_fac, hs_eq, hv_eq, hs12_dvd,
              hs1_13, hs2_3, hsA_3, hsB_7, hs_39, hω_s⟩
      · exact hLockB_not3 n hodd hperf P hα5 hk3 hm_lt hs3 hndvd hp2_lt hrad_α5

/-- **[Bloc 1 — T1.3 (Ponts de Iannucci et Goto–Ohno agrégés)]** :
Sous `IannucciThirdPrimeStmt`, `IannucciSecondPrimeStmt` et `GotoOhnoLargestPrimeStmt`, regroupe
les minorations des 3 plus grands facteurs premiers, de `n`, de `P.m` (`11551155 ≤ P.m`), et de
`P.index` (`64365959 ≤ P.index` lorsque `P.α = 1`). -/
theorem iannucci_goto_ohno_master_bounds
    (hIan3 : IannucciThirdPrimeStmt)
    (hIan2 : IannucciSecondPrimeStmt)
    (hGO : GotoOhnoLargestPrimeStmt)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    101 ≤ nthLargestPrimeFactor n 3 ∧
    10001 ≤ nthLargestPrimeFactor n 2 ∧
    10 ^ 8 + 1 ≤ nthLargestPrimeFactor n 1 ∧
    (10 ^ 8 + 1) ^ 3 < 3 * n ∧
    (10 ^ 8 + 1) ^ 2 * (10 ^ 4 + 1) ^ 2 < n ∧
    10 ^ 24 < n ∧
    11551155 ≤ P.m ∧
    (P.α = 1 → 64365959 ≤ P.index ∧ 64365959 * P.p < 2 * P.m ^ 2) := by
  have h3 := iannucci_third_prime_lower_bounds hIan3 n hodd hperf P
  have h2 := iannucci_second_prime_lower_bounds hIan2 n hodd hperf P
  have h1 := goto_ohno_largest_prime_lower_bounds hGO n hodd hperf P
  have hc := goto_ohno_and_iannucci_combined_lower_bounds hGO hIan2 n hodd hperf
  exact ⟨h3.1, h2.1, h1.1, h1.2.1, hc.1, hc.2, h2.2.2.1, h1.2.2.2.2⟩

/-! ### Bloc 2 — Réductions effectives v2 anti-`IMP-12` & Hiérarchie *abc* -/

/-- **[Bloc 2 — T2.0 (Fermeture de `α = 1` sous borne `19538715893697`)]** :
Décharge `GoalNoOddPerfectBelowStmt 19538715893697` via `no_odd_perfect_below_19538715893697`
dès que `K (2 / 11) ^ 12 ≤ (19538715893697 : ℝ)`. -/
theorem no_odd_perfect_alpha_one_of_effective_abc_below_19538715893697
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hB : K (2 / 11) ^ 12 ≤ (19538715893697 : ℝ))
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt :=
  no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC 19538715893697
    (by simpa only [Nat.cast_ofNat] using hB) no_odd_perfect_below_19538715893697 hSmall

/-- **[Bloc 2 — T2.1 (Réduction effective v2 sous `EffectiveABC`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** borne finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 7 verrous ouverts stratifiés (Lock B en 3 branches + Lock C en 4
strates). -/
theorem no_odd_perfect_of_effective_abc_and_locks_v2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_v2 K hABC a b hb_pos hab R S B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_sB hB_sA hB_C hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall (Or.inl ⟨K, B, hABC, hB_A, hBelow⟩)
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.2 (Variante à seuil sur `K (2 / 11)` pour Lock A)]** :
Ferme le Verrou A via l'une des trois branches (`K (2 / 11) ≤ 28561`, `OchemRaoLowerBoundStmt ∧
K (2 / 11) ≤ 10 ^ 125`, ou `K (2 / 11) ^ 12 ≤ 19538715893697`), et réduit `OddPerfectTarget` aux
7 mêmes verrous stratifiés sous une unique borne `B`. -/
theorem no_odd_perfect_of_effective_abc_threshold_and_locks_v2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hLockA_thresh : K (2 / 11) ≤ 28561 ∨
      (OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125) ∨
      K (2 / 11) ^ 12 ≤ (19538715893697 : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_v2 K hABC a b hb_pos hab R S B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_sB hB_sA hB_C hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt := by
    rcases hLockA_thresh with h28561 | ⟨hOR, h125⟩ | h195
    · exact lock_a_effective_alpha_one_closure hSmall (Or.inr (Or.inl ⟨K, hABC, h28561⟩))
    · exact lock_a_effective_alpha_one_closure hSmall
        (Or.inr (Or.inr (Or.inl ⟨hOR, Or.inl ⟨K, hABC, h125⟩⟩)))
    · exact no_odd_perfect_alpha_one_of_effective_abc_below_19538715893697 K hABC h195 hSmall
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.3 (Réduction effective v2 sous `NTermABC`)]** :
Spécialise `NTermABCConjectureStmt K` à `k = 3` (et optionnellement `k = 4` pour le Verrou A)
pour réduire `OddPerfectTarget` aux 7 verrous stratifiés sous une unique borne `B`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v2
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K 4 (1 / 22) ^ 96 ≤ (B : ℝ))
    (hB_s : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K 3 (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K 3 (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  have hEff : EffectiveABCConjectureStmt (K 3) := effective_abc_of_nterm_abc K hNT
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_v2 (K 3) hEff a b hb_pos hab R S B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_sB hB_sA hB_C hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨K, B, hNT, hB_A, hBelow⟩))))
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.4 (Majoration uniforme et finitude sous Baker + 7 verrous stratifiés)]** :
Sous `BakerExplicitABCStmt`, la fermeture des 7 verrous stratifiés (écrasant le gap `s ^ 22`
jusqu'à tout `5 * a < 3 * b`) entraîne une borne uniforme `∃ B, ∀ n, Odd n → Nat.Perfect n → n < B`
et la finitude de `{n : ℕ | Odd n ∧ Nat.Perfect n}` (strictement anti-`IMP-12`). -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v2
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ S < sB) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ s₁ * s₂ ∣ 3 * P.s ∧ S < sB ∧ S < sA) → False)
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  have hResB := lock_b_split_dispatch_as2 a b R S hResB_not3 hResB_alpha5 hResB_alpha_ge17
  have hResC := lock_c_strata_dispatch_as2 R hResC_omega2 hResC_omega_ge3_g1
    hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  exact (two_tight_residual_locks_bound_and_finite_of_baker_abc hBaker a b hb_pos hab R S).2
    hResB hResC

/-! ### Bloc 3 — Finitude globale unifiée v2 & Filtre anti-*spoof* (`IMP-04`) -/

/-- **[Bloc 3 — T3.1 (Finitude globale unifiée v2 sous les 4 variantes de *abc*)]** :
Pour tous `a b : ℕ` (`0 < b`, `5 * a < 3 * b`), `D M M₂ R S : ℕ` et `S_p : Finset ℕ`, l'union
complète des clauses capturées (bande étroite, radical/support d'indice borné, verrou B continu
`s ^ b ≤ (p ^ α) ^ a`, `3 ∣ (α + 1) / 2 ∧ s ≤ S`, demi-équations `sB ≤ S` / `9 ≤ α ∧ sA ≤ S`,
et strates `α = 1` : `g = 1 ∧ m₀ ≤ M`, `ω(d) = 2 ∧ d ≤ D`, `ω(d) = 2 ∧ g * s ≤ M ∧ ...`) est finie
sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`. -/
theorem global_captured_odd_perfect_finite_v2_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ R S : ℕ) (S_p : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite) ∧
    (BakerExplicitABCStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite) := by
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (3 ∣ (P.α + 1) / 2 ∧ P.s ≤ S) ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S))) ∨
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂)}.Finite := by
    intro K hABC
    have hStrata := alpha_one_strata_captured_finite_of_abc D M M₂ R S_p
    exact global_captured_v2_of_parts a b R S S_p D M M₂
      ((global_tight_captured_odd_perfect_finite_of_abc a b hb_pos hab R S S_p).1 K hABC)
      ((alpha_mod_six_eq_five_captured_finite_of_abc a b hb_pos hab R S S_p).1 K hABC).2
      hStrata.1
      hStrata.2.1
      (hStrata.2.2.1 K hABC).2.2
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as2 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 3 — T3.2 (Filtre anti-*spoof* v2 de synthèse, 100 % symbolique `IMP-04`)]** :
Certifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`)
la séparation entre ses invariants arithmétiques et les bornes/obstructions v2 (`N < 19538715893697`,
`3003 < 57915`, `819 < 66875`, `¬ (15 * rad(3003) ≤ 3003)`, `Ω = 11 < 13`, `225 * rad(N)^2`
excédant `61^2 * 57057^2`, `ω(819) = 3`, absence de générateur sur `{3, 7, 11, 13}`, et
congruences de Roberts/Dris). -/
theorem descartesSpoof_assembly_status_v2_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
      radical N = 3480477 ∧ radical N < F) ∧
    (N < 19538715893697 ∧ 3003 < 57915 ∧ 819 < 66875 ∧
      ¬ (15 * radical 3003 ≤ 3003) ∧ ¬ (5 ∣ N) ∧
      omega N = 6 ∧ bigOmega N = 11 ∧ bigOmega N < 13 ∧ bigOmega N < 2 * omega N + 3 ∧
      61 ^ 2 * 57057 ^ 2 < 225 * (radical N) ^ 2) ∧
    (N % 468 = 117 ∧ N % 6084 = 1521 ∧ 13 ^ 5 < N ∧ 22021 ^ 2 * 13 ^ 2 < N ∧
      11 ^ 6 < N ∧ 3 * N < 22021 ^ 3 ∧ bigOmega N < 2 * omega N + 1) ∧
    (3003 < 22021 ∧ (91 : ℕ) ≠ 1 ∧ 22021 % 16 = 5 ∧ 22021 % 16 ≠ 1 ∧ N < 10 ^ 53 ∧
      omega 819 = 3 ∧ omega 819 ≠ 2 ∧ 819 < 38611 ∧ 819 < 13 ^ 16 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
      22021 % 7 = 6 ∧ 22021 % 7 ≠ 1 ∧ N % 36 = 9) := by
  intro N F
  have hAS := descartesSpoof_assembly_status_filter
  have hZR := descartesSpoof_zelinsky_and_roberts_filter
  have hEE := descartesSpoof_even_exponents_filter
  have hKL := descartesSpoof_kuhnel_and_lower_bound_filter
  have hLC := descartesSpoof_lock_c_strata_filter
  have hLB := descartesSpoof_and_p_eq_three_five_313_lock_b_filter
  have hN_eq : N = 198585576189 := hZR.1
  have hnot15 : ¬ (15 * radical 3003 ≤ 3003) := by
    have hnot7 : ¬ (7 * radical 3003 ≤ 3003) := hAS.2.2.1.2.2.1
    omega
  refine ⟨⟨hN_eq, hAS.1.1, hAS.1.2.1, hAS.1.2.2.1, hAS.1.2.2.2⟩,
    ⟨hKL.2.2.2.2.2.2.2.2,
      hKL.2.2.2.2.2.2.1, hKL.2.2.2.2.2.2.2.1, hnot15,
      hKL.2.2.2.1,
      hEE.2.2.2.1,
      hEE.2.2.2.2.1,
      hEE.2.2.2.2.2.1,
      hEE.2.2.2.2.2.2.1,
      hEE.2.2.2.2.2.2.2.2⟩,
    ⟨hN_eq ▸ hZR.2.1,
      hN_eq ▸ hZR.2.2.1,
      hN_eq ▸ hZR.2.2.2.1,
      hN_eq ▸ hZR.2.2.2.2.1,
      hN_eq ▸ hZR.2.2.2.2.2.1,
      hN_eq ▸ hZR.2.2.2.2.2.2.1,
      hN_eq ▸ hZR.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hAS.2.2.2.2.1, hAS.2.2.2.2.2.1, hAS.2.2.2.2.2.2.2.2.2.1, hLC.2.2.2.2.2.2.2.1.2,
      hAS.2.2.2.2.2.2.2.2.2.2, hLC.2.2.1.1, hLC.2.2.1.2, hLC.2.2.2.1,
      hAS.2.2.2.2.2.2.2.2.1, hLC.2.2.2.2.2.2.1,
      hLB.1.2.2.2.2.1, hLB.1.2.2.2.2.2.1, hN_eq ▸ hLB.1.2.2.2.2.2.2⟩⟩

end Strategy.Proofs
