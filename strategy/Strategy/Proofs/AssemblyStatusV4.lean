module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatusV3
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.LockCOmegaTwoComplete

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.DrisNarrowBandTight
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBTightBounds
import Strategy.Proofs.OmegaSixComplete
import Strategy.Proofs.OmegaSixLowerBoundTight

/-!
# Synthèse maîtresse v4 (`T11`) — Consolidation complète Runs #1 → #6 (`6` verrous résiduels)

Point d'entrée unifié de la bibliothèque `Strategy.Proofs` à l'issue des Runs #1 → #6 (**36 modules**,
zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro nouvelle `instance` [`IMP-06`], strictement
anti-`IMP-12`).

Consolide `AssemblyStatusV3` (`T1b + T2 + T3 + T4 + T6`) avec les trois modules finaux du Run #6 :
- **T8** (`LockCOmegaTwoDeep`) : collapse `α = 1 ∧ ω(d) = 2`, élimination inconditionnelle `S3/S4`,
  finitude 4-variantes hors `{S1, S2}` ;
- **T9** (`LockCOmegaGeThreeDeep`) : pont universel de Nielsen, relèvements inconditionnels
  `1575289 ≤ P.index`, `3315 ≤ m₀`, `10989227 ≤ P.index`, `345 ≤ radical P.index`, décomposition
  LTE `g = g_ram * g_unram`, rigidité `g ∈ {3, 5}`, finitude `CapturedT9` et resserrement effectif
  des 3 strates résiduelles du Verrou C (`hResC_alpha_ge5_tight`, `hResC_omega_ge3_g1_tight`,
  `hResC_omega_ge3_g_gt1_tight`) ;
- **T10** (`LockCOmegaTwoComplete`) : **fermeture à 100 % sous *abc*** de toute la strate
  `α = 1 ∧ ω(d) = 2` (Goormaghtigh + Nagell–Ljunggren + `ε = 1 / 239`), supprimant intégralement
  le verrou `hResC_omega2` (**7 → 6 verrous résiduels**).

## Théorèmes publics (`7` théorèmes)
1. `odd_perfect_unconditional_master_summary_v4` : socle inconditionnel complet (v3 + T8 + T9).
2. `odd_perfect_lt_bound_of_effective_abc_and_locks_v4` : borne explicite `n < B` sur tout nombre
   parfait impair sous `EffectiveABC` et les **6 verrous résiduels strictement resserrés**.
3. `no_odd_perfect_of_effective_abc_and_locks_v4` : réduction anti-`IMP-12` à **6 verrous**
   sous `EffectiveABCConjectureStmt K` et une unique vérification finie `GoalNoOddPerfectBelowStmt B`.
4. `no_odd_perfect_of_nterm_abc_and_locks_v4` : réduction anti-`IMP-12` à **6 verrous** sous
   `NTermABCConjectureStmt K`.
5. `odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v4` : borne uniforme `∃ B, ∀ n, ... → n < B`
   et finitude sous `BakerExplicitABCStmt` et les **6 verrous**.
6. `global_captured_odd_perfect_finite_v4_of_abc` : finitude globale unifiée (4 variantes *abc*)
   incluant `100 %` de `P.α = 1 ∧ omega P.index = 2` + `CapturedT9` + `CapturedV3`.
7. `descartesSpoof_assembly_status_v4_filter` : certification anti-*spoof* symbolique complète.
-/

open scoped ArithmeticFunction.sigma
open Assumptions Strategy

public section

namespace Strategy.Proofs

/-! ### Auxiliaires privés (`_as4`) -/

private theorem exists_effective_abc_of_abc_as4 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem eq_of_squarefree_mul_sq_eq_as4 {s₁ s₂ x₁ x₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : s₁ * x₁ ^ 2 = s₂ * x₂ ^ 2) : s₁ = s₂ := by
  have hs₁_pos : 0 < s₁ := Nat.pos_of_ne_zero hs₁.ne_zero
  have hs₂_pos : 0 < s₂ := Nat.pos_of_ne_zero hs₂.ne_zero
  have hsq_dvd : ∀ {a b u v : ℕ}, Squarefree a → 0 < a → 0 < b → 0 < u → 0 < v →
      a * u ^ 2 = b * v ^ 2 → a ∣ b := by
    intro a b u v ha ha0 hb0 hu0 hv0 h
    refine (Nat.factorization_le_iff_dvd ha0.ne' hb0.ne').mp fun q ↦ ?_
    have hq_eq : (a * u ^ 2).factorization q = (b * v ^ 2).factorization q :=
      congrArg (fun t ↦ t.factorization q) h
    rw [Nat.factorization_mul ha0.ne' (pow_ne_zero 2 hu0.ne'),
      Nat.factorization_mul hb0.ne' (pow_ne_zero 2 hv0.ne'),
      Nat.factorization_pow, Nat.factorization_pow] at hq_eq
    simp only [add_apply, smul_apply, smul_eq_mul] at hq_eq
    by_cases hqa : a.factorization q = 0
    · omega
    · have hqp : q.Prime := Nat.prime_of_mem_primeFactors
        (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hqa)
      have ha_le1 : a.factorization q ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ a.factorization q := by omega
        have hq2 : q * q ∣ a := by
          rw [← sq]
          exact (hqp.pow_dvd_iff_le_factorization ha0.ne').mpr h2
        exact hqp.ne_one (Nat.isUnit_iff.mp (ha q hq2))
      have ha1 : a.factorization q = 1 := by omega
      omega
  exact Nat.dvd_antisymm
    (hsq_dvd hs₁ hs₁_pos hs₂_pos hx₁ hx₂ heq)
    (hsq_dvd hs₂ hs₂_pos hs₁_pos hx₂ hx₁ heq.symm)

private theorem real_lt_cube_of_lt_as4 {x M : ℝ} (hx : 1 ≤ x) (hlt : x < M) :
    x < M ^ 3 := by
  have hM1 : 1 < M := lt_of_le_of_lt hx hlt
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMle : M ≤ M ^ 3 := by
    have hpow : M ^ 3 = M * M ^ 2 := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hMle

private theorem lock_b_effective_bound_as4
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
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
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α) :
    n < B := by
  by_cases hrad : radical P.index ≤ R
  · have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
      hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
    exact lt_of_le_of_lt hle hB_C
  · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
    by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
    · have hn_lt := ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
        5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
      rw [show 9 * 5 * b = 45 * b by ring, show 5 + 4 = 9 by decide] at hn_lt
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s)
    · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
      have hv3 := odd_perfect_unconditional_master_summary_v3 n hodd hperf P
      rcases hv3.1 with ⟨hn17, hω6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm984, _, _⟩
      have hv3_5 := hv3.2.2.2 hα5
      have h15s : 15 * P.s ≤ P.m := hv3_5.2.2.2.1
      have hΩ19 : 19 ≤ bigOmega n := hv3_5.2.2.2.2.2.1
      have h968 : 968877 * (radical n) ^ 2 ≤ n := hv3_5.2.2.2.2.2.2.1
      have hrad8 : (radical n) ^ 8 < n ^ 5 := hv3_5.2.2.2.2.2.2.2.1
      have h3445 : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := hv3_5.2.2.2.2.2.2.2.2.1
      have hn_rge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
      have hK48_nn : (0 : ℝ) ≤ K (1 / 24) ^ 48 := by positivity
      have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
      dsimp only at hT5
      have hlt_S : ∀ t : ℕ, t ≤ S →
          (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (t : ℝ) ^ 25 → n < B := by
        intro t ht hnt
        have ht_le : (t : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by exact_mod_cast le_trans ht (le_max_left S 1)
        have hpow_le : (t : ℝ) ^ 25 ≤ ((max S 1 : ℕ) : ℝ) ^ 25 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 25
        have hM_lt : (n : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
          lt_of_lt_of_le hnt (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        exact Nat.cast_lt.mp (lt_of_lt_of_le (real_lt_cube_of_lt_as4 hn_rge1 hM_lt) hB_S)
      by_cases hk3 : 3 ∣ (P.α + 1) / 2
      · have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
        have h3m : 3 ∣ P.m := hsr.1
        have h3n : 3 ∣ n := hsr.2.1
        have hn36 : n % 36 = 9 := hsr.2.2.1
        have hp13 : 13 ≤ P.p := hsr.2.2.2.2.1
        have hcoup3 := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).2.2.2.2.2.2 hk3
        have h217 : 217 ≤ P.s := hcoup3.1
        have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
        dsimp only at h3f
        rcases h3f with ⟨hr_odd, _, _, _, _, _, _, _, _, _, _, _, _, _,
          s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
          hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
          hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
        have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
          n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
          hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos hx_pos hy_pos
          hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf hF0 hF1 hF2 hA_fac hB_fac hPs hPv
        have hp32_clause : P.p % 3 = 2 →
            3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
          have h := hT1.2.2.2.2.2.2.2 hp32
          exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
            (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
        have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
          hs₁_sf hs₂_sf hF1 hF2
        by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
        · have hα_eq5 : P.α = 5 := by have := P.hα4; omega
          by_cases hsB_le : sB ≤ S
          · exact hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt)
          · exfalso
            obtain ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
              hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
              hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, _, hF0', hF1', hF2', hB_fac', hsBy2',
              hPs', hPv', _⟩ := alpha_five_exact_three_factorization n P hα_eq5
            have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
            have hk3_eq : (P.α + 1) / 2 = 3 := by omega
            have hs₀_eq : s₀' = s₀ := eq_of_squarefree_mul_sq_eq_as4 hs₀'_sf hs₀_sf hy₀'_pos hy₀_pos
              (hF0'.symm.trans (by rwa [hQ1] at hF0))
            have hs₁_eq : s₁' = s₁ := eq_of_squarefree_mul_sq_eq_as4 hs₁'_sf hs₁_sf hz₁'_pos hz₁_pos
              (hF1'.symm.trans (by rwa [hQ1] at hF1))
            have hs₂_eq : s₂' = s₂ := eq_of_squarefree_mul_sq_eq_as4 hs₂'_sf hs₂_sf hz₂'_pos hz₂_pos
              (hF2'.symm.trans (by rwa [hQ1] at hF2))
            have hsB_eq : sB' = sB := eq_of_squarefree_mul_sq_eq_as4 hsB'_sf hsB_sf hy'_pos hy_pos (by
              have hB' : 2 * sB' * y' ^ 2 = 2 * sB * y ^ 2 :=
                hB_fac'.symm.trans (by rw [← hk3_eq]; exact hB_fac)
              have h1 : 2 * (sB' * y' ^ 2) = 2 * (sB * y ^ 2) := by linarith
              exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1)
            subst hs₀_eq hs₁_eq hs₂_eq hsB_eq
            exact hResB_alpha5 n hodd hperf P hα_eq5 hp13 h3m h3n hn36
              (hα_eq5 ▸ hm_lt) (hα_eq5 ▸ hsb_lt) hR_lt hn17 hω6 h217 h15s hm984 hΩ19 h968 hrad8
              ⟨s₀', s₁', s₂', sB', y₀', z₁', z₂', y',
                hs₀'_pos, hs₁'_pos, hs₂'_pos, hsB'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hy'_pos,
                hs₀'_sf, hs₁'_sf, hs₂'_sf, hsB'_sf, hF0', hF1', hF2', hB_fac', hsBy2',
                hPs', hPv', h219_5m.1, h219_5m.2, Nat.lt_of_not_ge hsB_le, hp32_clause⟩
        · have hα_ge17 : 17 ≤ P.α := by
            have := Nat.odd_iff.mp hr_odd
            have := P.hα4
            omega
          have hT6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds
            K hABC n P hα_ge17 hk3
          dsimp only at hT6
          by_cases hs₀_le : s₀ ≤ S
          · have hn_lt := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.2.2 hm_lt
            have hs₀_rle : (s₀ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
              exact_mod_cast le_trans hs₀_le (le_max_left S 1)
            have hpow_le : (s₀ : ℝ) ^ 75 ≤ ((max S 1 : ℕ) : ℝ) ^ 75 :=
              pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_rle 75
            have hrew : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 =
                (3 : ℝ) ^ 75 * K (1 / 24) ^ 144 * ((max S 1 : ℕ) : ℝ) ^ 75 := by ring
            have hK144_nn : (0 : ℝ) ≤ K (1 / 24) ^ 144 := by positivity
            have hlt_B : (n : ℝ) < (B : ℝ) :=
              lt_of_lt_of_le hn_lt (le_trans
                (mul_le_mul_of_nonneg_left hpow_le (by positivity))
                (by rwa [← hrew]))
            exact Nat.cast_lt.mp hlt_B
          · by_cases hs₁_le : s₁ ≤ S
            · have hn_lt := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.2 hm_lt
              have h23 : (2 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤
                  (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 := by
                have h2le3 : (2 : ℝ) ^ 25 ≤ (3 : ℝ) ^ 25 := by norm_num
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2le3 hK48_nn) (by positivity)
              exact hlt_S s₁ hs₁_le (lt_of_lt_of_le hn_lt h23)
            · by_cases hs₂_le : s₂ ≤ S
              · have hn_lt := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.2 hm_lt
                have h4le : (n : ℝ) ≤ (4 : ℝ) ^ 25 * (n : ℝ) :=
                  le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
                have h1le3 : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤
                    (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by
                  rw [mul_assoc]
                  exact le_mul_of_one_le_left
                    (mul_nonneg hK48_nn (pow_nonneg (Nat.cast_nonneg s₂) 25))
                    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                exact hlt_S s₂ hs₂_le (lt_of_le_of_lt h4le (lt_of_lt_of_le hn_lt h1le3))
              · by_cases hsA_le : sA ≤ S
                · have hn_lt := ((hT5.2 sA x hsA_pos hx_pos hA_fac).2 (by omega)).2.2.2 hm_lt
                  have h1le3 : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤
                      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by
                    rw [mul_assoc]
                    exact le_mul_of_one_le_left
                      (mul_nonneg hK48_nn (pow_nonneg (Nat.cast_nonneg sA) 25))
                      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
                  exact hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3)
                · by_cases hsB_le : sB ≤ S
                  · exact hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt)
                  · exfalso
                    exact hResB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hp13 h3m h3n hn36
                      hm_lt hsb_lt hR_lt hn17 hω6 h217 h15s hm984 hΩ19 (h3445 (by omega)) hrad8
                      ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                        hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                        hx_pos, hy_pos, hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                        hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                        h219_5m.1, hs12_dvd, h219_5m.2,
                        Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le, Nat.lt_of_not_ge hs₂_le,
                        Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le, hp32_clause⟩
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
            exact le_mul_of_one_le_left
              (mul_nonneg hK48_nn (pow_nonneg (Nat.cast_nonneg sA) 25))
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
          exact hlt_S sA hsA_le (lt_of_lt_of_le hn_lt h1le3)
        · by_cases hsB_le : sB ≤ S
          · exact hlt_S sB hsB_le ((hT5.1 sB y hsB_pos hy_pos hB_fac).2.2.2.2.2.2 hm_lt)
          · exfalso
            have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
            exact hResB_not3 n hodd hperf P hα9 hk3 hm_lt hsb_lt hR_lt hn17 hω6 h15s hm984 hΩ19
              (h3445 hα9) hrad8
              ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le⟩

/-! ### Bloc 1 — Socle inconditionnel maître v4 (v3 + T8 + T9) -/

/-- **[Thm 1 — Socle inconditionnel maître v4]** :
Agrège `odd_perfect_unconditional_master_summary_v3` (`10^17 ≤ n`, `6 ≤ ω(n)`, `15 ≤ Ω(n)`,
`984555 ≤ P.m`, `rad(n)^62 < n^39`, `rad(n)^8 < n^5` pour `5 ≤ α`) avec tous les relèvements
inconditionnels du Run #6 (**T9**) :
- pont universel de Nielsen (`9^ω(P.v) < P.p^P.α`, `ω(n) ≤ 1 + ω(P.index) + ω(P.v)`) ;
- `5 ≤ P.α ∧ P.p ^ P.α < P.m → 8 * P.m < 5 * P.index ∧ 1575289 ≤ P.index` ;
- pour `P.α = 1` et **tout** `g ≥ 1` : `4 ≤ ω(m₀)`, `2145 ≤ rad(m₀)`, `3315 ≤ m₀`,
  `10989227 ≤ P.index`, `1 < g → 32967681 ≤ P.index`, `e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ P.index`,
  `e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ P.index`, `3 ≤ ω(P.index) → 345 ≤ rad(P.index)` ;
- décomposition LTE exacte `g = g_ram * g_unram` et rigidité complète `g = 3` / `g = 5`. -/
theorem odd_perfect_unconditional_master_summary_v4
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Socle complet v3 (T1b + T2 + T3 + T4 + T6)
    (10 ^ 17 ≤ n ∧ 6 ≤ omega n ∧ 15 ≤ bigOmega n ∧ 984555 ≤ P.m ∧
      (radical n) ^ 62 < n ^ 39 ∧ (radical n) ^ 30 < n ^ 19 ∧
      15 * radical P.m ≤ P.m ∧ 15 * P.p ^ P.α < 2 * P.m ^ 2) ∧
    -- (2) Pont universel de Nielsen (100 % ℕ, T9)
    (P.s * P.v ^ 2 < P.p ^ P.α ∧ 3 ^ omega P.v ≤ P.v ∧ 9 ^ omega P.v < P.p ^ P.α ∧
      omega n ≤ 1 + omega P.index + omega P.v ∧
      (∀ K_d V : ℕ, omega P.index ≤ K_d → P.v < V →
        omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ∧
      (∀ K_d X : ℕ, omega P.index ≤ K_d → P.p ^ P.α < X →
        omega P.v ≤ Nat.log 9 X ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X)))) ∧
    -- (3) Relèvement inconditionnel Verrou C `5 ≤ α ∧ p^α < m` (T9)
    (5 ≤ P.α → P.p ^ P.α < P.m → 8 * P.m < 5 * P.index ∧ 1575289 ≤ P.index) ∧
    -- (4) Relèvements universels `α = 1`, LTE `g_ram * g_unram` & rigidité `g ∈ {3, 5}` (T9)
    (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      let m₀ := nonGeneratorPart P q₀
      let e₀ := P.m.factorization q₀
      let g := eulerGeneratorCofactor P q₀
      (4 ≤ omega m₀ ∧ 2145 ≤ radical m₀ ∧ 3315 ≤ m₀ ∧
        10989227 ≤ P.index ∧ 10989227 * P.p < 2 * P.m ^ 2) ∧
      (P.s = 1 → 3317 ≤ P.u ∧ 11002489 ≤ P.index) ∧
      (1 < g → 32967681 ≤ P.index) ∧
      (e₀ = 1 → 49725 ≤ m₀ ∧ 2472575627 ≤ P.index ∧
        ¬ (q₀ ∣ g + 1) ∧ ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
      (e₀ = 2 → 9945 ≤ m₀ ∧ 98903027 ≤ P.index) ∧
      (3 ≤ omega P.index → 345 ≤ radical P.index) ∧
      (∃ g_ram g_unram : ℕ,
        0 < g_ram ∧ 0 < g_unram ∧ Odd g_ram ∧ Odd g_unram ∧ Nat.Coprime g_ram g_unram ∧
        g = g_ram * g_unram ∧ g_ram ∣ 2 * e₀ + 1 ∧
        (g_unram = 1 → g ∣ 2 * e₀ + 1 ∧ g ≤ 2 * e₀ + 1)) ∧
      (g = 3 → e₀ = 1 ∧ q₀ % 12 = 1 ∧ 13 ≤ q₀ ∧ P.p % 12 = 1 ∧
        3 * P.p = q₀ ^ 2 + q₀ + 1 ∧ 49725 ≤ m₀ ∧ 7417726881 ≤ P.index) ∧
      (g = 5 → e₀ = 2 ∧ q₀ % 5 = 1 ∧ 11 ≤ q₀ ∧ P.p % 20 = 1 ∧
        5 * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 ∧ 9945 ≤ m₀ ∧ 494515135 ≤ P.index)) := by
  have hv3 := odd_perfect_unconditional_master_summary_v3 n hodd hperf P
  rcases hv3.1 with ⟨hn17, hω6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hΩ15⟩, hm984, _, h15p⟩
  have hN := nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P
  refine ⟨⟨hn17, hω6, hΩ15, hm984,
      hv3.2.1.1, hv3.2.1.2.1, hv3.2.1.2.2.2.2.1, h15p⟩,
    ⟨hN.1.1, hN.1.2.2.1, hN.1.2.2.2.1, hN.1.2.2.2.2.1, hN.1.2.2.2.2.2.1, hN.1.2.2.2.2.2.2⟩,
    hN.2.1, fun hα1 q₀ hq₀ hp_dvd ↦ ?_⟩
  have hU := alpha_one_universal_m0_and_omega_ge_three_radical_bounds
    n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hL := alpha_one_cofactor_lte_decomposition_and_small_rigidity
    n hodd hperf P hα1 q₀ hq₀ hp_dvd
  dsimp only at hU hL ⊢
  obtain ⟨g_ram, g_unram, hr0, hu0, hro, huo, hcop, hgs, hrd, _, _, hgu1⟩ := hL.1
  refine ⟨⟨hU.1.1, hU.1.2.1, hU.1.2.2.1, hU.1.2.2.2.2.1, hU.1.2.2.2.2.2⟩,
    fun hs1 ↦ ⟨(hU.2.1 hs1).1, (hU.2.1 hs1).2.1⟩,
    fun hg1 ↦ (hU.2.2.1 hg1).1,
    fun he1 ↦ ⟨(hU.2.2.2.1 he1).1, (hU.2.2.2.1 he1).2.2.1,
      (hL.2.1 he1).1, (hL.2.1 he1).2.1, (hL.2.1 he1).2.2⟩,
    fun he2 ↦ ⟨(hU.2.2.2.2.1 he2).1, (hU.2.2.2.2.1 he2).2.2.1⟩,
    fun hω3 ↦ (hU.2.2.2.2.2.1 hω3).1,
    ⟨g_ram, g_unram, hr0, hu0, hro, huo, hcop, hgs, hrd, hgu1⟩,
    fun hg3 ↦ by
      have h := hL.2.2.2.1 hg3
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩,
    fun hg5 ↦ by
      have h := hL.2.2.2.2 hg5
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩

/-! ### Bloc 2 — Réductions maîtresses v4 à 6 verrous strictement resserrés (anti-`IMP-12`) -/

/-- **[Thm 2 — Borne explicite v4 sous `EffectiveABC` et les 6 verrous strictement resserrés]** :
Sous `EffectiveABCConjectureStmt K`, si les **6 verrous résiduels** (3 strates Verrou B +
3 strates Verrou C strictement resserrées par **T9**, **0 verrou sur `ω(d) = 2`** grâce à **T10**,
**0 verrou sur Lock A**) sont exclus, alors **tout** nombre parfait impair vérifie `n < B`. -/
theorem odd_perfect_lt_bound_of_effective_abc_and_locks_v4
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB₀ : K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_w3 : (B₀ ^ B₀) ^ 12 ≤ B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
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
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
          (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
            (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
              (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
            (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
              S < s₁) ∧
            (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
  have hT9 := (close_lock_c_residual_strata_of_effective_abc K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ B₀ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hB₀ hXs hXS hV hB_rad hB_w3 hB_niel
    hResC_alpha_ge5_tight hResC_omega_ge3_g1_tight hResC_omega_ge3_g_gt1_tight).1
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · have hp_lt_m : P.p < P.m := by rwa [hα1, pow_one] at hp_lt
      have hω2_ge : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt_m
      rcases (by omega : omega P.index = 2 ∨ 3 ≤ omega P.index) with hω2 | hω3
      · rcases alpha_one_omega_two_radical_bound_or_s1_s2 K hABC M₀ hM₀ n hodd hperf P hα1 hω2 with
          hrad_lt | hsurv
        · have hrad_le : radical P.index ≤ R := le_trans (le_of_lt hrad_lt) hR_M₀
          have hle := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
            hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad_le
          exact lt_of_le_of_lt hle hB_rad
        · have hn_lt := s1_s2_unified_effective_abc_bound K hABC M₀ M₂₃₉ hM₀ hM₂₃₉
            n hodd hperf P hα1 hω2 hsurv
          exact lt_of_lt_of_le hn_lt hB_s1s2
      · exact hT9 n hodd hperf P (Or.inr ⟨hα1, hω3⟩)
    · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
      obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
        dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
      exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact hT9 n hodd hperf P (Or.inl ⟨hα5, hp_lt⟩)
    · exact lock_b_effective_bound_as4 K hABC a b hb_pos hab R S B₁ B_p B₂ B
        hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_s hB_S hB_rad
        hResB_not3 hResB_alpha5 hResB_alpha_ge17 n hodd hperf P hα5 hm_lt

/-- **[Thm 3 — Réduction maîtresse v4 à 6 verrous sous `EffectiveABC` (anti-`IMP-12`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** vérification finie
`GoalNoOddPerfectBelowStmt B`, réduit `OddPerfectTarget` aux **6 verrous résiduels strictement
resserrés** (`T8 + T9 + T10`, **0 verrou sur `ω(d) = 2`**). -/
theorem no_odd_perfect_of_effective_abc_and_locks_v4
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB₀ : K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hXs : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_w3 : (B₀ ^ B₀) ^ 12 ≤ B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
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
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
          (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
            (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
              (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
            (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
              S < s₁) ∧
            (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    OddPerfectTarget :=
  fun n hodd hperf ↦ hBelow n
    (odd_perfect_lt_bound_of_effective_abc_and_locks_v4 K hABC a b hb_pos hab
      R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B
      hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₂₃₉ hR_M₀ hB₀ hXs hXS hV
      hB_A hB_s hB_S hB_rad hB_w3 hB_niel hB_s1s2
      hResB_not3 hResB_alpha5 hResB_alpha_ge17
      hResC_alpha_ge5_tight hResC_omega_ge3_g1_tight hResC_omega_ge3_g_gt1_tight n hodd hperf)
    hodd hperf

/-- **[Thm 4 — Variante `NTermABC` à 6 verrous strictement resserrés (anti-`IMP-12`)]** :
Spécialise `no_odd_perfect_of_effective_abc_and_locks_v4` via `effective_abc_of_nterm_abc`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v4
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K 3 (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB₀ : K 3 (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hXs : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (15 * b) ≤ (X_s : ℝ))
    (hXS : (3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ))
    (hV : K 3 (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 39 ≤ (V : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_rad : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_w3 : (B₀ ^ B₀) ^ 12 ≤ B)
    (hB_niel : max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
      (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V))) ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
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
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
          (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
            (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
              (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
            (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
              S < s₁) ∧
            (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    OddPerfectTarget :=
  no_odd_perfect_of_effective_abc_and_locks_v4 (K 3) (effective_abc_of_nterm_abc K hNT)
    a b hb_pos hab R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hM₂₃₉ hR_M₀ hB₀ hXs hXS hV
    hB_A hB_s hB_S hB_rad hB_w3 hB_niel hB_s1s2 hBelow
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_alpha_ge5_tight hResC_omega_ge3_g1_tight hResC_omega_ge3_g_gt1_tight

/-- **[Thm 5 — Majoration uniforme et finitude v4 sous Baker et les 6 verrous (anti-`IMP-12`)]** :
Sous `BakerExplicitABCStmt`, si les **6 verrous résiduels** (à `R` assez grand ou tout `R₀` fixé
et `R := max R₀ (M₀ ^ 9)`) sont exclus — ici pour `K_d, S, M, R₀ : ℕ` quelconques avec une
hypothèse de fermeture pour un `R` choisi après `K` ou plus simplement dès que les 6 verrous sont
exclus à `R_0` quelconque et que `hResB_*`/`hResC_*_tight` valent au-delà de `R_0` — on obtient
directement `(∃ B, ∀ n, Odd n → Nat.Perfect n → n < B) ∧ {n | Odd n ∧ Nat.Perfect n}.Finite`. -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v4
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R₀ K_d S M : ℕ)
    (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
      (P.p ^ P.α) ^ a < P.s ^ b → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ sA sB x y : ℕ,
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧
        ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
        S < sA ∧ S < sB) → False)
    (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
        219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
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
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hResC_alpha_ge5_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R₀ < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m → 1575289 ≤ P.index →
      (K_d < omega P.index ∨
        ((P.p ^ P.α) ^ a < P.s ^ b ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) ∧
          (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
            (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ →
              (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 → S < s₀) ∧
            (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
              S < s₁) ∧
            (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
              (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
              S < s₂)))) → False)
    (hResC_omega_ge3_g1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R₀ < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        3315 ≤ nonGeneratorPart P q₀ → 10989227 ≤ P.index →
        (P.m.factorization q₀ = 1 → 49725 ≤ nonGeneratorPart P q₀ ∧ 2472575627 ≤ P.index) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 98903027 ≤ P.index) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ → M < P.s) → False)
    (hResC_omega_ge3_g_gt1_tight : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R₀ < radical P.index → 3 ≤ omega P.index → 345 ≤ radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 984555 ≤ P.m →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        3315 ≤ nonGeneratorPart P q₀ → 32967681 ≤ P.index →
        (P.m.factorization q₀ = 1 →
          49725 ≤ nonGeneratorPart P q₀ ∧ 7417726881 ≤ P.index ∧
          ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) →
        (P.m.factorization q₀ = 2 → 9945 ≤ nonGeneratorPart P q₀ ∧ 296709081 ≤ P.index) →
        (eulerGeneratorCofactor P q₀ = 3 →
          P.m.factorization q₀ = 1 ∧ q₀ % 12 = 1 ∧ P.p % 12 = 1) →
        (eulerGeneratorCofactor P q₀ = 5 →
          P.m.factorization q₀ = 2 ∧ q₀ % 5 = 1 ∧ P.p % 20 = 1) →
        ¬ IsLockCOmegaThreeCaptured P q₀ →
        (omega P.index ≤ K_d → 3 ≤ P.m.factorization q₀ →
          M < eulerGeneratorCofactor P q₀ * P.s) → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨M₂₃₉, hM₂₃₉⟩ := exists_nat_gt (K (1 / 239))
  set R : ℕ := max R₀ (M₀ ^ 9)
  have hR₀_le : R₀ ≤ R := le_max_left R₀ (M₀ ^ 9)
  have hR_M₀ : M₀ ^ 9 ≤ R := le_max_right R₀ (M₀ ^ 9)
  obtain ⟨B₁₀, hB₁₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7)
  set B₁ : ℕ := max B₁₀ 1
  have hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ) :=
    lt_of_lt_of_le hB₁₀ (by exact_mod_cast le_max_left B₁₀ 1)
  obtain ⟨B_p₀, hB_p₀⟩ := exists_nat_gt (K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35)
  set B_p : ℕ := max B_p₀ 1
  have hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ) :=
    lt_of_lt_of_le hB_p₀ (by exact_mod_cast le_max_left B_p₀ 1)
  obtain ⟨B₂₀, hB₂₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7)
  set B₂ : ℕ := max B₂₀ 1
  have hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ) :=
    lt_of_lt_of_le hB₂₀ (by exact_mod_cast le_max_left B₂₀ 1)
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((9 ^ 21 * M₀ ^ 17 : ℕ) : ℝ) ^ 7)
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
  set B_w3 : ℕ := (B₀ ^ B₀) ^ 12
  set B_niel : ℕ := max (max (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_s)))
    (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))) (2 ^ (4 ^ (1 + K_d + Nat.log 3 V)))
  set B_s1s2 : ℕ := 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13
  set B : ℕ := max (max (max B_A B_s) (max B_S B_rad)) (max (max B_w3 B_niel) B_s1s2)
  have hBA_le : B_A ≤ B :=
    le_trans (le_max_left B_A B_s) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBs_le : B_s ≤ B :=
    le_trans (le_max_right B_A B_s) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBS_le : B_S ≤ B :=
    le_trans (le_max_left B_S B_rad) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hbound := odd_perfect_lt_bound_of_effective_abc_and_locks_v4 K hABC a b hb_pos hab
    R K_d S M B₁ B_p B₂ M₀ B₀ M₂₃₉ X_s X_S V B
    (le_max_right _ _) hB₁ hBp (le_max_right _ _) hB₂ hM₀ hM₂₃₉ hR_M₀ hB₀
    hXs₀.le hXS₀.le hV₀.le
    (le_trans hB_A₀.le (by exact_mod_cast hBA_le))
    (le_trans hB_s₀.le (by exact_mod_cast hBs_le))
    (le_trans hB_S₀.le (by exact_mod_cast hBS_le))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right B_S B_rad)
      (le_trans (le_max_right _ _) (le_max_left _ _))))
    (le_trans (le_max_left B_w3 B_niel) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right B_w3 B_niel) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    (fun n ho hp P h1 h2 h3 h4 hR ↦ hResB_not3 n ho hp P h1 h2 h3 h4 (lt_of_le_of_lt hR₀_le hR))
    (fun n ho hp P h1 h2 h3 h4 h5 h6 h7 hR ↦
      hResB_alpha5 n ho hp P h1 h2 h3 h4 h5 h6 h7 (lt_of_le_of_lt hR₀_le hR))
    (fun n ho hp P h1 h2 h3 h4 h5 h6 h7 h8 hR ↦
      hResB_alpha_ge17 n ho hp P h1 h2 h3 h4 h5 h6 h7 h8 (lt_of_le_of_lt hR₀_le hR))
    (fun n ho hp P h1 h2 hR ↦ hResC_alpha_ge5_tight n ho hp P h1 h2 (lt_of_le_of_lt hR₀_le hR))
    (fun n ho hp P h1 h2 hR ↦
      hResC_omega_ge3_g1_tight n ho hp P h1 h2 (lt_of_le_of_lt hR₀_le hR))
    (fun n ho hp P h1 h2 hR ↦
      hResC_omega_ge3_g_gt1_tight n ho hp P h1 h2 (lt_of_le_of_lt hR₀_le hR))
  exact ⟨⟨B, hbound⟩, (Set.finite_lt_nat B).subset fun n ⟨ho, hp⟩ ↦ hbound n ho hp⟩

/-! ### Bloc 3 — Finitude globale unifiée v4 (4 variantes *abc*) & Filtre anti-*spoof* -/

/-- **[Thm 6 — Finitude globale unifiée v4 sous les 4 variantes *abc*]** :
L'union de l'ensemble des régimes capturés v3, de **100 % de la strate `P.α = 1 ∧ omega P.index = 2`**
(**T10**, sans restriction sur `g`, `s`, `e₀` ni `q₀`) et de toute la réunion **`CapturedT9`**
(**T9** : `IsLockCOmegaThreeCaptured`, fermeture paramétrique `ω(d) = k` dès `k + 4 ≤ 2e₀`,
`3 ≤ e₀ ∧ g * s ≤ M` et `5 ≤ α ∧ ω(d) ≤ K_d` couplés à Nielsen) est finie sous `EffectiveABC`,
`ABC`, `NTermABC` et `BakerExplicitABC`. -/
theorem global_captured_odd_perfect_finite_v4_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R K_d S : ℕ) (S_p : Finset ℕ) :
    let CapturedV4 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        -- (1) Lock A, rad(d) ≤ R, d S_p-friable, et Verrou B capturé (v3)
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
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
        -- (2) 100 % de `α = 1 ∧ ω(d) = 2` (T10 — sans aucune condition auxiliaire !)
        (P.α = 1 ∧ omega P.index = 2) ∨
        -- (3) Régimes `α = 1, g = 1, m₀ ≤ M` (v3)
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        -- (4) Strates T9 (`IsLockCOmegaThreeCaptured`, `ω(d) = k` paramétrique, Nielsen `K_d`)
        (∃ q₀ : ℕ, IsLockCOmegaThreeCaptured P q₀) ∨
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
                  s₂ ≤ S)))))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV4.Finite) ∧
    (ABCConjectureStmt → CapturedV4.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedV4.Finite) ∧
    (BakerExplicitABCStmt → CapturedV4.Finite) := by
  intro CapturedV4
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedV4.Finite := by
    intro K hABC
    have hv3 := (global_captured_odd_perfect_finite_v3_of_abc
      a b hb_pos hab D M M₂ Q₁ Q R S S_p).1 K hABC
    have hT10 := (alpha_one_omega_two_complete_finite_of_abc.1 K hABC).2
    have hT9 := (lock_c_omega_ge_three_captured_finite_of_abc
      a b hb_pos hab K_d S M).1 K hABC
    refine ((hv3.union hT10).union hT9).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with h1 | h2 | h3 | h4 | hω2 | hm0 | ht9_1 | ht9_2 | ht9_3 | ht9_4
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inl h1⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl h2)⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl h3))⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩)
    · exact Or.inl (Or.inr ⟨hodd, hperf, P, hω2⟩)
    · exact Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm0))))⟩)
    · exact Or.inr ⟨hodd, hperf, P, Or.inl ht9_1⟩
    · exact Or.inr ⟨hodd, hperf, P, Or.inr (Or.inl ht9_2)⟩
    · exact Or.inr ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl ht9_3))⟩
    · exact Or.inr ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr ht9_4))⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as4 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Thm 7 — Filtre anti-*spoof* v4 complet (`IMP-04` / `IMP-13`)]** :
Certifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003^2`, `d = 819`)
et les témoins de frontière de T7 (`v3`), T9 (LTE `11`, `37` et rigidité `g ∈ {3, 5, 7, 13}`)
et T10 (Goormaghtigh `31`, `8191`, `c_r = 2`, seuils `R = 3` vs `R = 17`) la séparation complète
de tous les théorèmes de `AssemblyStatusV4`. -/
theorem descartesSpoof_assembly_status_v4_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
      N < 10 ^ 17 ∧ omega N = 6 ∧ bigOmega N = 11 ∧ bigOmega N < 15) ∧
    (N ^ 39 < F ^ 62 ∧ (radical N) ^ 62 < N ^ 39) ∧
    (819 = 3 ^ 2 * 7 * 13 ∧ omega 819 = 3 ∧ omega 819 ≠ 2 ∧
      radical 819 = 273 ∧ 273 < 345 ∧ 3003 < 3315 ∧ 819 < 10989227) ∧
    (11 % 7 = 4 ∧ 7 ∣ 21 ∧ (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) ∧ ¬ ((7 ^ 2 : ℕ) ∣ 21) ∧
      σ 1 (13 ^ 2) = 3 * 61 ∧ σ 1 (11 ^ 4) = 5 * 3221) ∧
    ((σ 1 (5 ^ 2) = 31 ∧ σ 1 (2 ^ 4) = 31 ∧ Nat.Prime 31) ∧
      (90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90) ∧
      (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 < 13) ∧
      (3 * 17 ^ 3 ≤ 4 * (17 - 1) ^ 3 ∧ 2 * 17 ^ 3 ≤ 3 * (17 - 1) ^ 3)) := by
  intro N F
  have hv3 := descartesSpoof_assembly_status_v3_filter
  have ht9 := descartesSpoof_and_lte_counterexamples_lock_c_omega_ge_three_filter
  have ht10 := descartesSpoof_lock_c_omega_two_complete_filter
  exact ⟨⟨hv3.1.1, hv3.1.2.1, hv3.1.2.2.1, hv3.2.1.1, hv3.2.1.2.2.2.2.2.2.1,
      hv3.2.1.2.2.2.2.2.2.2.1, hv3.2.1.2.2.2.2.2.2.2.2⟩,
    ⟨hv3.2.2.1.2.1, hv3.2.2.1.2.2.2.2.2⟩,
    ⟨ht9.2.1.1, ht9.2.1.2.1, ht10.2.1.2, ht9.2.1.2.2.1, ht9.2.1.2.2.2.1,
      ht9.2.1.2.2.2.2.1, ht9.2.1.2.2.2.2.2.1⟩,
    ⟨ht9.2.2.1.1, ht9.2.2.1.2.1, ht9.2.2.1.2.2.1, ht9.2.2.1.2.2.2.1,
      ht9.2.2.2.1.2.2.2.2, ht9.2.2.2.2.1.2.2.2.2⟩,
    ⟨ht10.2.2.2.2.1, ht10.2.2.2.2.2.1, ht10.2.2.2.2.2.2.1,
      ⟨ht10.2.2.2.2.2.2.2.2.2.2.1, ht10.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩

end Strategy.Proofs

end
