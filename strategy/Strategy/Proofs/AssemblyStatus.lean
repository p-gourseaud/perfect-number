module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.LucaPomeranceUpper
public import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Synthèse d'assemblage et statut global vers `OddPerfect` (`R6`)

Ce module rassemble, sans `sorry` ni `axiom`, l'état consolidé de l'attaque vers
`OddPerfectTarget` (`∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) en reliant les résultats inconditionnels
et conditionnels établis dans `Assumptions.Proofs` et `Strategy.Proofs` :

## Bloc 0 — Auxiliaires privés (`_as`)
- Positivité de `P.m` et `P.index`, extraction d'une fonction de constante effective depuis
  `ABCConjectureStmt`, majoration combinatoire `le_pow_self_of_prime_pow_lt_as`, majoration
  `radical_le_prod_filter_prime_as` et borne cubique `n < (P.p ^ P.α) ^ 3` quand `P.m < P.p ^ P.α`.

## Bloc 1 — Socle inconditionnel unifié et spécialisations propres de `Strategy.Reductions`
- `odd_perfect_unconditional_master_summary` : agrégation de 14 bornes et invariants inconditionnels
  (`48885890625 ≤ n`, `5 ≤ ω(n)`, Sylvester `3 ∤ n → 8 ≤ ω(n)`, Grün, Nielsen, Acquaah–Konyagin,
  `19305 ≤ m`, Chen–Chen `15 ≤ d`, Brauer `7 * rad(m) ≤ m`, Klurman, Luca–Pomerance, et branches
  `α = 1` / `5 ≤ α`).
- `odd_perfect_unconditional_three_locks_reduction` : réduction inconditionnelle de
  `OddPerfectTarget` aux trois verrous ouverts A (`α = 1, m < p`), B (`5 ≤ α`) et C
  (`α = 1, p < m`), branchant explicitement `no_odd_perfect_of_alpha_dichotomy` et
  `no_odd_perfect_alpha_one_of_dris_and_narrow_band`.
- 5 spécialisations propres déchargeant les réductions valides de `Strategy.Reductions`
  (`no_odd_perfect_of_alpha_dichotomy_discharged`, `no_odd_perfect_of_dris_dichotomy_discharged`,
  `no_odd_perfect_alpha_one_of_narrow_band_and_small_discharged`,
  `no_odd_perfect_of_omega_le_four_or_six_ochem_rao`,
  `no_odd_perfect_of_effective_bound_unconditional_or_ochem_rao`).

> **Note d'intégrité (`IMP-08` / `IMP-12`)** : les Réductions 4 (`no_odd_perfect_of_radical_contradiction`)
> et 6 (`no_odd_perfect_of_multicomponent_abc_overlap`) de `Strategy.Reductions` reposent sur
> `LucaPomeranceRadicalStmt` (sens inversé non valide, `IMP-08`) et sur l'hypothèse vacuement
> équivalente à la cible `∀ B, GoalNoOddPerfectBelowStmt B` (`IMP-12`). Elles ne sont donc
> volontairement pas répliquées ici ; toutes les réductions effectives du Bloc 2 n'emploient
> qu'une **unique** borne explicite `GoalNoOddPerfectBelowStmt B` (ou concluent à la finitude).

## Bloc 2 — Assemblage effectif sous `EffectiveABC` / `NTermABC` / `BakerExplicitABC`
- `alpha_ge_five_large_euler_power_small_s_abc_bounds` (`s ^ 4 ≤ p ^ α` à `ε = 1 / 6` et
  `s ^ 2 ≤ p ^ α` à `ε = 1 / 24`) et `alpha_ge_five_large_euler_power_small_s_baker_bound`
  (`s ^ 22 ≤ p ^ α` sous Baker explicite) ;
- `bounded_radical_index_pointwise_explicit_abc_bound` ;
- `lock_a_effective_alpha_one_closure` (unifiant les 5 modes de fermeture du Verrou A) ;
- 3 réductions effectives globales aux 2 verrous résiduels (Verrou B résiduel `p ^ α < s ^ 2` et
  Verrou C résiduel `R < rad(d)`), sous `EffectiveABC`, seuil `K (2 / 11)` et `NTermABC` ;
- `two_residual_locks_effective_bound_of_baker_abc` et
  `odd_perfect_bounded_and_finite_of_baker_abc_and_two_residual_locks` (strictement anti-`IMP-12`).

## Bloc 3 — Finitude globale unifiée et filtre anti-*spoof* de synthèse
- `global_captured_odd_perfect_explicit_bound_of_effective_abc` (borne explicite `n < B` sur les
  4 clauses capturées) ;
- `global_captured_odd_perfect_finite_of_abc` (finitude unifiée sous `EffectiveABC`, `ABC`,
  `NTermABC` et `BakerExplicitABC`) ;
- `descartesSpoof_assembly_status_filter` (vérification 100 % symbolique sur `descartesSpoof`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_as`) -/

private theorem m_pos_as {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_as {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem exists_effective_abc_of_abc_as (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem radical_le_prod_filter_prime_as {M : ℕ} {S : Finset ℕ}
    (hsub : M.primeFactors ⊆ S) :
    radical M ≤ ∏ q ∈ S.filter Nat.Prime, q := by
  unfold radical
  refine Finset.prod_le_prod_of_subset_of_one_le (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  · exact (Finset.mem_filter.mp hq).2.one_le

private theorem le_pow_self_of_prime_pow_lt_as {M B : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
    (h : ∀ q ∈ M.primeFactors, q ^ (2 * M.factorization q) < B) :
    M ≤ B ^ B := by
  have hsub : M.primeFactors ⊆ Finset.range B := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hfq : 1 ≤ M.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hM.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    have hq_le : q ≤ q ^ (2 * M.factorization q) := by
      calc
        q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (2 * M.factorization q) := Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact Finset.mem_range.mpr (lt_of_le_of_lt hq_le (h q hq))
  have hcard : M.primeFactors.card ≤ B := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
    rw [← Nat.support_factorization M]
    exact Nat.prod_factorization_pow_eq_self hM.ne'
  have hprod_le : ∏ q ∈ M.primeFactors, q ^ M.factorization q ≤ ∏ _q ∈ M.primeFactors, B := by
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpow_le : q ^ M.factorization q ≤ q ^ (2 * M.factorization q) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
    exact le_of_lt (lt_of_le_of_lt hpow_le (h q hq))
  calc
    M = ∏ q ∈ M.primeFactors, q ^ M.factorization q := hprod_eq.symm
    _ ≤ ∏ _q ∈ M.primeFactors, B := hprod_le
    _ = B ^ M.primeFactors.card := Finset.prod_const B
    _ ≤ B ^ B := Nat.pow_le_pow_right hB hcard

private theorem n_lt_euler_pow_cube_as {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

/-! ### Bloc 1 — Socle inconditionnel unifié & spécialisations de `Strategy.Reductions` -/

/-- **[Bloc 1 — T1 (Socle inconditionnel unifié)]** :
Regroupe les 14 bornes et obstructions structurelles inconditionnelles établies sur tout nombre
parfait impair `n` muni de sa paramétrisation canonique `P : OddPerfectParams n`. -/
theorem odd_perfect_unconditional_master_summary
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    48885890625 ≤ n ∧
    5 ≤ omega n ∧
    (¬ (3 ∣ n) → 8 ≤ omega n) ∧
    3 * n.minFac < 2 * omega n + 6 ∧
    n < 2 ^ (4 ^ omega n) ∧
    P.p ^ 3 < 3 * n ∧
    19305 ≤ P.m ∧
    15 ≤ P.index ∧
    15 * P.p ^ P.α < 2 * P.m ^ 2 ∧
    7 * radical P.m ≤ P.m ∧
    (radical n) ^ 14 < n ^ 9 ∧
    (radical n) ^ 26 < n ^ 17 ∧
    (P.α = 1 → 22291 ≤ P.index ∧ 4 * n < 5 * P.index ^ 3) ∧
    (5 ≤ P.α → 3 ≤ P.s ∧ ¬ (P.s ∣ P.p + 1) ∧ P.p ^ 2 < P.m ∧ 6125 * (radical n) ^ 2 ≤ n) := by
  have hge_n : 48885890625 ≤ n := by
    by_contra hlt
    exact no_odd_perfect_below_48885890625 n (by omega) hodd hperf
  refine ⟨hge_n,
    sylvester_omega_ge_five n hodd hperf,
    eight_le_omega_of_not_three_dvd n hodd hperf,
    grun_minFac_bound n hodd hperf,
    nielsen_upper_bound n hodd hperf,
    euler_prime_cube_bound_unconditional n hodd hperf P,
    m_ge_19305 n hodd hperf P,
    fifteen_le_index n hodd hperf P,
    fifteen_mul_euler_pow_lt_two_mul_m_sq n hodd hperf P,
    (seven_mul_radical_m_le n hodd hperf P).1,
    klurman_odd_perfect_radical_bound n hodd hperf,
    luca_pomerance_odd_perfect_upper_bound n hodd hperf,
    fun hα1 ↦ ⟨(alpha_one_index_ge_22291 n hodd hperf P hα1).1,
      (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).1⟩,
    fun hα5 ↦ ?_⟩
  have hs3 : 3 ≤ P.s := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndvd, _, _⟩ :=
    alpha_ge_five_s_half_factorization n P hα5
  have hp2_lt : P.p ^ 2 < P.m := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
  have hrad_α5 : 6125 * (radical n) ^ 2 ≤ n :=
    (small_euler_power_parametric_radical_bound n hodd hperf P).2.2.2 hα5
  exact ⟨hs3, hndvd, hp2_lt, hrad_α5⟩

/-- **[Bloc 1 — T2 (Réduction inconditionnelle aux 3 verrous A, B et C)]** :
Branche explicitement `no_odd_perfect_of_alpha_dichotomy canonical_decomposition` et
`no_odd_perfect_alpha_one_of_dris_and_narrow_band acquaah_konyagin_upper_bound alpha_one_dris_window`
pour réduire `OddPerfectTarget` aux trois verrous enrichis par tous leurs invariants inconditionnels. -/
theorem odd_perfect_unconditional_three_locks_reduction
    (hLockA : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.m < P.p → P.s = 1 → P.v < P.u → P.u < 2 * P.v →
      omega P.index = 1 → 13 ^ 16 ≤ P.index → False)
    (hLockB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) → P.p ^ 2 < P.m → False)
    (hLockC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → 2 ≤ omega P.index → 38611 ≤ P.index → False) :
    OddPerfectTarget := by
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt := by
    intro n hodd hperf P hα5
    have hs3 : 3 ≤ P.s := (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hndvd, _, _⟩ :=
      alpha_ge_five_s_half_factorization n P hα5
    have hp2_lt : P.p ^ 2 < P.m := (euler_prime_lt_m_of_alpha_ge_five n hodd hperf P hα5).2.1
    exact hLockB n hodd hperf P hα5 hs3 hndvd hp2_lt
  have hBand : GoalAlphaOneDrisNarrowBandImpossibleStmt := by
    intro n hodd hperf P hα1 hvu hu2v
    have hm_lt : P.m < P.p := (dris_narrow_band_iff_u_lt_two_v n hodd hperf P hα1).mpr hu2v
    have hs1 : P.s = 1 := (dris_narrow_band_characterization n hodd hperf P hα1 hm_lt).1
    have hω1 : omega P.index = 1 :=
      (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.1.mp hm_lt
    have hd13 : 13 ^ 16 ≤ P.index :=
      (dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt).2.2.1
    exact hLockA n hodd hperf P hα1 hm_lt hs1 hvu hu2v hω1 hd13
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt := by
    intro n hodd hperf P hlt
    have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
    rcases hcases with hα1 | hα5
    · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
      have hchar := alpha_one_small_euler_power_characterization n hodd hperf P hα1
      exact hLockC n hodd hperf P hα1 hp_lt (hchar.2.2.2.1.mp hp_lt) (hchar.2.2.2.2.1 hp_lt).1
    · exact hAlpha5 n hodd hperf P hα5
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    no_odd_perfect_alpha_one_of_dris_and_narrow_band acquaah_konyagin_upper_bound
      alpha_one_dris_window hBand hSmall
  exact no_odd_perfect_of_alpha_dichotomy canonical_decomposition hAlpha1 hAlpha5

/-- **[Bloc 1 — T3a]** Spécialisation déchargée de `no_odd_perfect_of_alpha_dichotomy`
(décharge `GoalCanonicalDecompositionStmt`). -/
theorem no_odd_perfect_of_alpha_dichotomy_discharged
    (hAlpha1 : GoalNoOddPerfectAlphaOneStmt)
    (hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt) :
    OddPerfectTarget :=
  no_odd_perfect_of_alpha_dichotomy canonical_decomposition hAlpha1 hAlpha5

/-- **[Bloc 1 — T3b]** Spécialisation déchargée de `no_odd_perfect_of_dris_dichotomy`
(décharge `GoalCanonicalDecompositionStmt` et `GoalEulerPowerNeSquareRootStmt`). -/
theorem no_odd_perfect_of_dris_dichotomy_discharged
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt)
    (hLarge : GoalNoOddPerfectLargeEulerPowerStmt) :
    OddPerfectTarget :=
  no_odd_perfect_of_dris_dichotomy canonical_decomposition euler_power_ne_square_root hSmall hLarge

/-- **[Bloc 1 — T3c]** Spécialisation déchargée de
`no_odd_perfect_alpha_one_of_dris_and_narrow_band` (décharge Acquaah–Konyagin et fenêtre de Dris). -/
theorem no_odd_perfect_alpha_one_of_narrow_band_and_small_discharged
    (hBand : GoalAlphaOneDrisNarrowBandImpossibleStmt)
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt :=
  no_odd_perfect_alpha_one_of_dris_and_narrow_band acquaah_konyagin_upper_bound
    alpha_one_dris_window hBand hSmall

/-- **[Bloc 1 — T3d]** Contraction globale sur `ω(n)` : inconditionnelle pour `ω(n) ≤ 4`
(Sylvester) et sous `OchemRaoLowerBoundStmt` pour `ω(n) ≤ 6` (Nielsen 2003 déchargé). -/
theorem no_odd_perfect_of_omega_le_four_or_six_ochem_rao :
    (GoalGlobalOmegaUpperBoundStmt 4 → OddPerfectTarget) ∧
    (OchemRaoLowerBoundStmt → GoalGlobalOmegaUpperBoundStmt 6 → OddPerfectTarget) := by
  refine ⟨fun hUpper n hodd hperf ↦ ?_, fun hOR hUpper ↦
    no_odd_perfect_of_omega_le_six_of_nielsen_ochem_rao nielsen_upper_bound hOR hUpper⟩
  have h5 : 5 ≤ omega n := sylvester_omega_ge_five n hodd hperf
  have h4 : omega n ≤ 4 := hUpper n hodd hperf
  omega

/-- **[Bloc 1 — T3e]** Élimination par borne effective : inconditionnelle sous `48885890625`
(`no_odd_perfect_below_48885890625`) et sous `10 ^ 1500` avec `OchemRaoLowerBoundStmt`. -/
theorem no_odd_perfect_of_effective_bound_unconditional_or_ochem_rao :
    ((∀ n : ℕ, Odd n → Nat.Perfect n → n < 48885890625) → OddPerfectTarget) ∧
    (OchemRaoLowerBoundStmt → (∀ n : ℕ, Odd n → Nat.Perfect n → n < 10 ^ 1500) →
      OddPerfectTarget) :=
  ⟨fun hBound ↦ no_odd_perfect_of_effective_bound 48885890625 hBound
      no_odd_perfect_below_48885890625,
   fun hOR hBound ↦ no_odd_perfect_of_effective_bound (10 ^ 1500) hBound
      (no_odd_perfect_below_10_pow_1500 hOR)⟩

/-! ### Bloc 2 — Assemblage effectif sous `EffectiveABC` / `NTermABC` / `BakerExplicitABC` -/

/-- **[Bloc 2 — T4]** Bornes *abc* effectives dans le régime `5 ≤ P.α` dès que `P.s` est petit
devant `P.p ^ P.α` :
- pour `P.s ^ 4 ≤ P.p ^ P.α` (`ε = 1 / 6`) : `(128 : ℝ) ^ 20 * p ^ α < K (1 / 6) ^ 240` et, si
  `P.m < P.p ^ P.α`, `(128 : ℝ) ^ 60 * n < K (1 / 6) ^ 720` ;
- pour `P.s ^ 2 ≤ P.p ^ P.α` (`ε = 1 / 24`) : `p ^ α < K (1 / 24) ^ 480` et, si
  `P.m < P.p ^ P.α`, `n < K (1 / 24) ^ 1440`. -/
theorem alpha_ge_five_large_euler_power_small_s_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (P.s ^ 4 ≤ P.p ^ P.α →
      (128 : ℝ) ^ 20 * ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 6) ^ 240 ∧
      (P.m < P.p ^ P.α →
        (128 : ℝ) ^ 60 * (n : ℝ) < K (1 / 6) ^ 720 ∧ (n : ℝ) < K (1 / 6) ^ 720)) ∧
    (P.s ^ 2 ≤ P.p ^ P.α →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 24) ^ 480 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 1440)) := by
  set X : ℝ := ((P.p ^ P.α : ℕ) : ℝ)
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (pow_pos P.hp_prime.pos P.α)
  constructor
  · intro hs4
    have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
    have hpα9 : 128 ^ 5 * X ^ 9 < K (1 / 6) ^ 60 * (P.s : ℝ) ^ 35 :=
      (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
    have hpow4 := pow_lt_pow_left₀ hpα9 (by positivity) (by decide : 4 ≠ 0)
    have hL4 : ((128 : ℝ) ^ 5 * X ^ 9) ^ 4 = ((128 : ℝ) ^ 20 * X) * X ^ 35 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 5 * 4 = 20 by decide,
        show 9 * 4 = 35 + 1 by decide, pow_succ' X 35, ← mul_assoc]
    have hR4 : (K (1 / 6) ^ 60 * (P.s : ℝ) ^ 35) ^ 4 = K (1 / 6) ^ 240 * ((P.s : ℝ) ^ 4) ^ 35 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 60 * 4 = 240 by decide, mul_comm 35 4, pow_mul]
    rw [hL4, hR4] at hpow4
    have hs4_r : (P.s : ℝ) ^ 4 ≤ X := by
      have hcast : ((P.s ^ 4 : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hs4
      rw [Nat.cast_pow P.s 4] at hcast
      exact hcast
    have hs140 : ((P.s : ℝ) ^ 4) ^ 35 ≤ X ^ 35 := pow_le_pow_left₀ (by positivity) hs4_r 35
    have hcomb : ((128 : ℝ) ^ 20 * X) * X ^ 35 < K (1 / 6) ^ 240 * X ^ 35 :=
      lt_of_lt_of_le hpow4 (mul_le_mul_of_nonneg_left hs140 (pow_nonneg hK6_pos.le 240))
    have hmain : (128 : ℝ) ^ 20 * X < K (1 / 6) ^ 240 :=
      lt_of_mul_lt_mul_right hcomb (pow_nonneg hX_pos.le 35)
    refine ⟨hmain, fun hm_lt ↦ ?_⟩
    have hn_r : (n : ℝ) < X ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast n_lt_euler_pow_cube_as P hm_lt
      rw [Nat.cast_pow (P.p ^ P.α) 3] at hcast
      exact hcast
    have hcube := pow_lt_pow_left₀ hmain (by positivity) (by decide : 3 ≠ 0)
    have hL3 : ((128 : ℝ) ^ 20 * X) ^ 3 = (128 : ℝ) ^ 60 * X ^ 3 := by
      rw [mul_pow, ← pow_mul, show 20 * 3 = 60 by decide]
    have hR3 : (K (1 / 6) ^ 240) ^ 3 = K (1 / 6) ^ 720 := by
      rw [← pow_mul, show 240 * 3 = 720 by decide]
    rw [hL3, hR3] at hcube
    have h128n : (128 : ℝ) ^ 60 * (n : ℝ) < K (1 / 6) ^ 720 :=
      lt_trans (mul_lt_mul_of_pos_left hn_r (pow_pos (by norm_num : (0 : ℝ) < 128) 60)) hcube
    have h1_le : (1 : ℝ) ≤ (128 : ℝ) ^ 60 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 128)
    have hn_le : (n : ℝ) ≤ (128 : ℝ) ^ 60 * (n : ℝ) := by
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ (128 : ℝ) ^ 60 * (n : ℝ) := mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg n)
    exact ⟨h128n, lt_of_le_of_lt hn_le h128n⟩
  · intro hs2
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hparam :=
      ((alpha_ge_five_euler_abc_param_bound K hABC n P hα5 (1 / 24) (by norm_num)).2
        (by norm_num)).2
    have hX_eq : X = (P.p : ℝ) ^ (P.α : ℝ) := by
      dsimp only [X]
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hLHS_eq : (P.p : ℝ) ^ (((3 - 9 * (1 / 24 : ℝ)) / 5) * (P.α : ℝ)) = X ^ (21 / 40 : ℝ) := by
      rw [hX_eq, ← Real.rpow_mul hp_rpos.le]
      congr 1
      ring
    have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
    rw [hLHS_eq, h25] at hparam
    have hpow240 := pow_lt_pow_left₀ hparam (by positivity) (by decide : 240 ≠ 0)
    have hL240 : (X ^ (21 / 40 : ℝ)) ^ (240 : ℕ) = X * X ^ 125 := by
      rw [← Real.rpow_natCast (X ^ (21 / 40 : ℝ)) 240, ← Real.rpow_mul hX_pos.le]
      have h126 : (21 / 40 : ℝ) * (240 : ℕ) = (126 : ℕ) := by norm_num
      rw [h126, Real.rpow_natCast, pow_succ']
    have hR240 : (K (1 / 24) ^ 2 * (P.s : ℝ) ^ (25 / 24 : ℝ)) ^ (240 : ℕ) =
        K (1 / 24) ^ 480 * ((P.s : ℝ) ^ 2) ^ 125 := by
      rw [mul_pow, ← pow_mul, show 2 * 240 = 480 by decide,
        ← Real.rpow_natCast ((P.s : ℝ) ^ (25 / 24 : ℝ)) 240,
        ← Real.rpow_mul (Nat.cast_nonneg P.s)]
      have h250 : (25 / 24 : ℝ) * (240 : ℕ) = (250 : ℕ) := by norm_num
      rw [h250, Real.rpow_natCast, show (250 : ℕ) = 2 * 125 by decide, pow_mul]
    rw [hL240, hR240] at hpow240
    have hs2_r : (P.s : ℝ) ^ 2 ≤ X := by
      have hcast : ((P.s ^ 2 : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hs2
      rw [Nat.cast_pow P.s 2] at hcast
      exact hcast
    have hs250 : ((P.s : ℝ) ^ 2) ^ 125 ≤ X ^ 125 := pow_le_pow_left₀ (sq_nonneg _) hs2_r 125
    have hcomb : X * X ^ 125 < K (1 / 24) ^ 480 * X ^ 125 :=
      lt_of_lt_of_le hpow240 (mul_le_mul_of_nonneg_left hs250 (pow_nonneg hK24_pos.le 480))
    have hX_lt : X < K (1 / 24) ^ 480 := lt_of_mul_lt_mul_right hcomb (pow_nonneg hX_pos.le 125)
    refine ⟨hX_lt, fun hm_lt ↦ ?_⟩
    have hn_r : (n : ℝ) < X ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast n_lt_euler_pow_cube_as P hm_lt
      rw [Nat.cast_pow (P.p ^ P.α) 3] at hcast
      exact hcast
    have hcube := pow_lt_pow_left₀ hX_lt hX_pos.le (by decide : 3 ≠ 0)
    rw [← pow_mul, show 480 * 3 = 1440 by decide] at hcube
    exact lt_trans hn_r hcube

/-- **[Bloc 2 — T5]** Version sous `BakerExplicitABCStmt` seul dans le régime `5 ≤ P.α` et
`P.s ^ 22 ≤ P.p ^ P.α` : il existe `C₀ > 0` tel que `P.p ^ P.α < C₀ ^ 110` et, si
`P.m < P.p ^ P.α`, `n < C₀ ^ 330`. -/
theorem alpha_ge_five_large_euler_power_small_s_baker_bound
    (hBaker : BakerExplicitABCStmt) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.s ^ 22 ≤ P.p ^ P.α →
          ((P.p ^ P.α : ℕ) : ℝ) < C₀ ^ 110 ∧
          (P.m < P.p ^ P.α → (n : ℝ) < C₀ ^ 330) := by
  obtain ⟨_, C₀, _, hC₀_pos, hbound⟩ := alpha_ge_five_baker_euler_abc_bounds hBaker
  refine ⟨C₀, hC₀_pos, fun n hodd hperf P hα5 hs22 ↦ ?_⟩
  set X : ℝ := ((P.p ^ P.α : ℕ) : ℝ)
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (pow_pos P.hp_prime.pos P.α)
  have hpα3 : X ^ 3 < C₀ ^ 5 * (P.s : ℝ) ^ 65 := (hbound n hodd hperf P hα5).2.2.2.1
  have hpow22 := pow_lt_pow_left₀ hpα3 (by positivity) (by decide : 22 ≠ 0)
  have hL22 : (X ^ 3) ^ 22 = X * X ^ 65 := by
    rw [← pow_mul, show 3 * 22 = 65 + 1 by decide, pow_succ']
  have hR22 : (C₀ ^ 5 * (P.s : ℝ) ^ 65) ^ 22 = C₀ ^ 110 * ((P.s : ℝ) ^ 22) ^ 65 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 5 * 22 = 110 by decide, mul_comm 65 22, pow_mul]
  rw [hL22, hR22] at hpow22
  have hs22_r : (P.s : ℝ) ^ 22 ≤ X := by
    have hcast : ((P.s ^ 22 : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hs22
    rw [Nat.cast_pow P.s 22] at hcast
    exact hcast
  have hs1430 : ((P.s : ℝ) ^ 22) ^ 65 ≤ X ^ 65 := pow_le_pow_left₀ (by positivity) hs22_r 65
  have hcomb : X * X ^ 65 < C₀ ^ 110 * X ^ 65 :=
    lt_of_lt_of_le hpow22 (mul_le_mul_of_nonneg_left hs1430 (pow_nonneg hC₀_pos.le 110))
  have hX_lt : X < C₀ ^ 110 := lt_of_mul_lt_mul_right hcomb (pow_nonneg hX_pos.le 65)
  refine ⟨hX_lt, fun hm_lt ↦ ?_⟩
  have hn_r : (n : ℝ) < X ^ 3 := by
    have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast n_lt_euler_pow_cube_as P hm_lt
    rw [Nat.cast_pow (P.p ^ P.α) 3] at hcast
    exact hcast
  have hcube := pow_lt_pow_left₀ hX_lt hX_pos.le (by decide : 3 ≠ 0)
  rw [← pow_mul, show 110 * 3 = 330 by decide] at hcube
  exact lt_trans hn_r hcube

/-- **[Bloc 2 — T6]** Borne ponctuelle explicite sous `EffectiveABCConjectureStmt K` lorsque
`radical P.index ≤ R` (tous `α`), exprimée directement en termes de `(B₁, B_p, B₂)`. -/
theorem bounded_radical_index_pointwise_explicit_abc_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hrad : radical P.index ≤ R) :
    n ≤ max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hmax_eq : ((max R 1 : ℕ) : ℝ) = (max R 1 : ℝ) := by rw [Nat.cast_max, Nat.cast_one]
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hcases with hα1 | hα5
  · obtain ⟨q₀, hq₀, hp_dvd, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    obtain ⟨hm₀_pos, _, _, hm₀_pf, _, _, hm₀_fact, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hm₀_le : nonGeneratorPart P q₀ ≤ B₁ ^ B₁ := by
      refine le_pow_self_of_prime_pow_lt_as hm₀_pos hB₁_pos fun q hq ↦ ?_
      have hq_er : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hq
      rcases Finset.mem_erase.mp hq_er with ⟨hq_ne, hq_m⟩
      rw [hm₀_fact q hq]
      have hndvd : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := fun hd ↦ hq_ne (huniq q hq_m hd)
      have hcomp :=
        ((per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq_m).2.2.2 hndvd).2.1
      have hrad_r : (radical P.index : ℝ) ≤ (max R 1 : ℝ) := by
        rw [← hmax_eq]
        exact_mod_cast le_trans hrad (le_max_left R 1)
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₁ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₁
      exact Nat.cast_lt.mp hlt
    have hn_lt : n < 10 * (nonGeneratorPart P q₀) ^ 12 :=
      (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀
        hp_dvd).2.2.2.2.2.2.2.1
    have hn_le : n ≤ 10 * (B₁ ^ B₁) ^ 12 :=
      le_of_lt (lt_of_lt_of_le hn_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hm₀_le 12)))
    exact le_trans hn_le (le_max_left _ _)
  · have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
    have hs_dvd_rad : P.s ∣ radical P.index :=
      (alpha_ge_five_s_arith_structure n hodd hperf P hα5).2.2.2.2.2.2.2.2.2.2.1
    have hs_le_R : (P.s : ℝ) ≤ (max R 1 : ℝ) := by
      have hrad_pos : 0 < radical P.index := (radical_dvd_self (index_pos_as P).ne').2
      rw [← hmax_eq]
      exact_mod_cast le_trans (Nat.le_of_dvd hrad_pos hs_dvd_rad) (le_trans hrad (le_max_left R 1))
    have hpα_le_lhs : ((P.p ^ P.α : ℕ) : ℝ) ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by
      have hpow_nat : P.p ^ P.α ≤ (P.p ^ P.α) ^ 9 := by
        calc
          P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
          _ ≤ (P.p ^ P.α) ^ 9 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
      have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by exact_mod_cast hpow_nat
      have h128 : (1 : ℝ) ≤ (128 : ℝ) ^ 5 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 128)
      calc
        ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ (128 : ℝ) ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
            mul_le_mul h128 h1 (Nat.cast_nonneg _) (by positivity)
    have hpα_lt : P.p ^ P.α < B_p := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hpα_le_lhs
      (lt_of_lt_of_le hpα9 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_R 35) (pow_nonneg hK_pos.le 60)))) hBp)
    have hp_le : P.p ≤ B_p := by
      have hp_le_pow : P.p ≤ P.p ^ P.α := by
        calc
          P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
      exact le_trans hp_le_pow (le_of_lt hpα_lt)
    have hm_le : P.m ≤ B₂ ^ B₂ := by
      refine le_pow_self_of_prime_pow_lt_as (m_pos_as P) hB₂_pos fun q hq ↦ ?_
      have hcomp := (per_component_abc_radical_index_bounds K hABC n hodd hperf P q hq).2.2.1
      have hprod_le : ((P.p * radical P.index : ℕ) : ℝ) ≤ ((B_p * max R 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul hp_le (le_trans hrad (le_max_left R 1))
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le 7
      have hlt : ((q ^ (2 * P.m.factorization q) : ℕ) : ℝ) < (B₂ : ℝ) := by
        rw [Nat.cast_pow]
        exact lt_trans (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 6)))
          hB₂
      exact Nat.cast_lt.mp hlt
    have hn_le : n ≤ B_p * (B₂ ^ B₂) ^ 2 := by
      rw [P.hn_eq]
      exact Nat.mul_le_mul (le_of_lt hpα_lt) (Nat.pow_le_pow_left hm_le 2)
    exact le_trans hn_le (le_max_right _ _)

/-- **[Bloc 2 — T7 (Fermeture unifiée du Verrou A `α = 1`)]** :
Unifie les 5 modes de fermeture du Verrou A en combinant `GoalNoOddPerfectSmallEulerPowerStmt` avec
au choix : (1) *abc* effectif + `GoalNoOddPerfectBelowStmt B`, (2) seuil inconditionnel
`K (2 / 11) ≤ 28561`, (3) Ochem–Rao + seuil *abc* ou Baker, (4) `NTermABC` + borne `B`, ou
(5) Baker explicite + borne `B`. -/
theorem lock_a_effective_alpha_one_closure
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt)
    (hMode :
      (∃ (K : ℝ → ℝ) (B : ℕ), EffectiveABCConjectureStmt K ∧
        K (2 / 11) ^ 12 ≤ (B : ℝ) ∧ GoalNoOddPerfectBelowStmt B) ∨
      (∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K ∧ K (2 / 11) ≤ 28561) ∨
      (OchemRaoLowerBoundStmt ∧
        ((∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125) ∨
          (∃ C : ℝ, 0 < C ∧ C ≤ (10 : ℝ) ^ 23 ∧
            ∀ ε : ℝ, 0 < ε →
              ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
                (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) *
                  (radical (a * b * c) : ℝ) ^ (1 + ε)))) ∨
      (∃ (K : ℕ → ℝ → ℝ) (B : ℕ), NTermABCConjectureStmt K ∧
        (K 3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K 4 (1 / 22) ^ 96 ≤ (B : ℝ)) ∧
        GoalNoOddPerfectBelowStmt B) ∨
      (∃ (C : ℝ) (B : ℕ), 0 < C ∧
        (∀ ε : ℝ, 0 < ε →
          ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
            (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) *
              (radical (a * b * c) : ℝ) ^ (1 + ε)) ∧
        (10 : ℝ) ^ 252 * (max C 1) ^ 54 ≤ (B : ℝ) ∧ GoalNoOddPerfectBelowStmt B)) :
    GoalNoOddPerfectAlphaOneStmt := by
  rcases hMode with ⟨K, B, hABC, hB, hBelow⟩ | ⟨K, hABC, hK⟩ | ⟨hOR, hCond⟩ |
      ⟨K, B, hNT, hB, hBelow⟩ | ⟨C, B, hC, hBaker, hB, hBelow⟩
  · exact no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC B hB hBelow hSmall
  · exact no_odd_perfect_alpha_one_of_dris_and_narrow_band acquaah_konyagin_upper_bound
      alpha_one_dris_window (dris_narrow_band_impossible_of_abc_threshold K hABC hK) hSmall
  · exact no_odd_perfect_alpha_one_of_dris_and_narrow_band acquaah_konyagin_upper_bound
      alpha_one_dris_window
      (dris_narrow_band_impossible_of_ochem_rao_and_abc_or_baker hOR hCond) hSmall
  · exact no_odd_perfect_alpha_one_of_nterm_abc_and_below K hNT B hB hBelow hSmall
  · exact no_odd_perfect_alpha_one_of_baker_abc_and_below C hC hBaker B hB hBelow hSmall

private theorem close_locks_bc_effective_abc_as (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_B : K (1 / 24) ^ 1440 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p ^ P.α < P.s ^ 2 → R < radical P.index → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → False) :
    GoalNoOddPerfectSmallEulerPowerStmt ∧ GoalNoOddPerfectAlphaGeFiveStmt := by
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt := by
    intro n hodd hperf P hlt
    by_cases hrad : radical P.index ≤ R
    · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact hBelow n (lt_of_le_of_lt hn_le hB_C) hodd hperf
    · exact hResC n hodd hperf P hlt (Nat.lt_of_not_ge hrad)
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt := by
    intro n hodd hperf P hα5
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
    · exact hSmall n hodd hperf P hlt
    · by_cases hrad : radical P.index ≤ R
      · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
          hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
        exact hBelow n (lt_of_le_of_lt hn_le hB_C) hodd hperf
      · by_cases hs2 : P.s ^ 2 ≤ P.p ^ P.α
        · have hn_lt : (n : ℝ) < K (1 / 24) ^ 1440 :=
            ((alpha_ge_five_large_euler_power_small_s_abc_bounds K hABC n hodd hperf P hα5).2
              hs2).2 hm_lt
          exact hBelow n (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_B)) hodd hperf
        · exact hResB n hodd hperf P hα5 hm_lt (Nat.lt_of_not_ge hs2) (Nat.lt_of_not_ge hrad)
  exact ⟨hSmall, hAlpha5⟩

/-- **[Bloc 2 — T8a (Réduction effective globale aux 2 verrous résiduels sous `EffectiveABC`)]** :
Sous `EffectiveABCConjectureStmt K` et une **unique** borne finie `GoalNoOddPerfectBelowStmt B`,
l'élimination des seuls deux verrous résiduels (`5 ≤ α ∧ m < p ^ α ∧ p ^ α < s ^ 2 ∧ R < rad(d)`
et `p ^ α < m ∧ R < rad(d)`) entraîne `OddPerfectTarget`. -/
theorem no_odd_perfect_of_effective_abc_and_two_residual_locks (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_B : K (1 / 24) ^ 1440 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p ^ P.α < P.s ^ 2 → R < radical P.index → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_effective_abc_as K hABC R B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_B hB_C hBelow hResB hResC
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall (Or.inl ⟨K, B, hABC, hB_A, hBelow⟩)
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T8b (Variante sans `hB_A` par seuil sur `K (2 / 11)`)]** :
Ferme le Verrou A directement via `K (2 / 11) ≤ 28561` ou `OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ 10 ^ 125`,
et réduit `OddPerfectTarget` aux deux mêmes verrous résiduels. -/
theorem no_odd_perfect_of_effective_abc_threshold_and_two_residual_locks (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hLockA_thresh : K (2 / 11) ≤ 28561 ∨ (OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125))
    (hB_B : K (1 / 24) ^ 1440 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p ^ P.α < P.s ^ 2 → R < radical P.index → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_effective_abc_as K hABC R B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_B hB_C hBelow hResB hResC
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt := by
    rcases hLockA_thresh with h28561 | ⟨hOR, h125⟩
    · exact lock_a_effective_alpha_one_closure hSmall (Or.inr (Or.inl ⟨K, hABC, h28561⟩))
    · exact lock_a_effective_alpha_one_closure hSmall
        (Or.inr (Or.inr (Or.inl ⟨hOR, Or.inl ⟨K, hABC, h125⟩⟩)))
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T8c (Réduction effective globale aux 2 verrous résiduels sous `NTermABC`)]** :
Spécialise `NTermABCConjectureStmt K` à `k = 3` (et optionnellement `k = 4` pour le Verrou A)
pour réduire `OddPerfectTarget` aux deux verrous résiduels sous une unique borne `B`. -/
theorem no_odd_perfect_of_nterm_abc_and_two_residual_locks (K : ℕ → ℝ → ℝ)
    (hNT : NTermABCConjectureStmt K) (R B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K 4 (1 / 22) ^ 96 ≤ (B : ℝ))
    (hB_B : K 3 (1 / 24) ^ 1440 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p ^ P.α < P.s ^ 2 → R < radical P.index → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget := by
  have hEff : EffectiveABCConjectureStmt (K 3) := effective_abc_of_nterm_abc K hNT
  obtain ⟨hSmall, hAlpha5⟩ := close_locks_bc_effective_abc_as (K 3) hEff R B₁ B_p B₂ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hB_B hB_C hBelow hResB hResC
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨K, B, hNT, hB_A, hBelow⟩))))
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T9a (Borne effective sous `BakerExplicitABCStmt` hors 2 verrous résiduels)]** :
Sous `BakerExplicitABCStmt`, pour tout `R : ℕ`, il existe `B : ℕ` tel que tout nombre parfait
impair échappant aux deux verrous résiduels (avec `P.p ^ P.α < P.s ^ 22` dans le Verrou B) vérifie
`n < B`. -/
theorem two_residual_locks_effective_bound_of_baker_abc
    (hBaker : BakerExplicitABCStmt) (R : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ¬ (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.p ^ P.α < P.s ^ 22 ∧ R < radical P.index) →
      ¬ (P.p ^ P.α < P.m ∧ R < radical P.index) →
      n < B := by
  obtain ⟨C, hC_pos, hBaker_all⟩ := hBaker
  obtain ⟨B_A, hB_A⟩ := exists_nat_gt ((10 : ℝ) ^ 252 * (max C 1) ^ 54)
  obtain ⟨C₀, _, hB_baker⟩ :=
    alpha_ge_five_large_euler_power_small_s_baker_bound ⟨C, hC_pos, hBaker_all⟩
  obtain ⟨B_B, hB_B⟩ := exists_nat_gt (C₀ ^ 330)
  obtain ⟨B_C, hB_C⟩ :=
    (bounded_radical_index_odd_perfect_finite_of_baker_abc ⟨C, hC_pos, hBaker_all⟩ R ∅).1
  refine ⟨max (max B_A B_B) B_C, fun n hodd hperf P hNotB hNotC ↦ ?_⟩
  by_cases hrad : radical P.index ≤ R
  · exact lt_of_lt_of_le (hB_C n hodd hperf P hrad) (le_max_right _ _)
  · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
    · exact absurd ⟨hlt, hR_lt⟩ hNotC
    · have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hcases with hα1 | hα5
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, _, hn_lt⟩ :=
          dris_narrow_band_baker_abc_bounds C hC_pos hBaker_all n hodd hperf P hα1 hm_lt_p
        exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_A))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · by_cases hs22 : P.s ^ 22 ≤ P.p ^ P.α
        · have hn_lt : (n : ℝ) < C₀ ^ 330 := (hB_baker n hodd hperf P hα5 hs22).2 hm_lt
          exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_B))
            (le_trans (le_max_right _ _) (le_max_left _ _))
        · exact absurd ⟨hα5, hm_lt, Nat.lt_of_not_ge hs22, hR_lt⟩ hNotB

/-- **[Bloc 2 — T9b (Majoration globale et finitude sous Baker + 2 verrous résiduels)]** :
Sous `BakerExplicitABCStmt`, la fermeture des deux verrous résiduels entraîne une majoration
uniforme `∃ B, ∀ n, Odd n → Nat.Perfect n → n < B` et la finitude de l'ensemble de tous les
nombres parfaits impairs (strictement anti-`IMP-12`). -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_two_residual_locks
    (hBaker : BakerExplicitABCStmt) (R : ℕ)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → P.p ^ P.α < P.s ^ 22 → R < radical P.index → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨B, hB⟩ := two_residual_locks_effective_bound_of_baker_abc hBaker R
  have hAll : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
    intro n hodd hperf
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    exact hB n hodd hperf P
      (fun ⟨h1, h2, h3, h4⟩ ↦ hResB n hodd hperf P h1 h2 h3 h4)
      (fun ⟨h1, h2⟩ ↦ hResC n hodd hperf P h1 h2)
  exact ⟨⟨B, hAll⟩, (Set.finite_lt_nat B).subset fun n ⟨hodd, hperf⟩ ↦ hAll n hodd hperf⟩

/-! ### Bloc 3 — Finitude globale unifiée & filtre anti-*spoof* de synthèse -/

/-- **[Bloc 3 — T10 (Borne explicite sur les 4 clauses capturées sous `EffectiveABC`)]** :
Fournit une majoration explicite `n < B` sur toute solution appartenant à l'une des 4 clauses
capturées : bande étroite (`P.m < P.p`), radical d'indice borné (`radical P.index ≤ R`), support
d'indice fixé (`P.index.primeFactors ⊆ S`), ou grand exposant d'Euler à petit `P.s`
(`5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α`). -/
theorem global_captured_odd_perfect_explicit_bound_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (R : ℕ) (S : Finset ℕ)
    (B₁ B_p B₂ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max (max R (∏ q ∈ S.filter Nat.Prime, q)) 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max (max R (∏ q ∈ S.filter Nat.Prime, q)) 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 *
      ((B_p * max (max R (∏ q ∈ S.filter Nat.Prime, q)) 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_B : K (1 / 6) ^ 720 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hcap : P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
      (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α)) :
    n < B := by
  set R₀ : ℕ := max R (∏ q ∈ S.filter Nat.Prime, q)
  have hR₀_cast : (R₀ : ℝ) = max (R : ℝ) (∏ q ∈ S.filter Nat.Prime, (q : ℝ)) := by
    dsimp only [R₀]
    rw [Nat.cast_max, Nat.cast_prod]
  have hB₁' : K (1 / 6) ^ 6 * (max R₀ 1 : ℝ) ^ 7 < (B₁ : ℝ) := by
    rw [hR₀_cast]
    exact hB₁
  have hBp' : K (1 / 6) ^ 60 * (max R₀ 1 : ℝ) ^ 35 < (B_p : ℝ) := by
    rw [hR₀_cast]
    exact hBp
  rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hs4⟩
  · have hα1 : P.α = 1 := (small_m_forces_alpha_one_and_s_eq_one n hodd hperf P hm_lt).1
    obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
      dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
    exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
  · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R₀ B₁ B_p B₂
      hB₁_pos hB₁' hBp' hB₂_pos hB₂ n hodd hperf P (le_trans hrad (le_max_left _ _))
    exact lt_of_le_of_lt hn_le hB_C
  · have hrad' : radical P.index ≤ R₀ :=
      le_trans (radical_le_prod_filter_prime_as hsub) (le_max_right _ _)
    have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R₀ B₁ B_p B₂
      hB₁_pos hB₁' hBp' hB₂_pos hB₂ n hodd hperf P hrad'
    exact lt_of_le_of_lt hn_le hB_C
  · have hn_lt : (n : ℝ) < K (1 / 6) ^ 720 :=
      (((alpha_ge_five_large_euler_power_small_s_abc_bounds K hABC n hodd hperf P hα5).1
        hs4).2 hm_lt).2
    exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_B)

/-- **[Bloc 3 — T11 (Finitude globale unifiée sous les 4 variantes de *abc*)]** :
Pour tout `R : ℕ` et tout `S : Finset ℕ`, l'union des 4 clauses capturées est finie sous
`EffectiveABC` (`s ^ 4` et `s ^ 2`), `ABC` (`s ^ 4` et `s ^ 2`), `NTermABC` (`s ^ 4` et `s ^ 2`)
et `BakerExplicitABC` (`s ^ 22`). -/
theorem global_captured_odd_perfect_finite_of_abc (R : ℕ) (S : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 2 ≤ P.p ^ P.α)}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 2 ≤ P.p ^ P.α)}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 2 ≤ P.p ^ P.α)}.Finite) ∧
    (BakerExplicitABCStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 22 ≤ P.p ^ P.α)}.Finite) := by
  set R₀ : ℕ := max R (∏ q ∈ S.filter Nat.Prime, q)
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 4 ≤ P.p ^ P.α)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
          (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 2 ≤ P.p ^ P.α)}.Finite := by
    intro K hABC
    obtain ⟨B_A, hB_A⟩ := exists_nat_gt (K (2 / 11) ^ 12)
    obtain ⟨B_B, hB_B⟩ := exists_nat_gt (K (1 / 24) ^ 1440)
    obtain ⟨B_C, hB_C⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R₀
    have hfin2 :
        {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S ∨
            (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ P.s ^ 2 ≤ P.p ^ P.α)}.Finite := by
      refine (Set.finite_lt_nat (max (max B_A B_B) B_C)).subset ?_
      rintro n ⟨hodd, hperf, P, hcap⟩
      rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hs2⟩
      · have hα1 : P.α = 1 := (small_m_forces_alpha_one_and_s_eq_one n hodd hperf P hm_lt).1
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
        exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_A))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact lt_of_lt_of_le (hB_C n hodd hperf P (le_trans hrad (le_max_left _ _)))
          (le_max_right _ _)
      · exact lt_of_lt_of_le
          (hB_C n hodd hperf P (le_trans (radical_le_prod_filter_prime_as hsub) (le_max_right _ _)))
          (le_max_right _ _)
      · have hn_lt : (n : ℝ) < K (1 / 24) ^ 1440 :=
          ((alpha_ge_five_large_euler_power_small_s_abc_bounds K hABC n hodd hperf P hα5).2
            hs2).2 hm_lt
        exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_B))
          (le_trans (le_max_right _ _) (le_max_left _ _))
    refine ⟨hfin2.subset ?_, hfin2⟩
    rintro n ⟨hodd, hperf, P, hcap⟩
    refine ⟨hodd, hperf, P, ?_⟩
    rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hs4⟩
    · exact Or.inl hm_lt
    · exact Or.inr (Or.inl hrad)
    · exact Or.inr (Or.inr (Or.inl hsub))
    · exact Or.inr (Or.inr (Or.inr ⟨hα5, hm_lt,
        le_trans (Nat.pow_le_pow_right P.hs_pos (by decide : 2 ≤ 4)) hs4⟩))
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as hABC
    exact heff K hEff
  · obtain ⟨C, hC_pos, hBaker_all⟩ := hBaker
    obtain ⟨B_A, hB_A⟩ := exists_nat_gt ((10 : ℝ) ^ 252 * (max C 1) ^ 54)
    obtain ⟨C₀, _, hB_baker⟩ :=
      alpha_ge_five_large_euler_power_small_s_baker_bound ⟨C, hC_pos, hBaker_all⟩
    obtain ⟨B_B, hB_B⟩ := exists_nat_gt (C₀ ^ 330)
    obtain ⟨B_C, hB_C⟩ :=
      (bounded_radical_index_odd_perfect_finite_of_baker_abc ⟨C, hC_pos, hBaker_all⟩ R₀ ∅).1
    refine (Set.finite_lt_nat (max (max B_A B_B) B_C)).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hs22⟩
    · have hα1 : P.α = 1 := (small_m_forces_alpha_one_and_s_eq_one n hodd hperf P hm_lt).1
      obtain ⟨_, _, _, _, _, _, _, hn_lt⟩ :=
        dris_narrow_band_baker_abc_bounds C hC_pos hBaker_all n hodd hperf P hα1 hm_lt
      exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_A))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact lt_of_lt_of_le (hB_C n hodd hperf P (le_trans hrad (le_max_left _ _)))
        (le_max_right _ _)
    · exact lt_of_lt_of_le
        (hB_C n hodd hperf P (le_trans (radical_le_prod_filter_prime_as hsub) (le_max_right _ _)))
        (le_max_right _ _)
    · have hn_lt : (n : ℝ) < C₀ ^ 330 := (hB_baker n hodd hperf P hα5 hs22).2 hm_lt
      exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_B))
        (le_trans (le_max_right _ _) (le_max_left _ _))

/-- **[Bloc 3 — T12 (Filtre anti-*spoof* de synthèse, 100 % symbolique)]** :
Certifie sur le *spoof* de Descartes (`N = 198585576189 = 22021 * 3003 ^ 2`, produit formel
`F = 3003 * 22021`, `s_formel = 91`, `u_formel = 3`, `v_formel = 11`, `d_formel = 819`) la
séparation exacte entre les invariants satisfaits par le *spoof* et les obstacles structurels qu'il
viole (primalité de `22021`, perfection de `N`, chute du vrai radical, Acquaah–Konyagin, Brauer,
Klurman, Luca–Pomerance, bande étroite de Dris modulo `16`, `ω(819) = 3`, `819 < 13 ^ 16` et
`N < 10 ^ 53`). -/
theorem descartesSpoof_assembly_status_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧ radical N = 3480477 ∧ radical N < F) ∧
    (48885890625 ≤ N ∧ 15 ≤ 819 ∧ 15 * 22021 < 2 * 3003 ^ 2) ∧
    (3 * N < 22021 ^ 3 ∧ 3003 < 19305 ∧ ¬ (7 * radical 3003 ≤ 3003) ∧
      819 < 22291 ∧ 5 * 819 ^ 3 < 4 * N) ∧
    (2 ^ 14 * N ^ 9 < F ^ 14 ∧ 2 ^ 26 * N ^ 17 < F ^ 26) ∧
    (3003 < 22021 ∧ (91 : ℕ) ≠ 1 ∧ 3 < 11 ∧ omega 819 = 3 ∧
      819 < 13 ^ 16 ∧ 22021 % 16 = 5 ∧ N < 10 ^ 53) := by
  intro N F
  have hN_fac : N = 22021 * 3003 ^ 2 := descartesSpoof_narrow_band_tight_filter.2.2.2.2.1
  have h3N_lt : 3 * N < 22021 ^ 3 := by
    rw [hN_fac]
    have hsq : 3 * 3003 ^ 2 < 22021 ^ 2 := by norm_num
    calc
      3 * (22021 * 3003 ^ 2) = 22021 * (3 * 3003 ^ 2) := by ring
      _ < 22021 * 22021 ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
      _ = 22021 ^ 3 := by ring
  have hrad3003 : radical 3003 = 3003 := by
    have h3003 : (3003 : ℕ) = 3 * 7 * 11 * 13 := by decide
    have h3 : Nat.Prime 3 := Nat.prime_three
    have h7 : Nat.Prime 7 := by norm_num
    have h11 : Nat.Prime 11 := by norm_num
    have h13 : Nat.Prime 13 := by norm_num
    unfold radical
    rw [h3003, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      h3.primeFactors, h7.primeFactors, h11.primeFactors, h13.primeFactors]
    decide
  have hnot_brauer : ¬ (7 * radical 3003 ≤ 3003) := by
    rw [hrad3003]
    omega
  have h5d3_lt : 5 * 819 ^ 3 < 4 * N := by
    rw [hN_fac]
    have h1 : 5 * 819 < 4 * 22021 := by decide
    have h2 : 819 ^ 2 < 3003 ^ 2 := Nat.pow_lt_pow_left (by decide : 819 < 3003) (by decide)
    calc
      5 * 819 ^ 3 = (5 * 819) * 819 ^ 2 := by ring
      _ < (4 * 22021) * 3003 ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 4 * (22021 * 3003 ^ 2) := by ring
  have h819_lt : 819 < 13 ^ 16 :=
    lt_of_lt_of_le (by norm_num : 819 < 13 ^ 3)
      (Nat.pow_le_pow_right (by decide : 0 < 13) (by decide : 3 ≤ 16))
  exact ⟨⟨descartesSpoof_small_euler_power_filter.1,
      descartesSpoof_true_radical_eq_and_not_perfect.2,
      descartesSpoof_true_radical_eq_and_not_perfect.1,
      descartesSpoof_true_radical_lt_formal⟩,
    ⟨descartesSpoof_grun_and_brauer_filter.2.2.2.1, by decide, by norm_num⟩,
    ⟨h3N_lt, descartesSpoof_grun_and_brauer_filter.2.2.1.2.1, hnot_brauer,
      descartesSpoof_grun_and_brauer_filter.2.2.1.2.2, h5d3_lt⟩,
    descartesSpoof_formal_violates_klurman_and_luca_pomerance,
    ⟨by decide, by decide, by decide, descartesSpoof_small_euler_power_filter.2.2.1,
      h819_lt, descartesSpoof_narrow_band_tight_filter.2.1,
      descartesSpoof_narrow_band_tight_filter.2.2.2.2.2.1⟩⟩

end Strategy.Proofs
