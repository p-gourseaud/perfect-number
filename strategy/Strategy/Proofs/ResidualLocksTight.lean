module

public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.Proofs.Silverman
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.SmallEulerPowerBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Hiérarchie complète des conjectures *abc* et resserrement des verrous résiduels B et C (`R7`)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`, zéro `native_decide`) :

## Bloc 0 — Auxiliaires privés (`_rlt`)
- Positivité/parité (`m_pos_rlt`, `index_pos_rlt`, `hp5_rlt`, `odd_of_dvd_odd_rlt`,
  `n_lt_euler_pow_cube_rlt`), sommes géométriques modulo `4` et `8` (`sum_pow_mod_four_rlt`,
  `sigma_even_prime_pow_mod_four_rlt`, `sum_sq_pow_mod_eight_rlt`), factorisation de `σ 1 (q ^ (a * b - 1))`
  (`sigma_prime_pow_mul_split_rlt`, `prime_of_sigma_prime_pow_prime_rlt`) et raffinement radical
  d'Euler (`euler_triplet_refined_radical_rlt`).

## Bloc 1 — Hiérarchie des conjectures *abc* et retombées Silverman
- `@[expose] noncomputable def effectiveABCConstOfBaker` ;
- `baker_explicit_abc_imp_effective_abc` ;
- `abc_hierarchy_and_silverman_corollaries`.

## Bloc 2 — Resserrement drastique du Verrou B résiduel (`5 ≤ P.α`)
- `alpha_ge_five_half_factorization_mod_four_and_bounds` ;
- `alpha_ge_five_euler_abc_continuous_s_family` ;
- `alpha_ge_five_universal_v_and_excess_abc_bounds` ;
- `alpha_ge_five_half_equations_abc_bounds` ;
- `alpha_ge_five_half_bounded_sB_and_sA_finite_of_abc`.

## Bloc 3 — Verrou C (`α = 1`, cofacteur `g`), réductions renforcées & filtre anti-*spoof*
- `@[expose] def eulerGeneratorCofactor` ;
- `alpha_one_euler_generator_cofactor_structure` ;
- `alpha_one_generator_cofactor_abc_bounds` ;
- `alpha_one_bounded_cofactor_generator_tuple_finite_of_abc` ;
- `no_odd_perfect_of_effective_abc_and_tight_residual_locks` ;
- `two_tight_residual_locks_bound_and_finite_of_baker_abc` ;
- `global_tight_captured_odd_perfect_finite_of_abc` ;
- `descartesSpoof_residual_locks_tight_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_rlt`) -/

/-- Spécialisation déchargée de `no_odd_perfect_of_alpha_dichotomy`
(décharge `GoalCanonicalDecompositionStmt`). -/
theorem no_odd_perfect_of_alpha_dichotomy_discharged
    (hAlpha1 : GoalNoOddPerfectAlphaOneStmt)
    (hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt) :
    OddPerfectTarget :=
  no_odd_perfect_of_alpha_dichotomy canonical_decomposition hAlpha1 hAlpha5

/-- Fermeture unifiée du Verrou A (`α = 1`) en combinant `GoalNoOddPerfectSmallEulerPowerStmt` avec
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

private theorem m_pos_rlt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_rlt {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem hp5_rlt {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have h2 := P.hp_prime.two_le
  have h4 := P.hp4
  omega

private theorem odd_of_dvd_odd_rlt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem n_lt_euler_pow_cube_rlt {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

private theorem sigma_one_prime_pow_even_eq_one_add_mul_sum_rlt {q : ℕ} (hq : q.Prime) (e : ℕ) :
    σ 1 (q ^ (2 * e)) = 1 + q * (q + 1) * ∑ j ∈ Finset.range e, (q ^ 2) ^ j := by
  rw [sigma_one_prime_pow hq]
  induction e with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, add_zero,
      Finset.range_one, Finset.sum_singleton, pow_zero]
  | succ e ih =>
    have hsplit : 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : q ^ (2 * e + 1) = q * (q ^ 2) ^ e := by
      rw [← pow_mul, pow_succ']
    have h2 : q ^ (2 * e + 1 + 1) = q ^ 2 * (q ^ 2) ^ e := by
      rw [← pow_mul, pow_succ', pow_succ', sq, mul_assoc]
    rw [h1, h2]
    ring

private theorem sum_pow_mod_four_rlt {p : ℕ} (hp4 : p % 4 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, p ^ i) % 4 = k % 4 := by
  have hpow : ∀ i : ℕ, p ^ i % 4 = 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp4]
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow k]
    omega

private theorem sigma_even_prime_pow_mod_four_rlt {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q % 4 = 1 → σ 1 (q ^ (2 * e)) % 4 = (2 * e + 1) % 4) ∧
    (q % 4 = 3 → σ 1 (q ^ (2 * e)) % 4 = 1) := by
  constructor
  · intro hq1
    rw [sigma_one_prime_pow hq]
    exact sum_pow_mod_four_rlt hq1 (2 * e + 1)
  · intro hq3
    rw [sigma_one_prime_pow_even_eq_one_add_mul_sum_rlt hq e]
    obtain ⟨t, ht⟩ : 4 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hid :
        1 + q * (q + 1) * ∑ j ∈ Finset.range e, (q ^ 2) ^ j =
          1 + 4 * (q * t * ∑ j ∈ Finset.range e, (q ^ 2) ^ j) := by
      rw [ht]
      ring
    rw [hid, Nat.add_mul_mod_self_left]

private theorem sigma_prime_pow_mul_split_rlt {q : ℕ} (hq : q.Prime) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    σ 1 (q ^ (a * b - 1)) =
      (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) := by
  have hsum : ∀ k : ℕ,
      ∑ i ∈ Finset.range (a * k), q ^ i =
        (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range k, (q ^ a) ^ j) := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_add, ← pow_mul, mul_comm]
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsub : a * b - 1 + 1 = a * b := Nat.sub_add_cancel hab
  rw [sigma_one_prime_pow hq, hsub]
  exact hsum b

private theorem prime_of_sigma_prime_pow_prime_rlt {q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hp : (σ 1 (q ^ (2 * e))).Prime) : (2 * e + 1).Prime := by
  by_contra hnot
  obtain ⟨a, ha_dvd, ha2, ha_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ 2 * e + 1) hnot
  obtain ⟨b, hab_eq⟩ := ha_dvd
  have hb2 : 2 ≤ b := by
    by_contra hlt2
    have hb_le1 : b ≤ 1 := by omega
    have hmul : a * b ≤ a * 1 := Nat.mul_le_mul_left a hb_le1
    omega
  have hfac : σ 1 (q ^ (2 * e)) =
      (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) := by
    have hsub : a * b - 1 = 2 * e := by omega
    rw [← hsub]
    exact sigma_prime_pow_mul_split_rlt hq (by omega) (by omega)
  have hf1_ge : 2 ≤ ∑ i ∈ Finset.range a, q ^ i := by
    have h2 : ∑ i ∈ Finset.range 2, q ^ i ≤ ∑ i ∈ Finset.range a, q ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono ha2)
    have hval : ∑ i ∈ Finset.range 2, q ^ i = 1 + q := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have hq2 := hq.two_le
    omega
  have hf2_ge : 2 ≤ ∑ j ∈ Finset.range b, (q ^ a) ^ j := by
    have h2 : ∑ j ∈ Finset.range 2, (q ^ a) ^ j ≤ ∑ j ∈ Finset.range b, (q ^ a) ^ j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hb2)
    have hval : ∑ j ∈ Finset.range 2, (q ^ a) ^ j = 1 + q ^ a := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have hqa : 1 ≤ q ^ a := pow_pos hq.pos a
    omega
  rcases hp.eq_one_or_self_of_dvd (∑ i ∈ Finset.range a, q ^ i) ⟨_, hfac⟩ with h1 | hself
  · omega
  · have hpos : 0 < ∑ i ∈ Finset.range a, q ^ i := by omega
    have hmul_eq : (∑ i ∈ Finset.range a, q ^ i) * (∑ j ∈ Finset.range b, (q ^ a) ^ j) =
        (∑ i ∈ Finset.range a, q ^ i) * 1 := by
      rw [mul_one, ← hfac, hself]
    have hb1 : ∑ j ∈ Finset.range b, (q ^ a) ^ j = 1 := Nat.mul_left_cancel hpos hmul_eq
    omega

private theorem sum_sq_pow_mod_eight_rlt {q : ℕ} (hq : Odd q) (e : ℕ) :
    (∑ j ∈ Finset.range e, (q ^ 2) ^ j) % 8 = e % 8 := by
  have hq2_mod8 : q ^ 2 % 8 = 1 := by
    have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
      have := Nat.odd_iff.mp hq
      omega
    rw [sq, Nat.mul_mod]
    rcases hq8 with h | h | h | h <;> rw [h]
  have hpow_mod8 : ∀ j : ℕ, (q ^ 2) ^ j % 8 = 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq2_mod8]
  induction e with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow_mod8 e]
    omega

private theorem euler_triplet_refined_radical_rlt {n : ℕ} (P : OddPerfectParams n) :
    radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) ≤
      P.p * (P.p - 1) * P.s * P.v ∧
    2 * P.v * (P.p * (P.p - 1) * P.s * P.v) < P.p ^ (P.α + 2) := by
  have hp5 : 5 ≤ P.p := hp5_rlt P
  have hp1_pos : 0 < P.p - 1 := by omega
  have hB_pos : 0 < P.p * (P.p - 1) * P.s * P.v :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos hp1_pos) P.hs_pos) P.hv_pos
  have h2_dvd_p1 : 2 ∣ P.p - 1 := ⟨(P.p - 1) / 2, by have := P.hp4; omega⟩
  have hrad_le :
      radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) ≤
        P.p * (P.p - 1) * P.s * P.v := by
    refine radical_le_of_primeFactors_dvd hB_pos fun q hq ↦ ?_
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1) :=
      Nat.dvd_of_mem_primeFactors hq
    rw [one_mul] at hq_dvd
    rcases hq_prime.dvd_mul.mp hq_dvd with hleft | hp_pow
    · rcases hq_prime.dvd_mul.mp hleft with hleft | hv2
      · rcases hq_prime.dvd_mul.mp hleft with hleft | hs
        · rcases hq_prime.dvd_mul.mp hleft with h2 | hp1
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2 h2_dvd_p1) P.p) P.s) P.v
          · exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 P.p) P.s) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) P.v
      · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hv2) _
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq_prime.dvd_of_dvd_pow hp_pow) _) P.s) P.v
  have hlt : 2 * P.v * (P.p * (P.p - 1) * P.s * P.v) < P.p ^ (P.α + 2) := by
    have heq := (euler_abc_equation n P).1
    have h2_lt : 2 * (P.p - 1) * P.s * P.v ^ 2 < P.p ^ (P.α + 1) := by omega
    calc
      2 * P.v * (P.p * (P.p - 1) * P.s * P.v)
        = P.p * (2 * (P.p - 1) * P.s * P.v ^ 2) := by ring
      _ < P.p * P.p ^ (P.α + 1) := Nat.mul_lt_mul_of_pos_left h2_lt P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ']
  exact ⟨hrad_le, hlt⟩

private theorem exists_effective_abc_of_abc_rlt (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

/-! ### Bloc 1 — Hiérarchie complète des conjectures *abc* & retombées Silverman -/

/-- Constante *abc* effective explicite construite à partir d'une constante `C` de Baker :
en posant `m = ⌈2 / ε⌉`, `effectiveABCConstOfBaker C ε = C * m ^ (m ^ m)`. -/
@[expose] noncomputable def effectiveABCConstOfBaker (C ε : ℝ) : ℝ :=
  let m := Nat.ceil (2 / ε)
  C * (m : ℝ) ^ (m ^ m)

/-- **[Bloc 1 — T1]** La conjecture *abc* explicite de Baker entraîne `EffectiveABCConjectureStmt`
avec la constante explicite `effectiveABCConstOfBaker C`. -/
theorem baker_explicit_abc_imp_effective_abc :
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε →
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) *
            (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      EffectiveABCConjectureStmt (effectiveABCConstOfBaker C)) ∧
    (BakerExplicitABCStmt → ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K) := by
  have hmain : ∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε →
        ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) *
            (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      EffectiveABCConjectureStmt (effectiveABCConstOfBaker C) := by
    intro C hC hBaker ε hε
    set m : ℕ := Nat.ceil (2 / ε)
    have h2ε_pos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    have hm_pos : 0 < m := Nat.ceil_pos.mpr h2ε_pos
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_ge : 2 / ε ≤ (m : ℝ) := Nat.le_ceil (2 / ε)
    have hK_pos : 0 < effectiveABCConstOfBaker C ε := by
      dsimp only [effectiveABCConstOfBaker]
      exact mul_pos hC (pow_pos hm_rpos (m ^ m))
    refine ⟨hK_pos, fun a b c ha hb hab hcop ↦ ?_⟩
    set M : ℕ := a * b * c
    set R : ℝ := (radical M : ℝ)
    have hM_ne0 : M ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
    have hrad_pos : 0 < radical M := (radical_dvd_self hM_ne0).2
    have hR_ge1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hrad_pos
    have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR_ge1
    have hstep := hBaker (ε / 2) (by linarith) a b c ha hb hab hcop
    have hinv_eq : (ε / 2) ^ (-(omega M : ℤ)) = (2 / ε) ^ omega M := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
    change (c : ℝ) < C * (ε / 2) ^ (-(omega M : ℤ)) * R ^ (1 + ε / 2) at hstep
    rw [hinv_eq] at hstep
    have h2ε_pow_le : (2 / ε) ^ omega M ≤ (m : ℝ) ^ omega M :=
      pow_le_pow_left₀ h2ε_pos.le hm_ge (omega M)
    have hmm_ge1 : 1 ≤ m ^ m := pow_pos hm_pos m
    have hpow_nat : (m ^ m) ^ omega M ≤ (m ^ m) ^ (m ^ m) * radical M :=
      pow_omega_le_pow_self_mul_radical (m ^ m) M hmm_ge1
    have hpow_id : (m ^ m) ^ (m ^ m) = (m ^ (m ^ m)) ^ m := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpow_id] at hpow_nat
    have hm_pow_le : ((m : ℝ) ^ omega M) ^ m ≤ ((m : ℝ) ^ (m ^ m) * R ^ (1 / (m : ℝ))) ^ m := by
      have hcast : (((m ^ m) ^ omega M : ℕ) : ℝ) ≤ ((((m ^ (m ^ m)) ^ m * radical M : ℕ)) : ℝ) := by
        exact_mod_cast hpow_nat
      have hL : ((m : ℝ) ^ omega M) ^ m = (((m ^ m) ^ omega M : ℕ) : ℝ) := by
        rw [← pow_mul, mul_comm (omega M) m, pow_mul]
        push_cast
        rfl
      have hR : ((m : ℝ) ^ (m ^ m) * R ^ (1 / (m : ℝ))) ^ m =
          (((m ^ (m ^ m)) ^ m * radical M : ℕ) : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (1 / (m : ℝ))) m, ← Real.rpow_mul hR_pos.le,
          one_div_mul_cancel hm_rpos.ne', Real.rpow_one]
        push_cast
        rfl
      rw [hL, hR]
      exact hcast
    have hm_omega_le : (m : ℝ) ^ omega M ≤ (m : ℝ) ^ (m ^ m) * R ^ (1 / (m : ℝ)) :=
      le_of_pow_le_pow_left₀ hm_pos.ne' (by positivity) hm_pow_le
    have h1m_le : 1 / (m : ℝ) ≤ ε / 2 := by
      have h1 : (2 : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
      rw [div_le_div_iff₀ hm_rpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hR_rpow_le : R ^ (1 / (m : ℝ)) ≤ R ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 h1m_le
    have hR_add : R ^ (ε / 2) * R ^ (1 + ε / 2) = R ^ (1 + ε) := by
      rw [← Real.rpow_add hR_pos]
      congr 1
      ring
    calc
      (c : ℝ) < C * (2 / ε) ^ omega M * R ^ (1 + ε / 2) := hstep
      _ ≤ C * (m : ℝ) ^ omega M * R ^ (1 + ε / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2ε_pow_le hC.le) (by positivity)
      _ ≤ C * ((m : ℝ) ^ (m ^ m) * R ^ (1 / (m : ℝ))) * R ^ (1 + ε / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_omega_le hC.le) (by positivity)
      _ ≤ C * ((m : ℝ) ^ (m ^ m) * R ^ (ε / 2)) * R ^ (1 + ε / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hR_rpow_le (pow_nonneg hm_rpos.le _)) hC.le)
            (by positivity)
      _ = (C * (m : ℝ) ^ (m ^ m)) * (R ^ (ε / 2) * R ^ (1 + ε / 2)) := by ring
      _ = effectiveABCConstOfBaker C ε * R ^ (1 + ε) := by
          rw [hR_add]
          rfl
  exact ⟨hmain, fun ⟨C, hC, hB⟩ ↦ ⟨effectiveABCConstOfBaker C, hmain C hC hB⟩⟩

/-- **[Bloc 1 — T2]** Hiérarchie unifiée des conjectures *abc* (`EffectiveABC`, `BakerExplicitABC`,
`NTermABC` → `ABCConjectureStmt`) et déduction immédiate du théorème de Silverman (infinité
logarithmique de premiers non-Wieferich) sous `BakerExplicitABCStmt` et `NTermABCConjectureStmt`. -/
theorem abc_hierarchy_and_silverman_corollaries :
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K → ABCConjectureStmt) ∧
    (BakerExplicitABCStmt → ABCConjectureStmt) ∧
    (∀ K : ℕ → ℝ → ℝ, NTermABCConjectureStmt K → ABCConjectureStmt) ∧
    (BakerExplicitABCStmt → ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ,
      ∀ x : ℕ, X₀ ≤ x → c * Real.log x ≤ (nonWieferichCount a x : ℝ)) ∧
    (∀ K : ℕ → ℝ → ℝ, NTermABCConjectureStmt K → ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ,
      ∀ x : ℕ, X₀ ≤ x → c * Real.log x ≤ (nonWieferichCount a x : ℝ)) := by
  have hEff : ∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K → ABCConjectureStmt :=
    fun K hK ε hε ↦ ⟨K ε, hK ε hε⟩
  have hBaker : BakerExplicitABCStmt → ABCConjectureStmt := fun hB ↦ by
    obtain ⟨K, hK⟩ := baker_explicit_abc_imp_effective_abc.2 hB
    exact hEff K hK
  have hNT : ∀ K : ℕ → ℝ → ℝ, NTermABCConjectureStmt K → ABCConjectureStmt :=
    fun K hK ↦ hEff (K 3) (effective_abc_of_nterm_abc K hK)
  exact ⟨hEff, hBaker, hNT,
    fun hB ↦ silverman_nonWieferich_of_abc (hBaker hB),
    fun K hK ↦ silverman_nonWieferich_of_abc (hNT K hK)⟩

/-! ### Bloc 2 — Resserrement drastique du Verrou B résiduel (`5 ≤ P.α`) -/

private theorem odd_sq_mod_four_rlt {x : ℕ} (hx : Odd x) : x ^ 2 % 4 = 1 := by
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by
    have := Nat.odd_iff.mp hx
    omega
  rw [sq, Nat.mul_mod]
  rcases hx4 with h | h <;> rw [h]

private theorem odd_pow_odd_mod_eight_rlt {p k : ℕ} (hp : Odd p) (hk : Odd k) :
    p ^ k % 8 = p % 8 := by
  have hp2 : p ^ 2 % 8 = 1 := by
    have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
      have := Nat.odd_iff.mp hp
      omega
    rw [sq, Nat.mul_mod]
    rcases hp8 with h | h | h | h <;> rw [h]
  rcases hk with ⟨t, rfl⟩
  induction t with
  | zero => simp only [mul_zero, zero_add, pow_one]
  | succ t ih =>
    have hsplit : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hsplit, pow_add, Nat.mul_mod, ih, hp2, mul_one, Nat.mod_mod]

/-- **[Bloc 2 — T1 (100 % `ℕ`)]** Congruences modulo `4` et encadrements inconditionnels sur la
factorisation en deux moitiés `σ 1 (P.p ^ (k - 1)) = sA * x ^ 2` et `P.p ^ k + 1 = 2 * sB * y ^ 2`
(`k = (P.α + 1) / 2`) lorsque `5 ≤ P.α`. -/
theorem alpha_ge_five_half_factorization_mod_four_and_bounds
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    ∀ sA sB x y : ℕ, 0 < sA → 0 < sB → 0 < x → 0 < y →
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      Odd sA ∧ Odd sB ∧ Odd x ∧ Odd y ∧
      sA % 4 = k % 4 ∧ sB % 4 = ((P.p + 1) / 2) % 4 ∧
      (P.p % 8 = 1 → sB % 4 = 1) ∧
      (P.α % 8 = 1 → k % 4 = 1 ∧ sA % 4 = 1 ∧ (Squarefree sA → 5 ≤ sA)) ∧
      (P.α % 8 = 5 → k % 4 = 3 ∧ sA % 4 = 3) ∧
      4 * sA * x ^ 2 < P.p ^ k ∧ P.p ^ (k - 1) < sA * x ^ 2 ∧
      sB * y ^ 2 < P.p ^ k ∧ P.p ^ k < 2 * sB * y ^ 2 := by
  intro k sA sB x y hsA_pos _ _ _ hA_eq hB_eq
  have hp5 : 5 ≤ P.p := hp5_rlt P
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk3 : 3 ≤ k := by omega
  have hA_mod4 : σ 1 (P.p ^ (k - 1)) % 4 = k % 4 := by
    have hsub : k - 1 + 1 = k := by omega
    rw [sigma_one_prime_pow P.hp_prime, hsub]
    exact sum_pow_mod_four_rlt P.hp4 k
  have hA_odd : Odd (sA * x ^ 2) := by
    rw [← hA_eq, Nat.odd_iff]
    have := Nat.odd_iff.mp hk_odd
    omega
  have hsA_odd : Odd sA := odd_of_dvd_odd_rlt hA_odd ⟨x ^ 2, rfl⟩
  have hx_odd : Odd x := odd_of_dvd_odd_rlt hA_odd ⟨sA * x, by ring⟩
  have hpk_mod8 : P.p ^ k % 8 = P.p % 8 := odd_pow_odd_mod_eight_rlt hp_odd hk_odd
  have hpk_mod4 : P.p ^ k % 4 = 1 := by
    have := P.hp4
    omega
  have hB_eq' : P.p ^ k + 1 = 2 * (sB * y ^ 2) := by rw [hB_eq]; ring
  have hB_odd : Odd (sB * y ^ 2) := by
    rw [Nat.odd_iff]
    omega
  have hsB_odd : Odd sB := odd_of_dvd_odd_rlt hB_odd ⟨y ^ 2, rfl⟩
  have hy_odd : Odd y := odd_of_dvd_odd_rlt hB_odd ⟨sB * y, by ring⟩
  have hsA_mod4 : sA % 4 = k % 4 := by
    have hmul : (sA * x ^ 2) % 4 = k % 4 := by rw [← hA_eq]; exact hA_mod4
    rw [Nat.mul_mod, odd_sq_mod_four_rlt hx_odd, mul_one, Nat.mod_mod] at hmul
    exact hmul
  have hsB_mod4 : sB % 4 = ((P.p + 1) / 2) % 4 := by
    have hmul : (sB * y ^ 2) % 4 = ((P.p + 1) / 2) % 4 := by
      have hhalf : sB * y ^ 2 = (P.p ^ k + 1) / 2 := by omega
      rw [hhalf]
      omega
    rw [Nat.mul_mod, odd_sq_mod_four_rlt hy_odd, mul_one, Nat.mod_mod] at hmul
    exact hmul
  have hp8_imp : P.p % 8 = 1 → sB % 4 = 1 := fun hp8 ↦ by omega
  have hα8_1 : P.α % 8 = 1 → k % 4 = 1 ∧ sA % 4 = 1 ∧ (Squarefree sA → 5 ≤ sA) := by
    intro hα1
    have hk4 : k % 4 = 1 := by omega
    have hsA4 : sA % 4 = 1 := by omega
    refine ⟨hk4, hsA4, fun _ ↦ ?_⟩
    have hsA_ne1 : sA ≠ 1 := by
      intro hsA1
      have hx2 : σ 1 (P.p ^ (k - 1)) = x ^ 2 := by rw [hA_eq, hsA1, one_mul]
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five P.hp_prime hp5 hk_odd hk3 hx2
    omega
  have hα8_5 : P.α % 8 = 5 → k % 4 = 3 ∧ sA % 4 = 3 := fun hα5' ↦ ⟨by omega, by omega⟩
  have h4sAx2 : 4 * sA * x ^ 2 < P.p ^ k := by
    have hgeom : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rwa [hsub] at h
    have hle : 4 * (sA * x ^ 2) ≤ (P.p - 1) * (sA * x ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hA_eq] at hgeom
    calc
      4 * sA * x ^ 2 = 4 * (sA * x ^ 2) := by ring
      _ ≤ (P.p - 1) * (sA * x ^ 2) := hle
      _ < P.p ^ k := by omega
  have hpk1_lt : P.p ^ (k - 1) < sA * x ^ 2 := by
    rw [← hA_eq, sigma_one_prime_pow P.hp_prime, Finset.sum_range_succ]
    have hsum_pos : 0 < ∑ i ∈ Finset.range (k - 1), P.p ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hpk_ge2 : 2 ≤ P.p ^ k := by
    calc
      2 ≤ P.p := P.hp_prime.two_le
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  have hsBy2_lt : sB * y ^ 2 < P.p ^ k := by omega
  have hpk_lt_2sBy2 : P.p ^ k < 2 * sB * y ^ 2 := by omega
  exact ⟨hsA_odd, hsB_odd, hx_odd, hy_odd, hsA_mod4, hsB_mod4, hp8_imp, hα8_1, hα8_5,
    h4sAx2, hpk1_lt, hsBy2_lt, hpk_lt_2sBy2⟩

/-- **[Bloc 2 — T2]** Famille continue *abc* dans le régime `5 ≤ P.α` couvrant tout couple
`(a, b)` avec `α₀ * a < (α₀ - 2) * b` (notamment tout `5 * a < 3 * b` pour `α₀ = 5` et tout
`9 * a < 7 * b` pour `α₀ = 9`), et 5 spécialisations explicites (`s ^ 2`, `s ^ 7 ≤ (p ^ α) ^ 4`,
`s ^ 12 ≤ (p ^ α) ^ 7`, et pour `9 ≤ α` : `s ^ 3 ≤ (p ^ α) ^ 2` et `s ^ 4 ≤ (p ^ α) ^ 3`). -/
theorem alpha_ge_five_euler_abc_continuous_s_family (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    (∀ α₀ a b : ℕ, 5 ≤ α₀ → α₀ ≤ P.α → 0 < b → α₀ * a < (α₀ - 2) * b →
      P.s ^ b ≤ (P.p ^ P.α) ^ a →
      let d := (α₀ - 2) * b - α₀ * a
      let ε₀ : ℝ := (d : ℝ) / (3 * ((α₀ * a + (α₀ + 4) * b : ℕ) : ℝ))
      ((P.p ^ P.α : ℕ) : ℝ) ^ d < K ε₀ ^ (3 * α₀ * b) ∧
      ((P.p ^ P.α : ℕ) : ℝ) < K ε₀ ^ (3 * α₀ * b) ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K ε₀ ^ (9 * α₀ * b))) ∧
    (P.s ^ 2 ≤ P.p ^ P.α →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 69) ^ 30 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 69) ^ 90)) ∧
    (P.s ^ 7 ≤ (P.p ^ P.α) ^ 4 →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 249) ^ 105 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 249) ^ 315)) ∧
    (P.s ^ 12 ≤ (P.p ^ P.α) ^ 7 →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 429) ^ 180 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 429) ^ 540)) ∧
    (9 ≤ P.α → P.s ^ 3 ≤ (P.p ^ P.α) ^ 2 →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 57) ^ 27 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 57) ^ 81)) ∧
    (9 ≤ P.α → P.s ^ 4 ≤ (P.p ^ P.α) ^ 3 →
      ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 237) ^ 108 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 237) ^ 324)) := by
  have _ := hodd
  have _ := hperf
  set X : ℝ := ((P.p ^ P.α : ℕ) : ℝ)
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (pow_pos P.hp_prime.pos P.α)
  have hX_ge1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)
  have hX_eq : X = (P.p : ℝ) ^ (P.α : ℝ) := by
    dsimp only [X]
    rw [Nat.cast_pow, Real.rpow_natCast]
  have hfam : ∀ α₀ a b : ℕ, 5 ≤ α₀ → α₀ ≤ P.α → 0 < b → α₀ * a < (α₀ - 2) * b →
      P.s ^ b ≤ (P.p ^ P.α) ^ a →
      let d := (α₀ - 2) * b - α₀ * a
      let ε₀ : ℝ := (d : ℝ) / (3 * ((α₀ * a + (α₀ + 4) * b : ℕ) : ℝ))
      X ^ d < K ε₀ ^ (3 * α₀ * b) ∧
      X < K ε₀ ^ (3 * α₀ * b) ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K ε₀ ^ (9 * α₀ * b)) := by
    intro α₀ a b hα₀5 hα₀_le hb_pos hlt hs_le d ε₀
    have hd_pos : 0 < d := by omega
    have hden_nat_pos : 0 < α₀ * a + (α₀ + 4) * b := by
      have : 0 < (α₀ + 4) * b := Nat.mul_pos (by omega) hb_pos
      omega
    have hden_rpos : (0 : ℝ) < ((α₀ * a + (α₀ + 4) * b : ℕ) : ℝ) := Nat.cast_pos.mpr hden_nat_pos
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hε₀_pos : 0 < ε₀ := div_pos hd_rpos (by positivity)
    have hd_lt_den : (d : ℝ) < ((α₀ * a + (α₀ + 4) * b : ℕ) : ℝ) := by
      have hnat : d < α₀ * a + (α₀ + 4) * b := by
        have h1 : (α₀ - 2) * b ≤ α₀ * b := Nat.mul_le_mul_right b (by omega)
        have h2 : α₀ * b < (α₀ + 4) * b := Nat.mul_lt_mul_of_pos_right (by omega) hb_pos
        omega
      exact_mod_cast hnat
    have hε₀_lt : ε₀ < 1 / 3 := by
      dsimp only [ε₀]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hK_pos : 0 < K ε₀ := (hABC ε₀ hε₀_pos).1
    have hparam := ((alpha_ge_five_euler_abc_param_bound K hABC n P hα5 ε₀ hε₀_pos).2 hε₀_lt).1
    have hα₀_rpos : (0 : ℝ) < (α₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have hexp_le :
        (((α₀ : ℝ) - 2 - ((α₀ : ℝ) + 4) * ε₀) / (α₀ : ℝ)) * (P.α : ℝ) ≤
          (1 - ε₀) * (P.α : ℝ) - (2 + 4 * ε₀) := by
      have hα_ge : (α₀ : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα₀_le
      have hdiff :
          ((1 - ε₀) * (P.α : ℝ) - (2 + 4 * ε₀)) -
            (((α₀ : ℝ) - 2 - ((α₀ : ℝ) + 4) * ε₀) / (α₀ : ℝ)) * (P.α : ℝ) =
            (2 + 4 * ε₀) * ((P.α : ℝ) - (α₀ : ℝ)) / (α₀ : ℝ) := by
        field_simp [hα₀_rpos.ne']
        ring
      have hnn : 0 ≤ (2 + 4 * ε₀) * ((P.α : ℝ) - (α₀ : ℝ)) / (α₀ : ℝ) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hα₀_rpos.le
      linarith
    have hX_lhs :
        X ^ (((α₀ : ℝ) - 2 - ((α₀ : ℝ) + 4) * ε₀) / (α₀ : ℝ)) < K ε₀ ^ 2 * (P.s : ℝ) ^ (1 + ε₀) := by
      have h1 := lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le) hparam
      rw [hX_eq, ← Real.rpow_mul hp_rpos.le, mul_comm (P.α : ℝ)]
      exact h1
    have hs_le_X : (P.s : ℝ) ≤ X ^ ((a : ℝ) / (b : ℝ)) := by
      have hs_b_r : (P.s : ℝ) ^ b ≤ (X ^ ((a : ℝ) / (b : ℝ))) ^ b := by
        have hcast : ((P.s ^ b : ℕ) : ℝ) ≤ (((P.p ^ P.α) ^ a : ℕ) : ℝ) := by exact_mod_cast hs_le
        rw [Nat.cast_pow, Nat.cast_pow] at hcast
        have hR : (X ^ ((a : ℝ) / (b : ℝ))) ^ (b : ℕ) = X ^ a := by
          rw [← Real.rpow_natCast (X ^ ((a : ℝ) / (b : ℝ))) b, ← Real.rpow_mul hX_pos.le,
            div_mul_cancel₀ _ hb_rpos.ne', Real.rpow_natCast]
        rw [hR]
        exact hcast
      exact le_of_pow_le_pow_left₀ hb_pos.ne' (by positivity) hs_b_r
    have hs_rpow : (P.s : ℝ) ^ (1 + ε₀) ≤ X ^ (((a : ℝ) / (b : ℝ)) * (1 + ε₀)) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg P.s) hs_le_X (by linarith : (0 : ℝ) ≤ 1 + ε₀)
      rwa [← Real.rpow_mul hX_pos.le] at h1
    have hd_r : (d : ℝ) = ((α₀ : ℝ) - 2) * (b : ℝ) - (α₀ : ℝ) * (a : ℝ) := by
      have hnat : d + α₀ * a = (α₀ - 2) * b := by omega
      have hcast : (d : ℝ) + (α₀ : ℝ) * (a : ℝ) = ((α₀ - 2 : ℕ) : ℝ) * (b : ℝ) := by
        exact_mod_cast hnat
      have hsub : ((α₀ - 2 : ℕ) : ℝ) = (α₀ : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ α₀)]
        norm_num
      rw [hsub] at hcast
      linarith
    have hexp_split :
        ((α₀ : ℝ) - 2 - ((α₀ : ℝ) + 4) * ε₀) / (α₀ : ℝ) =
          (2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ)) + ((a : ℝ) / (b : ℝ)) * (1 + ε₀) := by
      have hε_eq : ((α₀ : ℝ) * (a : ℝ) + ((α₀ : ℝ) + 4) * (b : ℝ)) * ε₀ = (d : ℝ) / 3 := by
        dsimp only [ε₀]
        have hcast : (((α₀ * a + (α₀ + 4) * b : ℕ) : ℝ)) =
            (α₀ : ℝ) * (a : ℝ) + ((α₀ : ℝ) + 4) * (b : ℝ) := by push_cast; ring
        rw [hcast]
        have hne : (α₀ : ℝ) * (a : ℝ) + ((α₀ : ℝ) + 4) * (b : ℝ) ≠ 0 := by linarith
        field_simp [hne]
      field_simp [hα₀_rpos.ne', hb_rpos.ne']
      linarith [hd_r, hε_eq]
    have hX_core : X ^ ((2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ))) < K ε₀ ^ 2 := by
      have hcomb :
          X ^ ((2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ))) * X ^ (((a : ℝ) / (b : ℝ)) * (1 + ε₀)) <
            K ε₀ ^ 2 * X ^ (((a : ℝ) / (b : ℝ)) * (1 + ε₀)) := by
        rw [← Real.rpow_add hX_pos, ← hexp_split]
        exact lt_of_lt_of_le hX_lhs (mul_le_mul_of_nonneg_left hs_rpow (pow_nonneg hK_pos.le 2))
      exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hX_pos _).le
    have hN_pos : 0 < 3 * α₀ * b := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hb_pos
    have hpowN := pow_lt_pow_left₀ hX_core (by positivity) hN_pos.ne'
    have hL_N : (X ^ ((2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ)))) ^ (3 * α₀ * b) = (X ^ d) ^ 2 := by
      rw [← Real.rpow_natCast (X ^ ((2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ)))) (3 * α₀ * b),
        ← Real.rpow_mul hX_pos.le]
      have hmul : (2 * (d : ℝ)) / (3 * (α₀ : ℝ) * (b : ℝ)) * ((3 * α₀ * b : ℕ) : ℝ) =
          ((2 * d : ℕ) : ℝ) := by
        push_cast
        field_simp [hα₀_rpos.ne', hb_rpos.ne']
      rw [hmul, Real.rpow_natCast, mul_comm 2 d, pow_mul]
    have hR_N : (K ε₀ ^ 2) ^ (3 * α₀ * b) = (K ε₀ ^ (3 * α₀ * b)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hL_N, hR_N] at hpowN
    have hXd : X ^ d < K ε₀ ^ (3 * α₀ * b) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hpowN
    have hX1 : X < K ε₀ ^ (3 * α₀ * b) := by
      have hle : X ≤ X ^ d := by
        calc
          X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ d := pow_le_pow_right₀ hX_ge1 hd_pos
      exact lt_of_le_of_lt hle hXd
    refine ⟨hXd, hX1, fun hm_lt ↦ ?_⟩
    have hn_r : (n : ℝ) < X ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
      rwa [Nat.cast_pow] at hcast
    have hcube := pow_lt_pow_left₀ hX1 hX_pos.le (by decide : 3 ≠ 0)
    rw [← pow_mul, show 3 * α₀ * b * 3 = 9 * α₀ * b by ring] at hcube
    exact lt_trans hn_r hcube
  refine ⟨hfam, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs2
    have h := hfam 5 1 2 (le_refl 5) hα5 (by decide) (by decide) (by simpa only [pow_one] using hs2)
    have hε : ((3 * 2 - 5 * 1 : ℕ) : ℝ) / (3 * ((5 * 1 + (5 + 4) * 2 : ℕ) : ℝ)) = 1 / 69 := by
      norm_num
    simpa only [hε, show 3 * 5 * 2 = 30 by decide, show 9 * 5 * 2 = 90 by decide] using h.2
  · intro hs7
    have h := hfam 5 4 7 (le_refl 5) hα5 (by decide) (by decide) hs7
    have hε : ((3 * 7 - 5 * 4 : ℕ) : ℝ) / (3 * ((5 * 4 + (5 + 4) * 7 : ℕ) : ℝ)) = 1 / 249 := by
      norm_num
    simpa only [hε, show 3 * 5 * 7 = 105 by decide, show 9 * 5 * 7 = 315 by decide] using h.2
  · intro hs12
    have h := hfam 5 7 12 (le_refl 5) hα5 (by decide) (by decide) hs12
    have hε : ((3 * 12 - 5 * 7 : ℕ) : ℝ) / (3 * ((5 * 7 + (5 + 4) * 12 : ℕ) : ℝ)) = 1 / 429 := by
      norm_num
    simpa only [hε, show 3 * 5 * 12 = 180 by decide, show 9 * 5 * 12 = 540 by decide] using h.2
  · intro hα9 hs3
    have h := hfam 9 2 3 (by decide) hα9 (by decide) (by decide) hs3
    have hε : ((7 * 3 - 9 * 2 : ℕ) : ℝ) / (3 * ((9 * 2 + (9 + 4) * 3 : ℕ) : ℝ)) = 1 / 57 := by
      norm_num
    have hX3 : X ^ 3 < (K (1 / 57) ^ 27) ^ 3 := by
      have h1 := h.1
      rw [show (9 - 2) * 3 - 9 * 2 = 3 by decide, hε, show 3 * 9 * 3 = 81 by decide] at h1
      rwa [← pow_mul]
    have hK57_pos : 0 < K (1 / 57) := (hABC (1 / 57) (by norm_num)).1
    have hX1 : X < K (1 / 57) ^ 27 := lt_of_pow_lt_pow_left₀ 3 (by positivity) hX3
    refine ⟨hX1, fun hm_lt ↦ ?_⟩
    have hn_r : (n : ℝ) < X ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
      rwa [Nat.cast_pow] at hcast
    have hcube := pow_lt_pow_left₀ hX1 hX_pos.le (by decide : 3 ≠ 0)
    rw [← pow_mul] at hcube
    exact lt_trans hn_r hcube
  · intro hα9 hs4
    have h := hfam 9 3 4 (by decide) hα9 (by decide) (by decide) hs4
    have hε : ((7 * 4 - 9 * 3 : ℕ) : ℝ) / (3 * ((9 * 3 + (9 + 4) * 4 : ℕ) : ℝ)) = 1 / 237 := by
      norm_num
    simpa only [hε, show 3 * 9 * 4 = 108 by decide, show 9 * 9 * 4 = 324 by decide] using h.2

/-- **[Bloc 2 — T3]** Majoration *abc* universelle de `P.v` (valable pour tous `P.α`, sans aucune
hypothèse sur `P.s`), spécialisations pour `5 ≤ P.α` (`16 * v ^ 4 < (max (K (1 / 24)) 1) ^ 4 * p ^ α`),
et bornes sur l'excès `P.u * P.v` et `P.m / radical P.m` lorsque `5 ≤ P.α ∧ P.m < P.p ^ P.α`. -/
theorem alpha_ge_five_universal_v_and_excess_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (∀ ε : ℝ, 0 < ε →
      (2 * P.v : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε)) ∧
    (5 ≤ P.α →
      (∀ ε : ℝ, 0 < ε →
        (2 * P.v : ℝ) ^ (1 + ε) < K ε * ((P.p ^ P.α : ℕ) : ℝ) ^ ((1 + 7 * ε) / 5)) ∧
      128 * (P.v : ℝ) ^ 7 < K (1 / 6) ^ 6 * (P.p : ℝ) ^ (P.α + 8) ∧
      (2 * P.v : ℝ) ^ 35 < K (1 / 6) ^ 30 * ((P.p ^ P.α : ℕ) : ℝ) ^ 13 ∧
      (2 * P.v : ℝ) ^ 125 < K (1 / 24) ^ 120 * ((P.p ^ P.α : ℕ) : ℝ) ^ 31 ∧
      16 * (P.v : ℝ) ^ 4 < (max (K (1 / 24)) 1) ^ 4 * ((P.p ^ P.α : ℕ) : ℝ)) ∧
    (5 ≤ P.α → P.m < P.p ^ P.α →
      (∀ ε : ℝ, 0 < ε → ε < 1 / 3 →
        ((P.m / radical P.m : ℕ) : ℝ) ^ (1 + ε) ≤ ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) ∧
        ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) < K ε ^ 2 * ((P.p ^ P.α : ℕ) : ℝ) ^ ((2 + 14 * ε) / 5)) ∧
      128 ^ 5 * ((P.u * P.v : ℕ) : ℝ) ^ 35 < K (1 / 6) ^ 60 * ((P.p ^ P.α : ℕ) : ℝ) ^ 26 ∧
      ((P.u * P.v : ℕ) : ℝ) ^ 125 < K (1 / 24) ^ 240 * ((P.p ^ P.α : ℕ) : ℝ) ^ 62 ∧
      ((P.m / radical P.m : ℕ) : ℝ) ^ 125 < K (1 / 24) ^ 240 * ((P.p ^ P.α : ℕ) : ℝ) ^ 62) := by
  set X : ℝ := ((P.p ^ P.α : ℕ) : ℝ)
  have hp5 : 5 ≤ P.p := hp5_rlt P
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (pow_pos P.hp_prime.pos P.α)
  have hX_eq : X = (P.p : ℝ) ^ (P.α : ℝ) := by
    dsimp only [X]
    rw [Nat.cast_pow, Real.rpow_natCast]
  have huniv : ∀ ε : ℝ, 0 < ε →
      (2 * P.v : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε) := by
    intro ε hε
    obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
    obtain ⟨heq, hcop⟩ := euler_abc_equation n P
    have hb_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos) (pow_pos P.hv_pos 2)
    have habc := hABC_ineq 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
      Nat.zero_lt_one hb_pos heq hcop
    set R : ℕ := P.p * (P.p - 1) * P.s * P.v
    obtain ⟨hrad_le, h2vR_lt⟩ := euler_triplet_refined_radical_rlt P
    have h1 : (P.p : ℝ) ^ (P.α + 1) < K ε * (R : ℝ) ^ (1 + ε) := by
      rw [Nat.cast_pow] at habc
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le)
        (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
    have h2v_pos : (0 : ℝ) < (2 * P.v : ℝ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr P.hv_pos)
    have h2vR_r : (2 * P.v : ℝ) * (R : ℝ) < (P.p : ℝ) ^ (P.α + 2) := by
      have hcast : ((2 * P.v * R : ℕ) : ℝ) < ((P.p ^ (P.α + 2) : ℕ) : ℝ) := by
        exact_mod_cast h2vR_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h2vR_rpow : ((2 * P.v : ℝ) * (R : ℝ)) ^ (1 + ε) <
        (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε) * (P.p : ℝ) ^ (P.α + 1) := by
      have hlt := Real.rpow_lt_rpow (by positivity) h2vR_r (by linarith : (0 : ℝ) < 1 + ε)
      rw [← Real.rpow_natCast (P.p : ℝ) (P.α + 2), ← Real.rpow_mul hp_rpos.le] at hlt
      rw [← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_add hp_rpos]
      have hexp : ((P.α + 2 : ℕ) : ℝ) * (1 + ε) =
          (1 + ((P.α + 2 : ℕ) : ℝ) * ε) + ((P.α + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rwa [hexp] at hlt
    have hcomb :
        (2 * P.v : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (P.α + 1) <
          (K ε * (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε)) * (P.p : ℝ) ^ (P.α + 1) := by
      calc
        (2 * P.v : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (P.α + 1)
          < (2 * P.v : ℝ) ^ (1 + ε) * (K ε * (R : ℝ) ^ (1 + ε)) :=
            mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos h2v_pos _)
        _ = K ε * ((2 * P.v : ℝ) * (R : ℝ)) ^ (1 + ε) := by
            rw [Real.mul_rpow h2v_pos.le (Nat.cast_nonneg R)]
            ring
        _ < K ε * ((P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε) * (P.p : ℝ) ^ (P.α + 1)) :=
            mul_lt_mul_of_pos_left h2vR_rpow hK_pos
        _ = (K ε * (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε)) * (P.p : ℝ) ^ (P.α + 1) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  refine ⟨huniv, ?_, ?_⟩
  · intro hα5
    have hα5_r : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
    have hparam_v : ∀ ε : ℝ, 0 < ε → (2 * P.v : ℝ) ^ (1 + ε) < K ε * X ^ ((1 + 7 * ε) / 5) := by
      intro ε hε
      have hK_pos : 0 < K ε := (hABC ε hε).1
      have h1 := huniv ε hε
      have hexp_le : 1 + ((P.α + 2 : ℕ) : ℝ) * ε ≤ ((1 + 7 * ε) / 5) * (P.α : ℝ) := by
        have hdiff :
            ((1 + 7 * ε) / 5) * (P.α : ℝ) - (1 + ((P.α + 2 : ℕ) : ℝ) * ε) =
              (1 + 2 * ε) * ((P.α : ℝ) - 5) / 5 := by
          push_cast
          ring
        have hnn : 0 ≤ (1 + 2 * ε) * ((P.α : ℝ) - 5) / 5 :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
        linarith
      have hle : (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * ε) ≤ X ^ ((1 + 7 * ε) / 5) := by
        rw [hX_eq, ← Real.rpow_mul hp_rpos.le, mul_comm (P.α : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hle hK_pos.le)
    have h128v7 : 128 * (P.v : ℝ) ^ 7 < K (1 / 6) ^ 6 * (P.p : ℝ) ^ (P.α + 8) := by
      have h1 := huniv (1 / 6) (by norm_num)
      have hpow6 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 6 ≠ 0)
      have hL6 : ((2 * P.v : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (6 : ℕ) = 128 * (P.v : ℝ) ^ 7 := by
        rw [← Real.rpow_natCast ((2 * P.v : ℝ) ^ (1 + (1 / 6 : ℝ))) 6,
          ← Real.rpow_mul (by positivity)]
        have h7 : (1 + (1 / 6 : ℝ)) * (6 : ℕ) = (7 : ℕ) := by norm_num
        rw [h7, Real.rpow_natCast, mul_pow]
        norm_num
      have hR6 :
          (K (1 / 6) * (P.p : ℝ) ^ (1 + ((P.α + 2 : ℕ) : ℝ) * (1 / 6 : ℝ))) ^ (6 : ℕ) =
            K (1 / 6) ^ 6 * (P.p : ℝ) ^ (P.α + 8) := by
        rw [mul_pow, ← Real.rpow_natCast ((P.p : ℝ) ^ _) 6, ← Real.rpow_mul hp_rpos.le]
        have hexp : (1 + ((P.α + 2 : ℕ) : ℝ) * (1 / 6 : ℝ)) * (6 : ℕ) = ((P.α + 8 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rwa [hL6, hR6] at hpow6
    have hv35 : (2 * P.v : ℝ) ^ 35 < K (1 / 6) ^ 30 * X ^ 13 := by
      have h1 := hparam_v (1 / 6) (by norm_num)
      have hpow30 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 30 ≠ 0)
      have hL30 : ((2 * P.v : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (30 : ℕ) = (2 * P.v : ℝ) ^ 35 := by
        rw [← Real.rpow_natCast ((2 * P.v : ℝ) ^ _) 30, ← Real.rpow_mul (by positivity)]
        have h35 : (1 + (1 / 6 : ℝ)) * (30 : ℕ) = (35 : ℕ) := by norm_num
        rw [h35, Real.rpow_natCast]
      have hR30 : (K (1 / 6) * X ^ ((1 + 7 * (1 / 6 : ℝ)) / 5)) ^ (30 : ℕ) =
          K (1 / 6) ^ 30 * X ^ 13 := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ _) 30, ← Real.rpow_mul hX_pos.le]
        have h13 : (1 + 7 * (1 / 6 : ℝ)) / 5 * (30 : ℕ) = (13 : ℕ) := by norm_num
        rw [h13, Real.rpow_natCast]
      rwa [hL30, hR30] at hpow30
    have hv125 : (2 * P.v : ℝ) ^ 125 < K (1 / 24) ^ 120 * X ^ 31 := by
      have h1 := hparam_v (1 / 24) (by norm_num)
      have hpow120 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 120 ≠ 0)
      have hL120 : ((2 * P.v : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ (120 : ℕ) = (2 * P.v : ℝ) ^ 125 := by
        rw [← Real.rpow_natCast ((2 * P.v : ℝ) ^ _) 120, ← Real.rpow_mul (by positivity)]
        have h125 : (1 + (1 / 24 : ℝ)) * (120 : ℕ) = (125 : ℕ) := by norm_num
        rw [h125, Real.rpow_natCast]
      have hR120 : (K (1 / 24) * X ^ ((1 + 7 * (1 / 24 : ℝ)) / 5)) ^ (120 : ℕ) =
          K (1 / 24) ^ 120 * X ^ 31 := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ _) 120, ← Real.rpow_mul hX_pos.le]
        have h31 : (1 + 7 * (1 / 24 : ℝ)) / 5 * (120 : ℕ) = (31 : ℕ) := by norm_num
        rw [h31, Real.rpow_natCast]
      rwa [hL120, hR120] at hpow120
    have h16v4 : 16 * (P.v : ℝ) ^ 4 < (max (K (1 / 24)) 1) ^ 4 * X := by
      have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
      set M : ℝ := max (K (1 / 24)) 1
      have hM_ge1 : (1 : ℝ) ≤ M := le_max_right _ _
      have h2v_ge1 : (1 : ℝ) ≤ 2 * (P.v : ℝ) := by
        have hv1 : (1 : ℝ) ≤ (P.v : ℝ) := Nat.one_le_cast.mpr P.hv_pos
        linarith
      have hpow31 : ((2 * P.v : ℝ) ^ 4) ^ 31 < (M ^ 4 * X) ^ 31 := by
        calc
          ((2 * P.v : ℝ) ^ 4) ^ 31 = (2 * P.v : ℝ) ^ 124 := by rw [← pow_mul]
          _ ≤ (2 * P.v : ℝ) ^ 125 := pow_le_pow_right₀ h2v_ge1 (by decide)
          _ < K (1 / 24) ^ 120 * X ^ 31 := hv125
          _ ≤ M ^ 120 * X ^ 31 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hK24_pos.le (le_max_left _ _) 120) (by positivity)
          _ ≤ M ^ 124 * X ^ 31 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 (by decide)) (by positivity)
          _ = (M ^ 4 * X) ^ 31 := by rw [mul_pow, ← pow_mul]
      have hlt4 := lt_of_pow_lt_pow_left₀ 31 (by positivity) hpow31
      have h16 : (2 * P.v : ℝ) ^ 4 = 16 * (P.v : ℝ) ^ 4 := by ring
      rwa [h16] at hlt4
    exact ⟨hparam_v, h128v7, hv35, hv125, h16v4⟩
  · intro hα5 hm_lt
    have hm_div_le_uv_nat : P.m / radical P.m ≤ P.u * P.v :=
      Nat.le_of_dvd (Nat.mul_pos P.hu_pos P.hv_pos)
        (m_div_radical_dvd_uv_and_lower_bounds n hodd hperf P).2.2.1
    have hm_div_le_uv : ((P.m / radical P.m : ℕ) : ℝ) ≤ ((P.u * P.v : ℕ) : ℝ) := by
      exact_mod_cast hm_div_le_uv_nat
    have hsu_lt_X : (P.s : ℝ) * ((P.u * P.v : ℕ) : ℝ) < X := by
      have hnat : P.s * (P.u * P.v) < P.p ^ P.α := by
        have h : P.s * (P.u * P.v) = P.m := by dsimp only [OddPerfectParams.m]; ring
        rwa [h]
      have hcast : ((P.s * (P.u * P.v) : ℕ) : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul] using hcast
    have hparam_uv : ∀ ε : ℝ, 0 < ε → ε < 1 / 3 →
        ((P.m / radical P.m : ℕ) : ℝ) ^ (1 + ε) ≤ ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) ∧
        ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) < K ε ^ 2 * X ^ ((2 + 14 * ε) / 5) := by
      intro ε hε hε_lt
      have hK_pos : 0 < K ε := (hABC ε hε).1
      have hmono := Real.rpow_le_rpow (Nat.cast_nonneg _) hm_div_le_uv (by linarith : (0 : ℝ) ≤ 1 + ε)
      have hparam_s := ((alpha_ge_five_euler_abc_param_bound K hABC n P hα5 ε hε).2 hε_lt).2
      have hX_s : X ^ ((3 - 9 * ε) / 5) < K ε ^ 2 * (P.s : ℝ) ^ (1 + ε) := by
        rw [hX_eq, ← Real.rpow_mul hp_rpos.le, mul_comm (P.α : ℝ)]
        exact hparam_s
      have huv_pos : (0 : ℝ) < ((P.u * P.v : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos P.hu_pos P.hv_pos)
      have hcomb :
          ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) * X ^ ((3 - 9 * ε) / 5) <
            (K ε ^ 2 * X ^ ((2 + 14 * ε) / 5)) * X ^ ((3 - 9 * ε) / 5) := by
        have hmul_rpow : (P.s : ℝ) ^ (1 + ε) * ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) < X ^ (1 + ε) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg P.s) huv_pos.le]
          exact Real.rpow_lt_rpow (by positivity) hsu_lt_X (by linarith)
        have hX_add : X ^ ((2 + 14 * ε) / 5) * X ^ ((3 - 9 * ε) / 5) = X ^ (1 + ε) := by
          rw [← Real.rpow_add hX_pos]
          congr 1
          ring
        calc
          ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) * X ^ ((3 - 9 * ε) / 5)
            < ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε) * (K ε ^ 2 * (P.s : ℝ) ^ (1 + ε)) :=
              mul_lt_mul_of_pos_left hX_s (Real.rpow_pos_of_pos huv_pos _)
          _ = K ε ^ 2 * ((P.s : ℝ) ^ (1 + ε) * ((P.u * P.v : ℕ) : ℝ) ^ (1 + ε)) := by ring
          _ < K ε ^ 2 * X ^ (1 + ε) := mul_lt_mul_of_pos_left hmul_rpow (pow_pos hK_pos 2)
          _ = (K ε ^ 2 * X ^ ((2 + 14 * ε) / 5)) * X ^ ((3 - 9 * ε) / 5) := by
              rw [← hX_add]; ring
      exact ⟨hmono, lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hX_pos _).le⟩
    have huv35 : 128 ^ 5 * ((P.u * P.v : ℕ) : ℝ) ^ 35 < K (1 / 6) ^ 60 * X ^ 26 := by
      have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
      have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
      have huv_pos : (0 : ℝ) < ((P.u * P.v : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos P.hu_pos P.hv_pos)
      have hsu35 := pow_lt_pow_left₀ hsu_lt_X (by positivity) (by decide : 35 ≠ 0)
      rw [mul_pow] at hsu35
      have hcomb :
          (128 ^ 5 * ((P.u * P.v : ℕ) : ℝ) ^ 35) * X ^ 9 < (K (1 / 6) ^ 60 * X ^ 26) * X ^ 9 := by
        calc
          (128 ^ 5 * ((P.u * P.v : ℕ) : ℝ) ^ 35) * X ^ 9
            = ((P.u * P.v : ℕ) : ℝ) ^ 35 * (128 ^ 5 * X ^ 9) := by ring
          _ < ((P.u * P.v : ℕ) : ℝ) ^ 35 * (K (1 / 6) ^ 60 * (P.s : ℝ) ^ 35) :=
              mul_lt_mul_of_pos_left hpα9 (pow_pos huv_pos 35)
          _ = K (1 / 6) ^ 60 * ((P.s : ℝ) ^ 35 * ((P.u * P.v : ℕ) : ℝ) ^ 35) := by ring
          _ < K (1 / 6) ^ 60 * X ^ 35 := mul_lt_mul_of_pos_left hsu35 (pow_pos hK6_pos 60)
          _ = (K (1 / 6) ^ 60 * X ^ 26) * X ^ 9 := by ring
      exact lt_of_mul_lt_mul_right hcomb (pow_pos hX_pos 9).le
    have huv125 : ((P.u * P.v : ℕ) : ℝ) ^ 125 < K (1 / 24) ^ 240 * X ^ 62 := by
      have h1 := (hparam_uv (1 / 24) (by norm_num) (by norm_num)).2
      have hpow120 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 120 ≠ 0)
      have hL120 : (((P.u * P.v : ℕ) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ (120 : ℕ) =
          ((P.u * P.v : ℕ) : ℝ) ^ 125 := by
        rw [← Real.rpow_natCast (((P.u * P.v : ℕ) : ℝ) ^ _) 120,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        have h125 : (1 + (1 / 24 : ℝ)) * (120 : ℕ) = (125 : ℕ) := by norm_num
        rw [h125, Real.rpow_natCast]
      have hR120 : (K (1 / 24) ^ 2 * X ^ ((2 + 14 * (1 / 24 : ℝ)) / 5)) ^ (120 : ℕ) =
          K (1 / 24) ^ 240 * X ^ 62 := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (X ^ _) 120, ← Real.rpow_mul hX_pos.le]
        have h62 : (2 + 14 * (1 / 24 : ℝ)) / 5 * (120 : ℕ) = (62 : ℕ) := by norm_num
        rw [h62, Real.rpow_natCast]
      rwa [hL120, hR120] at hpow120
    have hmdiv125 : ((P.m / radical P.m : ℕ) : ℝ) ^ 125 < K (1 / 24) ^ 240 * X ^ 62 :=
      lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_div_le_uv 125) huv125
    exact ⟨hparam_uv, huv35, huv125, hmdiv125⟩

/-- **[Bloc 2 — T4]** Bornes *abc* dédiées sur les deux demi-équations du régime `5 ≤ P.α` :
- branche B (`P.p ^ k + 1 = 2 * sB * y ^ 2`) : bornes paramétriques sur `y` et `sB`, puis
  `P.p ^ P.α < 2187 ^ 6 * K (1 / 6) ^ 72 * sB ^ 42` ;
- branche A (`σ 1 (P.p ^ (k - 1)) = sA * x ^ 2`) : borne paramétrique sur `x` (tous `5 ≤ P.α`),
  puis pour `9 ≤ P.α`, `P.p ^ P.α < K (1 / 8) ^ 80 * sA ^ 45`. -/
theorem alpha_ge_five_half_equations_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (y : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) ∧
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) ∧
      (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ (k + 7) ∧
      (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 ∧
      ((P.p ^ k : ℕ) : ℝ) < (2187 : ℝ) ^ 3 * K (1 / 6) ^ 36 * (sB : ℝ) ^ 21 ∧
      ((P.p ^ P.α : ℕ) : ℝ) < (2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * (sB : ℝ) ^ 42) ∧
    (∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (x : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε)) ∧
      (9 ≤ P.α →
        (∀ ε : ℝ, 0 < ε →
          (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (3 + 3 * ε)) < K ε ^ 2 * (sA : ℝ) ^ (1 + ε)) ∧
        (P.p : ℝ) ^ (7 * k - 27) < K (1 / 8) ^ 16 * (sA : ℝ) ^ 9 ∧
        ((P.p ^ k : ℕ) : ℝ) ^ 8 < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 ∧
        ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45)) := by
  intro k
  have hp5 : 5 ≤ P.p := hp5_rlt P
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk3 : 3 ≤ k := by omega
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hpk_ge3 : 3 ≤ P.p ^ k := by
    calc
      3 ≤ P.p := by omega
      _ = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ k := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
  constructor
  · intro sB y hsB_pos hy_pos hB_eq
    set R_B : ℕ := 2 * P.p * sB * y
    have hRB_pos : 0 < R_B :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
    have hradB_le : radical (1 * P.p ^ k * (2 * sB * y ^ 2)) ≤ R_B := by
      refine radical_le_of_primeFactors_dvd hRB_pos fun q hq ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 1 * P.p ^ k * (2 * sB * y ^ 2) := Nat.dvd_of_mem_primeFactors hq
      rw [one_mul] at hq_dvd
      rcases hq_prime.dvd_mul.mp hq_dvd with hpk | hright
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hpk) 2) sB) y
      · rcases hq_prime.dvd_mul.mp hright with h2sB | hy2
        · rcases hq_prime.dvd_mul.mp h2sB with h2 | hsB
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 P.p) sB) y
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsB (2 * P.p)) y
        · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hy2) _
    have hRB_sq_lt : R_B ^ 2 < 3 * P.p ^ (k + 2) * sB := by
      have h2pk1 : 2 * (P.p ^ k + 1) < 3 * P.p ^ k := by omega
      have hfac_pos : 0 < P.p ^ 2 * sB := Nat.mul_pos (pow_pos P.hp_prime.pos 2) hsB_pos
      have hpow : P.p ^ 2 * P.p ^ k = P.p ^ (k + 2) := by rw [← pow_add]; congr 1; omega
      calc
        R_B ^ 2 = (P.p ^ 2 * sB) * (2 * (2 * sB * y ^ 2)) := by dsimp only [R_B]; ring
        _ = (P.p ^ 2 * sB) * (2 * (P.p ^ k + 1)) := by rw [← hB_eq]
        _ < (P.p ^ 2 * sB) * (3 * P.p ^ k) := Nat.mul_lt_mul_of_pos_left h2pk1 hfac_pos
        _ = 3 * (P.p ^ 2 * P.p ^ k) * sB := by ring
        _ = 3 * P.p ^ (k + 2) * sB := by rw [hpow]
    have hparamB : ∀ ε : ℝ, 0 < ε →
        (y : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) ∧
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε) := by
      intro ε hε
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
      have heq_abc : 1 + P.p ^ k = 2 * sB * y ^ 2 := by omega
      have habc := hABC_ineq 1 (P.p ^ k) (2 * sB * y ^ 2) Nat.zero_lt_one
        (pow_pos P.hp_prime.pos k) heq_abc (Nat.coprime_one_left _)
      have hstep : ((2 * sB * y ^ 2 : ℕ) : ℝ) < K ε * (R_B : ℝ) ^ (1 + ε) := by
        have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hradB_le)
          (by linarith : (0 : ℝ) ≤ 1 + ε)
        exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
      have hy_rpos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
      have h2sBy2_rpos : (0 : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hsB_pos) (pow_pos hy_pos 2))
      have hy_bound :
          (y : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) := by
        have hyRB_eq : (y : ℝ) * (R_B : ℝ) = (P.p : ℝ) * ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
          dsimp only [R_B]
          push_cast
          ring
        have h2sBy2_lt : ((2 * sB * y ^ 2 : ℕ) : ℝ) < 2 * (P.p : ℝ) ^ k := by
          have hnat : 2 * sB * y ^ 2 < 2 * P.p ^ k := by omega
          have hcast : ((2 * sB * y ^ 2 : ℕ) : ℝ) < ((2 * P.p ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
        have h2sBy2_rpow : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ ε < (2 : ℝ) ^ ε * (P.p : ℝ) ^ ((k : ℝ) * ε) := by
          have hlt := Real.rpow_lt_rpow h2sBy2_rpos.le h2sBy2_lt hε
          rwa [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (P.p : ℝ) k, ← Real.rpow_mul hp_rpos.le] at hlt
        have hp_add : (P.p : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((k : ℝ) * ε) =
            (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) := by
          rw [← Real.rpow_add hp_rpos]
          congr 1
          push_cast
          ring
        have hcomb :
            (y : ℝ) ^ (1 + ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) <
              (K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε)) *
                ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
          calc
            (y : ℝ) ^ (1 + ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ)
              < (y : ℝ) ^ (1 + ε) * (K ε * (R_B : ℝ) ^ (1 + ε)) :=
                mul_lt_mul_of_pos_left hstep (Real.rpow_pos_of_pos hy_rpos _)
            _ = K ε * ((y : ℝ) * (R_B : ℝ)) ^ (1 + ε) := by
                rw [Real.mul_rpow hy_rpos.le (Nat.cast_nonneg R_B)]
                ring
            _ = K ε * ((P.p : ℝ) ^ (1 + ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε)) := by
                rw [hyRB_eq, Real.mul_rpow hp_rpos.le h2sBy2_rpos.le]
            _ = K ε * (P.p : ℝ) ^ (1 + ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ ε *
                  ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
                rw [Real.rpow_add h2sBy2_rpos, Real.rpow_one]
                ring
            _ < K ε * (P.p : ℝ) ^ (1 + ε) * ((2 : ℝ) ^ ε * (P.p : ℝ) ^ ((k : ℝ) * ε)) *
                  ((2 * sB * y ^ 2 : ℕ) : ℝ) :=
                mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_left h2sBy2_rpow (by positivity)) h2sBy2_rpos
            _ = (K ε * (2 : ℝ) ^ ε * ((P.p : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((k : ℝ) * ε))) *
                  ((2 * sB * y ^ 2 : ℕ) : ℝ) := by ring
            _ = (K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε)) *
                  ((2 * sB * y ^ 2 : ℕ) : ℝ) := by rw [hp_add]
        exact lt_of_mul_lt_mul_right hcomb h2sBy2_rpos.le
      have hsB_bound :
          (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) <
            K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε) := by
        have hpk_lt : (P.p : ℝ) ^ k < K ε * (R_B : ℝ) ^ (1 + ε) := by
          have h1 : (P.p : ℝ) ^ k < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
            have hnat : P.p ^ k < 2 * sB * y ^ 2 := by omega
            have hcast : ((P.p ^ k : ℕ) : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            rwa [Nat.cast_pow] at hcast
          exact lt_trans h1 hstep
        have hsq := pow_lt_pow_left₀ hpk_lt (by positivity) (by decide : 2 ≠ 0)
        have hL2 : ((P.p : ℝ) ^ k) ^ 2 = (P.p : ℝ) ^ (2 * k) := by
          rw [← pow_mul, mul_comm]
        have hR2 : ((R_B : ℝ) ^ (1 + ε)) ^ (2 : ℕ) = ((R_B : ℝ) ^ 2) ^ (1 + ε) := by
          rw [← Real.rpow_natCast ((R_B : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (Nat.cast_nonneg R_B),
            ← Real.rpow_natCast (R_B : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg R_B), mul_comm (1 + ε)]
        rw [hL2, mul_pow, hR2] at hsq
        have hRB2_r : (R_B : ℝ) ^ 2 < 3 * (P.p : ℝ) ^ (k + 2) * (sB : ℝ) := by
          have hcast : ((R_B ^ 2 : ℕ) : ℝ) < ((3 * P.p ^ (k + 2) * sB : ℕ) : ℝ) := by
            exact_mod_cast hRB_sq_lt
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
        have hRB2_rpow :
            ((R_B : ℝ) ^ 2) ^ (1 + ε) <
              (3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) * (sB : ℝ) ^ (1 + ε) := by
          have hlt := Real.rpow_lt_rpow (sq_nonneg _) hRB2_r (by linarith : (0 : ℝ) < 1 + ε)
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg sB),
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (P.p : ℝ) (k + 2), ← Real.rpow_mul hp_rpos.le] at hlt
          exact hlt
        have hsplit : (P.p : ℝ) ^ (2 * k) =
            (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
              (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by
          rw [← Real.rpow_natCast (P.p : ℝ) (2 * k), ← Real.rpow_add hp_rpos]
          congr 1
          push_cast
          ring
        have hcomb :
            (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
                (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) <
              (K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) *
                (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by
          calc
            (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (2 + 2 * ε)) *
                (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε))
              = (P.p : ℝ) ^ (2 * k) := hsplit.symm
            _ < K ε ^ 2 * ((R_B : ℝ) ^ 2) ^ (1 + ε) := hsq
            _ < K ε ^ 2 * ((3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) *
                  (sB : ℝ) ^ (1 + ε)) := mul_lt_mul_of_pos_left hRB2_rpow (pow_pos hK_pos 2)
            _ = (K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (sB : ℝ) ^ (1 + ε)) *
                  (P.p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
        exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hp_rpos _).le
      exact ⟨hy_bound, hsB_bound⟩
    have hy7 : (y : ℝ) ^ 7 < 2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ (k + 7) := by
      have h1 := (hparamB (1 / 6) (by norm_num)).1
      have hpow6 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 6 ≠ 0)
      have hL6 : ((y : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (6 : ℕ) = (y : ℝ) ^ 7 := by
        rw [← Real.rpow_natCast ((y : ℝ) ^ _) 6, ← Real.rpow_mul (Nat.cast_nonneg y)]
        have h7 : (1 + (1 / 6 : ℝ)) * (6 : ℕ) = (7 : ℕ) := by norm_num
        rw [h7, Real.rpow_natCast]
      have hR6 :
          (K (1 / 6) * (2 : ℝ) ^ (1 / 6 : ℝ) *
            (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * (1 / 6 : ℝ))) ^ (6 : ℕ) =
            2 * K (1 / 6) ^ 6 * (P.p : ℝ) ^ (k + 7) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 6 : ℝ)) 6,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((P.p : ℝ) ^ _) 6,
          ← Real.rpow_mul hp_rpos.le]
        have h1' : (1 / 6 : ℝ) * (6 : ℕ) = (1 : ℕ) := by norm_num
        have hk7 : (1 + ((k + 1 : ℕ) : ℝ) * (1 / 6 : ℝ)) * (6 : ℕ) = ((k + 7 : ℕ) : ℝ) := by
          push_cast; ring
        rw [h1', Real.rpow_natCast, pow_one, hk7, Real.rpow_natCast]
        ring
      rwa [hL6, hR6] at hpow6
    have hp5k : (P.p : ℝ) ^ (5 * k - 14) < 2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
      have h1 := (hparamB (1 / 6) (by norm_num)).2
      have hpow6 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 6 ≠ 0)
      have hL6 : ((P.p : ℝ) ^ ((1 - (1 / 6 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 6 : ℝ)))) ^ (6 : ℕ) =
          (P.p : ℝ) ^ (5 * k - 14) := by
        rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 6, ← Real.rpow_mul hp_rpos.le]
        have hexp : ((1 - (1 / 6 : ℝ)) * (k : ℝ) - (2 + 2 * (1 / 6 : ℝ))) * (6 : ℕ) =
            ((5 * k - 14 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 14 ≤ 5 * k)]
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      have hR6 :
          (K (1 / 6) ^ 2 * (3 : ℝ) ^ (1 + (1 / 6 : ℝ)) * (sB : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ (6 : ℕ) =
            2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((3 : ℝ) ^ _) 6,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((sB : ℝ) ^ _) 6,
          ← Real.rpow_mul (Nat.cast_nonneg sB)]
        have h7 : (1 + (1 / 6 : ℝ)) * (6 : ℕ) = (7 : ℕ) := by norm_num
        rw [h7, Real.rpow_natCast, Real.rpow_natCast]
        have h37 : (3 : ℝ) ^ 7 = 2187 := by norm_num
        rw [h37]
        ring
      rwa [hL6, hR6] at hpow6
    have hpk_bound : ((P.p ^ k : ℕ) : ℝ) < (2187 : ℝ) ^ 3 * K (1 / 6) ^ 36 * (sB : ℝ) ^ 21 := by
      have hcube := pow_lt_pow_left₀ hp5k (by positivity) (by decide : 3 ≠ 0)
      have hle : ((P.p ^ k : ℕ) : ℝ) ≤ ((P.p : ℝ) ^ (5 * k - 14)) ^ 3 := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : (2187 * K (1 / 6) ^ 12 * (sB : ℝ) ^ 7) ^ 3 =
          (2187 : ℝ) ^ 3 * K (1 / 6) ^ 36 * (sB : ℝ) ^ 21 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [hR] at hcube
      exact lt_of_le_of_lt hle hcube
    have hpα_bound : ((P.p ^ P.α : ℕ) : ℝ) < (2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * (sB : ℝ) ^ 42 := by
      have hsq := pow_lt_pow_left₀ hpk_bound (by positivity) (by decide : 2 ≠ 0)
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ k : ℕ) : ℝ) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR : ((2187 : ℝ) ^ 3 * K (1 / 6) ^ 36 * (sB : ℝ) ^ 21) ^ 2 =
          (2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * (sB : ℝ) ^ 42 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [hR] at hsq
      exact lt_of_le_of_lt hle hsq
    exact ⟨hparamB, hy7, hp5k, hpk_bound, hpα_bound⟩
  · intro sA x hsA_pos hx_pos hA_eq
    have hgeom : 1 + (P.p - 1) * sA * x ^ 2 = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rw [hsub, hA_eq, ← mul_assoc] at h
      exact h
    set R_A : ℕ := P.p * (P.p - 1) * sA * x
    have hRA_pos : 0 < R_A :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P.hp_prime.pos (by omega)) hsA_pos) hx_pos
    have hradA_le : radical (1 * ((P.p - 1) * sA * x ^ 2) * P.p ^ k) ≤ R_A := by
      refine radical_le_of_primeFactors_dvd hRA_pos fun q hq ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 1 * ((P.p - 1) * sA * x ^ 2) * P.p ^ k := Nat.dvd_of_mem_primeFactors hq
      rw [one_mul] at hq_dvd
      rcases hq_prime.dvd_mul.mp hq_dvd with hleft | hpk
      · rcases hq_prime.dvd_mul.mp hleft with hleft | hx2
        · rcases hq_prime.dvd_mul.mp hleft with hp1 | hsA
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1 P.p) sA) x
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hsA _) x
        · exact dvd_mul_of_dvd_right (hq_prime.dvd_of_dvd_pow hx2) _
      · exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hq_prime.dvd_of_dvd_pow hpk) _) sA) x
    have hstepA : ∀ ε : ℝ, 0 < ε → (P.p : ℝ) ^ k < K ε * (R_A : ℝ) ^ (1 + ε) := by
      intro ε hε
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
      have hb_pos : 0 < (P.p - 1) * sA * x ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by omega) hsA_pos) (pow_pos hx_pos 2)
      have habc := hABC_ineq 1 ((P.p - 1) * sA * x ^ 2) (P.p ^ k) Nat.zero_lt_one hb_pos hgeom
        (Nat.coprime_one_left _)
      rw [Nat.cast_pow] at habc
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hradA_le)
        (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
    have hx_param : ∀ ε : ℝ, 0 < ε →
        (x : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) := by
      intro ε hε
      have hK_pos : 0 < K ε := (hABC ε hε).1
      have h1 := hstepA ε hε
      have hx_rpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
      have hxRA_nat : x * R_A < P.p ^ (k + 1) := by
        have hlt : (P.p - 1) * sA * x ^ 2 < P.p ^ k := by omega
        calc
          x * R_A = P.p * ((P.p - 1) * sA * x ^ 2) := by dsimp only [R_A]; ring
          _ < P.p * P.p ^ k := Nat.mul_lt_mul_of_pos_left hlt P.hp_prime.pos
          _ = P.p ^ (k + 1) := by rw [← pow_succ']
      have hxRA_r : (x : ℝ) * (R_A : ℝ) < (P.p : ℝ) ^ (k + 1) := by
        have hcast : ((x * R_A : ℕ) : ℝ) < ((P.p ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hxRA_nat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hxRA_rpow : ((x : ℝ) * (R_A : ℝ)) ^ (1 + ε) <
          (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) * (P.p : ℝ) ^ k := by
        have hlt := Real.rpow_lt_rpow (by positivity) hxRA_r (by linarith : (0 : ℝ) < 1 + ε)
        rw [← Real.rpow_natCast (P.p : ℝ) (k + 1), ← Real.rpow_mul hp_rpos.le] at hlt
        rw [← Real.rpow_natCast (P.p : ℝ) k, ← Real.rpow_add hp_rpos]
        have hexp : ((k + 1 : ℕ) : ℝ) * (1 + ε) =
            (1 + ((k + 1 : ℕ) : ℝ) * ε) + (k : ℝ) := by push_cast; ring
        rwa [hexp] at hlt
      have hcomb :
          (x : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ k <
            (K ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε)) * (P.p : ℝ) ^ k := by
        calc
          (x : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ k
            < (x : ℝ) ^ (1 + ε) * (K ε * (R_A : ℝ) ^ (1 + ε)) :=
              mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hx_rpos _)
          _ = K ε * ((x : ℝ) * (R_A : ℝ)) ^ (1 + ε) := by
              rw [Real.mul_rpow hx_rpos.le (Nat.cast_nonneg R_A)]
              ring
          _ < K ε * ((P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε) * (P.p : ℝ) ^ k) :=
              mul_lt_mul_of_pos_left hxRA_rpow hK_pos
          _ = (K ε * (P.p : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) * ε)) * (P.p : ℝ) ^ k := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    refine ⟨hx_param, fun hα9 ↦ ?_⟩
    have hk5 : 5 ≤ k := by omega
    have hRA2_nat : R_A ^ 2 < P.p ^ (k + 3) * sA := by
      have hlt : (P.p - 1) * sA * x ^ 2 < P.p ^ k := by omega
      have hfac_pos : 0 < P.p ^ 2 * (P.p - 1) * sA :=
        Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (by omega)) hsA_pos
      have hpow : P.p ^ 2 * P.p * P.p ^ k = P.p ^ (k + 3) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      calc
        R_A ^ 2 = (P.p ^ 2 * (P.p - 1) * sA) * ((P.p - 1) * sA * x ^ 2) := by
            dsimp only [R_A]; ring
        _ < (P.p ^ 2 * (P.p - 1) * sA) * P.p ^ k := Nat.mul_lt_mul_of_pos_left hlt hfac_pos
        _ ≤ (P.p ^ 2 * P.p * sA) * P.p ^ k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right sA (Nat.mul_le_mul_left _ (Nat.sub_le P.p 1)))
        _ = (P.p ^ 2 * P.p * P.p ^ k) * sA := by ring
        _ = P.p ^ (k + 3) * sA := by rw [hpow]
    have hsA_param : ∀ ε : ℝ, 0 < ε →
        (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (3 + 3 * ε)) < K ε ^ 2 * (sA : ℝ) ^ (1 + ε) := by
      intro ε hε
      have hK_pos : 0 < K ε := (hABC ε hε).1
      have hsq := pow_lt_pow_left₀ (hstepA ε hε) (by positivity) (by decide : 2 ≠ 0)
      have hL2 : ((P.p : ℝ) ^ k) ^ 2 = (P.p : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have hR2 : ((R_A : ℝ) ^ (1 + ε)) ^ (2 : ℕ) = ((R_A : ℝ) ^ 2) ^ (1 + ε) := by
        rw [← Real.rpow_natCast ((R_A : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (Nat.cast_nonneg R_A),
          ← Real.rpow_natCast (R_A : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg R_A), mul_comm (1 + ε)]
      rw [hL2, mul_pow, hR2] at hsq
      have hRA2_r : (R_A : ℝ) ^ 2 < (P.p : ℝ) ^ (k + 3) * (sA : ℝ) := by
        have hcast : ((R_A ^ 2 : ℕ) : ℝ) < ((P.p ^ (k + 3) * sA : ℕ) : ℝ) := by
          exact_mod_cast hRA2_nat
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hRA2_rpow : ((R_A : ℝ) ^ 2) ^ (1 + ε) <
          (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) * (sA : ℝ) ^ (1 + ε) := by
        have hlt := Real.rpow_lt_rpow (sq_nonneg _) hRA2_r (by linarith : (0 : ℝ) < 1 + ε)
        rwa [Real.mul_rpow (by positivity) (Nat.cast_nonneg sA),
          ← Real.rpow_natCast (P.p : ℝ) (k + 3), ← Real.rpow_mul hp_rpos.le] at hlt
      have hsplit : (P.p : ℝ) ^ (2 * k) =
          (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (3 + 3 * ε)) *
            (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) := by
        rw [← Real.rpow_natCast (P.p : ℝ) (2 * k), ← Real.rpow_add hp_rpos]
        congr 1
        push_cast
        ring
      have hcomb :
          (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (3 + 3 * ε)) *
              (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) <
            (K ε ^ 2 * (sA : ℝ) ^ (1 + ε)) *
              (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) := by
        calc
          (P.p : ℝ) ^ ((1 - ε) * (k : ℝ) - (3 + 3 * ε)) *
              (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε))
            = (P.p : ℝ) ^ (2 * k) := hsplit.symm
          _ < K ε ^ 2 * ((R_A : ℝ) ^ 2) ^ (1 + ε) := hsq
          _ < K ε ^ 2 * ((P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) * (sA : ℝ) ^ (1 + ε)) :=
              mul_lt_mul_of_pos_left hRA2_rpow (pow_pos hK_pos 2)
          _ = (K ε ^ 2 * (sA : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (((k + 3 : ℕ) : ℝ) * (1 + ε)) := by
              ring
      exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hp_rpos _).le
    have hp7k : (P.p : ℝ) ^ (7 * k - 27) < K (1 / 8) ^ 16 * (sA : ℝ) ^ 9 := by
      have h1 := hsA_param (1 / 8) (by norm_num)
      have hpow8 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 8 ≠ 0)
      have hL8 : ((P.p : ℝ) ^ ((1 - (1 / 8 : ℝ)) * (k : ℝ) - (3 + 3 * (1 / 8 : ℝ)))) ^ (8 : ℕ) =
          (P.p : ℝ) ^ (7 * k - 27) := by
        rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 8, ← Real.rpow_mul hp_rpos.le]
        have hexp : ((1 - (1 / 8 : ℝ)) * (k : ℝ) - (3 + 3 * (1 / 8 : ℝ))) * (8 : ℕ) =
            ((7 * k - 27 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 27 ≤ 7 * k)]
          push_cast
          ring
        rw [hexp, Real.rpow_natCast]
      have hR8 : (K (1 / 8) ^ 2 * (sA : ℝ) ^ (1 + (1 / 8 : ℝ))) ^ (8 : ℕ) =
          K (1 / 8) ^ 16 * (sA : ℝ) ^ 9 := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((sA : ℝ) ^ _) 8,
          ← Real.rpow_mul (Nat.cast_nonneg sA)]
        have h9 : (1 + (1 / 8 : ℝ)) * (8 : ℕ) = (9 : ℕ) := by norm_num
        rw [h9, Real.rpow_natCast]
      rwa [hL8, hR8] at hpow8
    have hpk8 : ((P.p ^ k : ℕ) : ℝ) ^ 8 < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 := by
      have hpow5 := pow_lt_pow_left₀ hp7k (by positivity) (by decide : 5 ≠ 0)
      have hle : ((P.p ^ k : ℕ) : ℝ) ^ 8 ≤ ((P.p : ℝ) ^ (7 * k - 27)) ^ 5 := by
        rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      have hR5 : (K (1 / 8) ^ 16 * (sA : ℝ) ^ 9) ^ 5 = K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [hR5] at hpow5
      exact lt_of_le_of_lt hle hpow5
    have hpα4 : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ^ 4 ≤ ((P.p ^ k : ℕ) : ℝ) ^ 8 := by
        rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hp_ge1 (by omega)
      exact lt_of_le_of_lt hle hpk8
    have hpα1 : ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * (sA : ℝ) ^ 45 := by
      have hle : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
        have hge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) := Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)
        calc
          ((P.p ^ P.α : ℕ) : ℝ) = ((P.p ^ P.α : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := pow_le_pow_right₀ hge1 (by decide)
      exact lt_of_le_of_lt hle hpα4
    exact ⟨hsA_param, hp7k, hpk8, hpα4, hpα1⟩

private theorem half_bounded_sB_sA_finite_core_rlt (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (S : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∧
        t = (P.p, P.α, P.s, P.v)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S)}.Finite ∧
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        9 ≤ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∧
        t = (P.p, P.α, P.s, P.v)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      9 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)}.Finite := by
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  obtain ⟨B_B, hB_B⟩ := exists_nat_gt ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42)
  obtain ⟨B_A, hB_A⟩ := exists_nat_gt (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45)
  have htuple_of_bound : ∀ (B : ℕ) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
      (P : OddPerfectParams n), 5 ≤ P.α → P.p ^ P.α < B →
      (P.p, P.α, P.s, P.v) ∈
        (Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B :
          Finset (ℕ × ℕ × ℕ × ℕ)) := by
    intro B n hodd hperf P hα5 hpα_lt
    have hp_lt : P.p < B :=
      lt_of_le_of_lt (by
        calc P.p = P.p ^ 1 := (pow_one P.p).symm
          _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)) hpα_lt
    have hα_lt : P.α < B := lt_trans (Nat.lt_pow_self P.hp_prime.one_lt) hpα_lt
    have hstruct := alpha_ge_five_s_arith_structure n hodd hperf P hα5
    have hs_lt : P.s < B := lt_trans hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpα_lt
    have hv_lt : P.v < B := by
      have hv_le : P.v ≤ P.s * P.v ^ 2 := by
        have hv_v2 : P.v ≤ P.v ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right P.v P.hv_pos
        exact le_trans hv_v2 (Nat.le_mul_of_pos_left (P.v ^ 2) P.hs_pos)
      exact lt_trans (lt_of_le_of_lt hv_le hstruct.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hpα_lt
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    exact ⟨hp_lt, hα_lt, hs_lt, hv_lt⟩
  have hbound_B : ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α →
      (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) →
      P.p ^ P.α < B_B := by
    rintro n P hα5 ⟨sB, y, hsB_pos, hy_pos, hB_eq, hsB_le⟩
    have hlt := ((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).1 sB y hsB_pos hy_pos
      hB_eq).2.2.2.2
    have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hsB_le (le_max_left S 1)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 42
    exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hlt
      (mul_le_mul_of_nonneg_left hpow (by positivity))) hB_B)
  have hbound_A : ∀ (n : ℕ) (P : OddPerfectParams n), 9 ≤ P.α →
      (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧ σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) →
      P.p ^ P.α < B_A := by
    rintro n P hα9 ⟨sA, x, hsA_pos, hx_pos, hA_eq, hsA_le⟩
    have hlt := (((alpha_ge_five_half_equations_abc_bounds K hABC n P (by omega)).2 sA x hsA_pos
      hx_pos hA_eq).2 hα9).2.2.2.2
    have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hsA_le (le_max_left S 1)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 45
    exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hlt
      (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK8_pos.le 80))) hB_A)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((Finset.range B_B ×ˢ Finset.range B_B ×ˢ Finset.range B_B ×ˢ Finset.range B_B :
        Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
    rintro t ⟨n, hodd, hperf, P, hα5, hB_ex, rfl⟩
    exact htuple_of_bound B_B n hodd hperf P hα5 (hbound_B n P hα5 hB_ex)
  · refine (Set.finite_lt_nat (B_B ^ 3)).subset ?_
    rintro n ⟨_, _, P, hα5, hm_lt, hB_ex⟩
    exact lt_trans (n_lt_euler_pow_cube_rlt P hm_lt)
      (Nat.pow_lt_pow_left (hbound_B n P hα5 hB_ex) (by decide : 3 ≠ 0))
  · refine ((Finset.range B_A ×ˢ Finset.range B_A ×ˢ Finset.range B_A ×ˢ Finset.range B_A :
        Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
    rintro t ⟨n, hodd, hperf, P, hα9, hA_ex, rfl⟩
    exact htuple_of_bound B_A n hodd hperf P (by omega) (hbound_A n P hα9 hA_ex)
  · refine (Set.finite_lt_nat (B_A ^ 3)).subset ?_
    rintro n ⟨_, _, P, hα9, hm_lt, hA_ex⟩
    exact lt_trans (n_lt_euler_pow_cube_rlt P hm_lt)
      (Nat.pow_lt_pow_left (hbound_A n P hα9 hA_ex) (by decide : 3 ≠ 0))

/-- **[Bloc 2 — T5]** Finitude unifiée sous chacune des 4 variantes de *abc* (`EffectiveABC`,
`ABC`, `NTermABC`, `BakerExplicitABC`) des quadruplets `(P.p, P.α, P.s, P.v)` et des nombres
parfaits impairs (quand `P.m < P.p ^ P.α`) vérifiant `5 ≤ P.α ∧ sB ≤ S` ou `9 ≤ P.α ∧ sA ≤ S`. -/
theorem alpha_ge_five_half_bounded_sB_and_sA_finite_of_abc (S : ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S)}.Finite ∧
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          9 ≤ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        9 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)}.Finite) ∧
    (ABCConjectureStmt →
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S)}.Finite ∧
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          9 ≤ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        9 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S)}.Finite ∧
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          9 ≤ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        9 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)}.Finite) ∧
    (BakerExplicitABCStmt →
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
            P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S)}.Finite ∧
      {t : ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          9 ≤ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S) ∧
          t = (P.p, P.α, P.s, P.v)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        9 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)}.Finite) := by
  refine ⟨fun K hABC ↦ half_bounded_sB_sA_finite_core_rlt K hABC S, fun hABC ↦ ?_,
    fun K hNT ↦ half_bounded_sB_sA_finite_core_rlt (K 3) (effective_abc_of_nterm_abc K hNT) S,
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_rlt hABC
    exact half_bounded_sB_sA_finite_core_rlt K hEff S
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact half_bounded_sB_sA_finite_core_rlt K hEff S

/-! ### Bloc 3 — Verrou C (`α = 1`, cofacteur `g`), réductions renforcées & filtre anti-*spoof* -/

/-- Cofacteur du générateur d'Euler lorsque `P.α = 1` :
`eulerGeneratorCofactor P q₀ = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p`. -/
@[expose] def eulerGeneratorCofactor {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : ℕ :=
  σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p

/-- **[Bloc 3 — T1 (100 % `ℕ`)]** Structure arithmétique complète du cofacteur
`g = eulerGeneratorCofactor P q₀` lorsque `P.α = 1` et `P.p ∣ σ 1 (q₀ ^ (2 * e₀))` :
`P.p * g = σ 1 (q₀ ^ (2 * e₀))`, parité, coprimalité, `P.index = g * σ 1 (m₀ ^ 2)`,
`3 * g < q₀ ^ (2 * e₀)`, identité `(g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2`,
congruences modulo `4`, équivalence `q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1`, caractérisation de `g = 1` et
conséquences renforcées (primalité de `2 * e₀ + 1`, congruence modulo `16` et `8 ∣ e₀`). -/
theorem alpha_one_euler_generator_cofactor_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let m₀ := nonGeneratorPart P q₀
    0 < g ∧ P.p * g = σ 1 (q₀ ^ (2 * e₀)) ∧ Odd g ∧ Nat.Coprime g q₀ ∧
    P.index = g * σ 1 (m₀ ^ 2) ∧ g ∣ P.index ∧ g ∣ σ 1 (q₀ ^ (2 * e₀)) ∧
    3 * g < q₀ ^ (2 * e₀) ∧
    1 ≤ g * (q₀ - 1) - 1 ∧
    (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 ∧
    (q₀ % 4 = 1 → g % 4 = (2 * e₀ + 1) % 4) ∧
    (q₀ % 4 = 3 → g % 4 = 1) ∧
    (q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1) ∧
    (¬ (q₀ ∣ g + 1) → ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v)) ∧
    ((q₀ ∣ P.s ∨ q₀ ∣ P.v) → 2 * q₀ ∣ g + 1) ∧
    (g = 1 ↔ P.index = σ 1 (m₀ ^ 2)) ∧
    (P.m < P.p → g = 1) ∧
    (g = 1 →
      P.p = σ 1 (q₀ ^ (2 * e₀)) ∧ (2 * e₀ + 1).Prime ∧
      ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
      (q₀ % 4 = 1 → 2 ∣ e₀ ∧ 2 ≤ e₀) ∧
      (P.s = 1 → P.p % 16 = 1 ∧ (q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀))) := by
  intro e₀ g m₀
  have hp5 : 5 ≤ P.p := hp5_rlt P
  have hm_pos : 0 < P.m := m_pos_rlt P
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_prime.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_rlt hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hσq₀_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_prime]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_prime.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0, mul_zero] at hpg
    omega
  have hσq₀_odd : Odd (σ 1 (q₀ ^ (2 * e₀))) := by
    have hq4 : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by have := Nat.odd_iff.mp hq₀_odd; omega
    have hmod := sigma_even_prime_pow_mod_four_rlt hq₀_prime e₀
    rw [Nat.odd_iff]
    rcases hq4 with h1 | h3
    · have := hmod.1 h1; omega
    · have := hmod.2 h3; omega
  have hg_dvd_σq₀ : g ∣ σ 1 (q₀ ^ (2 * e₀)) := ⟨P.p, by rw [← hpg, mul_comm]⟩
  have hg_odd : Odd g := odd_of_dvd_odd_rlt hσq₀_odd hg_dvd_σq₀
  have hcop_gq₀ : Nat.Coprime g q₀ :=
    ((coprime_prime_sigma_one_prime_pow hq₀_prime (2 * e₀)).symm).coprime_dvd_left hg_dvd_σq₀
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _, _, _, _, _, hm₀_sq_lt_σm₀, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hσm₀_pos : 0 < σ 1 (m₀ ^ 2) := lt_trans (pow_pos hm₀_pos 2) hm₀_sq_lt_σm₀
  have hd_eq : P.index = g * σ 1 (m₀ ^ 2) := by
    have hm2_eq : P.m ^ 2 = m₀ ^ 2 * q₀ ^ (2 * e₀) := by
      rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
    have hcop_sq : Nat.Coprime (m₀ ^ 2) (q₀ ^ (2 * e₀)) :=
      (hcop_q₀_m₀.symm.pow_left 2).pow_right (2 * e₀)
    have hmul : P.p * P.index = P.p * (g * σ 1 (m₀ ^ 2)) := by
      calc
        P.p * P.index = P.p ^ P.α * (P.s * P.u ^ 2) := by rw [hα1, pow_one]
        _ = σ 1 (P.m ^ 2) := by rw [P.hsigma_m]; ring
        _ = σ 1 (m₀ ^ 2 * q₀ ^ (2 * e₀)) := by rw [hm2_eq]
        _ = σ 1 (m₀ ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := isMultiplicative_sigma.map_mul_of_coprime hcop_sq
        _ = σ 1 (m₀ ^ 2) * (P.p * g) := by rw [hpg]
        _ = P.p * (g * σ 1 (m₀ ^ 2)) := by ring
    exact Nat.mul_left_cancel P.hp_prime.pos hmul
  have hg_dvd_d : g ∣ P.index := ⟨σ 1 (m₀ ^ 2), hd_eq⟩
  have h3g_lt : 3 * g < q₀ ^ (2 * e₀) := by
    have hpred := pred_mul_sigma_one_prime_pow_lt hq₀_prime (2 * e₀)
    have h5le : (q₀ - 1) * (5 * g) ≤ (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := by
      rw [← hpg]
      exact Nat.mul_le_mul_left (q₀ - 1) (Nat.mul_le_mul_right g hp5)
    have h3q_le : 3 * q₀ ≤ 5 * (q₀ - 1) := by omega
    have hmul : (5 * (q₀ - 1)) * (3 * g) < (5 * (q₀ - 1)) * q₀ ^ (2 * e₀) := by
      calc
        (5 * (q₀ - 1)) * (3 * g) = 3 * ((q₀ - 1) * (5 * g)) := by ring
        _ ≤ 3 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * e₀))) := Nat.mul_le_mul_left 3 h5le
        _ < 3 * (q₀ * q₀ ^ (2 * e₀)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (3 * q₀) * q₀ ^ (2 * e₀) := by ring
        _ ≤ (5 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ h3q_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hgq1_ge2 : 2 ≤ g * (q₀ - 1) := by
    calc
      2 = 1 * 2 := by decide
      _ ≤ g * (q₀ - 1) := Nat.mul_le_mul hg_pos (by omega)
  have hsub_ge1 : 1 ≤ g * (q₀ - 1) - 1 := by omega
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hident : (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by
    have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ (2 * e₀ + 1) :=
      one_add_pred_mul_sigma_one_prime_pow hq₀_prime (2 * e₀)
    have hsub : (g * (q₀ - 1) - 1) + 1 = g * (q₀ - 1) := Nat.sub_add_cancel (by omega)
    calc
      (g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1)
        = (g * (q₀ - 1) - 1) + (1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀))) := by rw [← hgeom]
      _ = ((g * (q₀ - 1) - 1) + 1) + (q₀ - 1) * (P.p * g) := by rw [← hpg]; ring
      _ = g * (q₀ - 1) + (q₀ - 1) * (P.p * g) := by rw [hsub]
      _ = g * (q₀ - 1) * (P.p + 1) := by ring
      _ = g * (q₀ - 1) * (2 * P.s * P.v ^ 2) := by rw [hp1_eq]
      _ = 2 * g * (q₀ - 1) * P.s * P.v ^ 2 := by ring
  have hg_mod4_eq : g % 4 = σ 1 (q₀ ^ (2 * e₀)) % 4 := by
    rw [← hpg, Nat.mul_mod, P.hp4, one_mul, Nat.mod_mod]
  have hmod1 : q₀ % 4 = 1 → g % 4 = (2 * e₀ + 1) % 4 := fun hq1 ↦ by
    rw [hg_mod4_eq]
    exact (sigma_even_prime_pow_mod_four_rlt hq₀_prime e₀).1 hq1
  have hmod3 : q₀ % 4 = 3 → g % 4 = 1 := fun hq3 ↦ by
    rw [hg_mod4_eq]
    exact (sigma_even_prime_pow_mod_four_rlt hq₀_prime e₀).2 hq3
  have hdvd_iff : q₀ ∣ P.p + 1 ↔ q₀ ∣ g + 1 := by
    have hmul_eq : (P.p + 1) * g =
        (g + 1) + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i := by
      have hσ_split : σ 1 (q₀ ^ (2 * e₀)) = 1 + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i := by
        rw [sigma_one_prime_pow hq₀_prime, Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      calc
        (P.p + 1) * g = P.p * g + g := by ring
        _ = σ 1 (q₀ ^ (2 * e₀)) + g := by rw [hpg]
        _ = (1 + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i) + g := by rw [hσ_split]
        _ = (g + 1) + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i := by ring
    constructor
    · intro hqp1
      have h1 : q₀ ∣ (g + 1) + q₀ * ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i := by
        rw [← hmul_eq]
        exact dvd_mul_of_dvd_left hqp1 g
      exact (Nat.dvd_add_left (dvd_mul_right q₀ _)).mp h1
    · intro hqg1
      have h1 : q₀ ∣ (P.p + 1) * g := by
        rw [hmul_eq]
        exact dvd_add hqg1 (dvd_mul_right q₀ _)
      exact hcop_gq₀.symm.dvd_of_dvd_mul_right h1
  have hndvd_sv : ¬ (q₀ ∣ g + 1) → ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) := by
    intro hng
    have hnp1 : ¬ (q₀ ∣ P.p + 1) := fun h ↦ hng (hdvd_iff.mp h)
    refine ⟨fun hs ↦ hnp1 ?_, fun hv ↦ hnp1 ?_⟩
    · rw [hp1_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs 2) _
    · rw [hp1_eq]; exact dvd_mul_of_dvd_right (dvd_pow hv (by decide)) _
  have h2q₀_dvd : (q₀ ∣ P.s ∨ q₀ ∣ P.v) → 2 * q₀ ∣ g + 1 := by
    intro hsv
    have hqp1 : q₀ ∣ P.p + 1 := by
      rw [hp1_eq]
      rcases hsv with hs | hv
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs 2) _
      · exact dvd_mul_of_dvd_right (dvd_pow hv (by decide)) _
    have hqg1 : q₀ ∣ g + 1 := hdvd_iff.mp hqp1
    have h2g1 : 2 ∣ g + 1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hg_odd; omega)
    have hcop2q₀ : Nat.Coprime 2 q₀ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦
        (Nat.not_even_iff_odd.mpr hq₀_odd) (even_iff_two_dvd.mpr h2)
    exact hcop2q₀.mul_dvd_of_dvd_of_dvd h2g1 hqg1
  have hg1_iff : g = 1 ↔ P.index = σ 1 (m₀ ^ 2) := by
    rw [hd_eq]
    constructor
    · intro hg1; rw [hg1, one_mul]
    · intro heq
      have hmul : g * σ 1 (m₀ ^ 2) = 1 * σ 1 (m₀ ^ 2) := by rwa [one_mul]
      exact Nat.mul_right_cancel hσm₀_pos hmul
  have hm_lt_imp : P.m < P.p → g = 1 := by
    intro hm_lt
    obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, _, _, _, _, hp_eq', _, _, _, _⟩ :=
      dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
    obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have hq_eq : q₀ = q' := by
      have h1 := huniq q₀ hq₀ hp_dvd
      have h2 := huniq q' hq'_mem ⟨1, by rw [mul_one, hp_eq']⟩
      rw [h1, h2]
    subst hq_eq
    have hpg' : P.p * g = P.p * 1 := by rw [hpg, mul_one, ← hp_eq']
    exact Nat.mul_left_cancel P.hp_prime.pos hpg'
  have hg1_spec : g = 1 →
      P.p = σ 1 (q₀ ^ (2 * e₀)) ∧ (2 * e₀ + 1).Prime ∧
      ¬ (q₀ ∣ P.s) ∧ ¬ (q₀ ∣ P.v) ∧
      (q₀ % 4 = 1 → 2 ∣ e₀ ∧ 2 ≤ e₀) ∧
      (P.s = 1 → P.p % 16 = 1 ∧ (q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀)) := by
    intro hg1
    have hp_eq : P.p = σ 1 (q₀ ^ (2 * e₀)) := by rw [← hpg, hg1, mul_one]
    have h2e1_prime : (2 * e₀ + 1).Prime :=
      prime_of_sigma_prime_pow_prime_rlt hq₀_prime he₀_pos (hp_eq ▸ P.hp_prime)
    have hng1 : ¬ (q₀ ∣ g + 1) := by
      rw [hg1]
      intro h2
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    obtain ⟨hns, hnv⟩ := hndvd_sv hng1
    have h2e : q₀ % 4 = 1 → 2 ∣ e₀ ∧ 2 ≤ e₀ := by
      intro hq1
      have h := hmod1 hq1
      rw [hg1] at h
      exact ⟨Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
    have hs1_branch : P.s = 1 → P.p % 16 = 1 ∧ (q₀ % 4 = 1 → 8 ∣ e₀ ∧ 8 ≤ e₀) := by
      intro hs1
      have hp1_v : P.p + 1 = 2 * P.v ^ 2 := by rwa [hs1, mul_one] at hp1_eq
      have hv_odd : Odd P.v := odd_of_dvd_odd_rlt hodd (by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left P.v (P.s * P.u)) (by decide)) _)
      have hv2_mod8 : P.v ^ 2 % 8 = 1 := by
        have hv8 : P.v % 8 = 1 ∨ P.v % 8 = 3 ∨ P.v % 8 = 5 ∨ P.v % 8 = 7 := by
          have := Nat.odd_iff.mp hv_odd; omega
        rw [sq, Nat.mul_mod]
        rcases hv8 with h | h | h | h <;> rw [h]
      have hp16 : P.p % 16 = 1 := by omega
      refine ⟨hp16, fun hq1 ↦ ?_⟩
      have h16_dvd : 16 ∣ P.p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      set S : ℕ := ∑ j ∈ Finset.range e₀, (q₀ ^ 2) ^ j
      have hp_sub : P.p - 1 = q₀ * (q₀ + 1) * S := by
        have hσ := sigma_one_prime_pow_even_eq_one_add_mul_sum_rlt hq₀_prime e₀
        change σ 1 (q₀ ^ (2 * e₀)) = 1 + q₀ * (q₀ + 1) * S at hσ
        rw [← hp_eq] at hσ
        omega
      set t : ℕ := (q₀ + 1) / 2
      have hq1_eq : q₀ + 1 = 2 * t := by omega
      have ht_odd : Odd t := Nat.odd_iff.mpr (by omega)
      have h8_prod : 8 ∣ (q₀ * t) * S := by
        have h2 : 2 * 8 ∣ 2 * ((q₀ * t) * S) := by
          have hid : 2 * ((q₀ * t) * S) = q₀ * (q₀ + 1) * S := by rw [hq1_eq]; ring
          rw [hid, ← hp_sub]
          exact h16_dvd
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2
      have hcop8 : Nat.Coprime 8 (q₀ * t) := by
        have hcop2 : Nat.Coprime 2 (q₀ * t) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr
            (Nat.not_even_iff_odd.mpr (hq₀_odd.mul ht_odd) ∘ even_iff_two_dvd.mpr)
        simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using hcop2.pow_left 3
      have hS_mod8 : S % 8 = 0 := Nat.mod_eq_zero_of_dvd (hcop8.dvd_of_dvd_mul_left h8_prod)
      have he_mod8 : e₀ % 8 = 0 := by rw [← sum_sq_pow_mod_eight_rlt hq₀_odd e₀]; exact hS_mod8
      exact ⟨Nat.dvd_of_mod_eq_zero he_mod8, by omega⟩
    exact ⟨hp_eq, h2e1_prime, hns, hnv, h2e, hs1_branch⟩
  exact ⟨hg_pos, hpg, hg_odd, hcop_gq₀, hd_eq, hg_dvd_d, hg_dvd_σq₀, h3g_lt, hsub_ge1, hident,
    hmod1, hmod3, hdvd_iff, hndvd_sv, h2q₀_dvd, hg1_iff, hm_lt_imp, hg1_spec⟩

/-- **[Bloc 3 — T2]** Bornes *abc* sur l'identité du cofacteur générateur
`(g * (q₀ - 1) - 1) + q₀ ^ (2 * e₀ + 1) = 2 * g * (q₀ - 1) * P.s * P.v ^ 2` (élimination exacte
du facteur commun `G = gcd(a, b)` via `G ^ (2 * ε) ≥ 1`), spécialisations à `ε = 1 / 12` pour
`3 ≤ e₀` et seuil absolu `3125 < K (1 / 12)` quand `g = 1`, `P.s = 1`, `q₀ % 4 = 1`. -/
theorem alpha_one_generator_cofactor_abc_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (∀ ε : ℝ, 0 < ε →
      (q₀ : ℝ) ^ (4 * e₀ + 2) <
        K ε ^ 2 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) ∧
      (2 * P.v : ℝ) ^ (1 + ε) <
        K ε * ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε) ∧
    (3 ≤ e₀ →
      (q₀ : ℝ) ^ (22 * e₀ - 54) < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      (P.p : ℝ) ^ 2 < 4 * K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      (P.v : ℝ) ^ 4 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13) ∧
    (g = 1 → P.s = 1 → q₀ % 4 = 1 → (3125 : ℝ) < K (1 / 12)) := by
  intro e₀ g
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hg_pos, hpg, _, _, _, _, _, h3g_lt, ha_pos, hident, _, _, _, _, _, _, _, hg1_spec⟩ := hstruct
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_rlt hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_prime.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hq₀_rpos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_prime.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_prime.one_le
  set a : ℕ := g * (q₀ - 1) - 1
  set b : ℕ := q₀ ^ (2 * e₀ + 1)
  set c : ℕ := 2 * g * (q₀ - 1) * P.s * P.v ^ 2
  have hb_pos : 0 < b := pow_pos hq₀_prime.pos (2 * e₀ + 1)
  have hc_pos : 0 < c := by omega
  set G : ℕ := Nat.gcd a b
  have hGa : G ∣ a := Nat.gcd_dvd_left a b
  have hGb : G ∣ b := Nat.gcd_dvd_right a b
  have hGc : G ∣ c := by rw [← hident]; exact dvd_add hGa hGb
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left b ha_pos
  set a' : ℕ := a / G
  set b' : ℕ := b / G
  set c' : ℕ := c / G
  have hGa_eq : G * a' = a := Nat.mul_div_cancel' hGa
  have hGb_eq : G * b' = b := Nat.mul_div_cancel' hGb
  have hGc_eq : G * c' = c := Nat.mul_div_cancel' hGc
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha_pos hGa) hG_pos
  have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hGb) hG_pos
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc_pos hGc) hG_pos
  have habc' : a' + b' = c' := by
    have hmul : G * (a' + b') = G * c' := by rw [mul_add, hGa_eq, hGb_eq, hGc_eq]; exact hident
    exact Nat.mul_left_cancel hG_pos hmul
  have hcop' : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hG_pos
  set R₀ : ℕ := a' * q₀ * g * (q₀ - 1) * P.s * P.v
  have hR₀_pos : 0 < R₀ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha'_pos hq₀_prime.pos)
      hg_pos) (by omega)) P.hs_pos) P.hv_pos
  have h2_dvd_q1 : 2 ∣ q₀ - 1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hq₀_odd; omega)
  have hrad_le : radical (a' * b' * c') ≤ R₀ := by
    refine radical_le_of_primeFactors_dvd hR₀_pos fun r hr ↦ ?_
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ a' * b' * c' := Nat.dvd_of_mem_primeFactors hr
    rcases hr_prime.dvd_mul.mp hr_dvd with hleft | hrc'
    · rcases hr_prime.dvd_mul.mp hleft with hra' | hrb'
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hra' q₀) g) (q₀ - 1)) P.s) P.v
      · have hrb : r ∣ q₀ ^ (2 * e₀ + 1) := dvd_trans hrb' ⟨G, by rw [mul_comm b' G, hGb_eq]⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hrb) a') g)
          (q₀ - 1)) P.s) P.v
    · have hrc : r ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 :=
        dvd_trans hrc' ⟨G, by rw [mul_comm c' G, hGc_eq]⟩
      rcases hr_prime.dvd_mul.mp hrc with hleft | hrv2
      · rcases hr_prime.dvd_mul.mp hleft with hleft | hrs
        · rcases hr_prime.dvd_mul.mp hleft with hleft | hrq1
          · rcases hr_prime.dvd_mul.mp hleft with hr2 | hrg
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_q1) _) P.s) P.v
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrg _) (q₀ - 1)) P.s) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 _) P.s) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v
      · exact dvd_mul_of_dvd_right (hr_prime.dvd_of_dvd_pow hrv2) _
  have ha_lt_gq₀ : a < g * q₀ := by
    have h1 : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
    omega
  have hc_lt_2b : c < 2 * q₀ ^ (2 * e₀ + 1) := by
    have ha_lt_b : a < q₀ ^ (2 * e₀ + 1) := by
      have hg_lt : g < q₀ ^ (2 * e₀) := by change 3 * g < q₀ ^ (2 * e₀) at h3g_lt; omega
      calc
        a < g * q₀ := ha_lt_gq₀
        _ < q₀ ^ (2 * e₀) * q₀ := Nat.mul_lt_mul_of_pos_right hg_lt hq₀_prime.pos
        _ = q₀ ^ (2 * e₀ + 1) := (pow_succ q₀ (2 * e₀)).symm
    omega
  have hGR₀_sq_lt : (G * R₀) ^ 2 < g ^ 3 * P.s * q₀ ^ (2 * e₀ + 6) := by
    have hGR₀_eq : G * R₀ = a * q₀ * g * (q₀ - 1) * P.s * P.v := by
      calc
        G * R₀ = (G * a') * q₀ * g * (q₀ - 1) * P.s * P.v := by dsimp only [R₀]; ring
        _ = a * q₀ * g * (q₀ - 1) * P.s * P.v := by rw [hGa_eq]
    have h2sq : 2 * (G * R₀) ^ 2 = (a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * P.s) * c := by
      rw [hGR₀_eq]
      dsimp only [c]
      ring
    have ha2_le : a ^ 2 ≤ (g * q₀) ^ 2 := Nat.pow_le_pow_left (le_of_lt ha_lt_gq₀) 2
    have hq1_le : q₀ - 1 ≤ q₀ := Nat.sub_le q₀ 1
    have hfac_pos : 0 < a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * P.s :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos ha_pos 2)
        (pow_pos hq₀_prime.pos 2)) hg_pos) (by omega)) P.hs_pos
    have hpow6 : q₀ ^ 2 * q₀ ^ 2 * q₀ * q₀ ^ (2 * e₀ + 1) = q₀ ^ (2 * e₀ + 6) := by
      rw [← pow_add, ← pow_succ, ← pow_add]
      congr 1
      omega
    have h2lt : 2 * (G * R₀) ^ 2 < 2 * (g ^ 3 * P.s * q₀ ^ (2 * e₀ + 6)) := by
      calc
        2 * (G * R₀) ^ 2 = (a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * P.s) * c := h2sq
        _ < (a ^ 2 * q₀ ^ 2 * g * (q₀ - 1) * P.s) * (2 * q₀ ^ (2 * e₀ + 1)) :=
            Nat.mul_lt_mul_of_pos_left hc_lt_2b hfac_pos
        _ ≤ ((g * q₀) ^ 2 * q₀ ^ 2 * g * q₀ * P.s) * (2 * q₀ ^ (2 * e₀ + 1)) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right P.s
                (Nat.mul_le_mul
                  (Nat.mul_le_mul_right g (Nat.mul_le_mul_right (q₀ ^ 2) ha2_le)) hq1_le))
        _ = 2 * (g ^ 3 * P.s * (q₀ ^ 2 * q₀ ^ 2 * q₀ * q₀ ^ (2 * e₀ + 1))) := by ring
        _ = 2 * (g ^ 3 * P.s * q₀ ^ (2 * e₀ + 6)) := by rw [hpow6]
    omega
  have hparam : ∀ ε : ℝ, 0 < ε →
      (q₀ : ℝ) ^ (4 * e₀ + 2) <
        K ε ^ 2 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) ∧
      (2 * P.v : ℝ) ^ (1 + ε) <
        K ε * ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
    have habc := hABC_ineq a' b' c' ha'_pos hb'_pos habc' hcop'
    have hstep : (c' : ℝ) < K ε * (R₀ : ℝ) ^ (1 + ε) := by
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le)
        (by linarith : (0 : ℝ) ≤ 1 + ε)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
    have hq_bound :
        (q₀ : ℝ) ^ (4 * e₀ + 2) <
          K ε ^ 2 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) *
            (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by
      have hb'_lt : (b' : ℝ) < K ε * (R₀ : ℝ) ^ (1 + ε) :=
        lt_trans (by exact_mod_cast (by omega : b' < c')) hstep
      have hsq := pow_lt_pow_left₀ hb'_lt (Nat.cast_nonneg b') (by decide : 2 ≠ 0)
      have hR2 : ((R₀ : ℝ) ^ (1 + ε)) ^ (2 : ℕ) = ((R₀ : ℝ) ^ 2) ^ (1 + ε) := by
        rw [← Real.rpow_natCast ((R₀ : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (Nat.cast_nonneg R₀),
          ← Real.rpow_natCast (R₀ : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg R₀), mul_comm (1 + ε)]
      rw [mul_pow, hR2] at hsq
      have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
      have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := Nat.one_le_cast.mpr hG_pos
      have hG2_le : (G : ℝ) ^ 2 ≤ ((G : ℝ) ^ 2) ^ (1 + ε) := by
        have h1 : (1 : ℝ) ≤ (G : ℝ) ^ 2 := one_le_pow₀ hG_ge1
        calc
          (G : ℝ) ^ 2 = ((G : ℝ) ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((G : ℝ) ^ 2) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have hGb_r : (G : ℝ) ^ 2 * (b' : ℝ) ^ 2 = (q₀ : ℝ) ^ (4 * e₀ + 2) := by
        have hnat : (G * b') ^ 2 = q₀ ^ (4 * e₀ + 2) := by
          rw [hGb_eq]
          dsimp only [b]
          rw [← pow_mul]
          congr 1
          ring
        have hcast : (((G * b') ^ 2 : ℕ) : ℝ) = ((q₀ ^ (4 * e₀ + 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa only [Nat.cast_pow, Nat.cast_mul, mul_pow] using hcast
      have hGR₀_r : ((G * R₀ : ℕ) : ℝ) ^ 2 <
          ((g ^ 3 * P.s : ℕ) : ℝ) * (q₀ : ℝ) ^ (2 * e₀ + 6) := by
        have hcast : (((G * R₀) ^ 2 : ℕ) : ℝ) < (((g ^ 3 * P.s) * q₀ ^ (2 * e₀ + 6) : ℕ) : ℝ) := by
          exact_mod_cast hGR₀_sq_lt
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hGR₀_rpow : (((G * R₀ : ℕ) : ℝ) ^ 2) ^ (1 + ε) <
          ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by
        have hlt := Real.rpow_lt_rpow (sq_nonneg _) hGR₀_r (by linarith : (0 : ℝ) < 1 + ε)
        rwa [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 6), ← Real.rpow_mul hq₀_rpos.le] at hlt
      calc
        (q₀ : ℝ) ^ (4 * e₀ + 2) = (G : ℝ) ^ 2 * (b' : ℝ) ^ 2 := hGb_r.symm
        _ < (G : ℝ) ^ 2 * (K ε ^ 2 * ((R₀ : ℝ) ^ 2) ^ (1 + ε)) :=
            mul_lt_mul_of_pos_left hsq (pow_pos hG_rpos 2)
        _ = K ε ^ 2 * ((G : ℝ) ^ 2 * ((R₀ : ℝ) ^ 2) ^ (1 + ε)) := by ring
        _ ≤ K ε ^ 2 * (((G : ℝ) ^ 2) ^ (1 + ε) * ((R₀ : ℝ) ^ 2) ^ (1 + ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hG2_le (by positivity)) (pow_nonneg hK_pos.le 2)
        _ = K ε ^ 2 * (((G * R₀ : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
            rw [← Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← mul_pow, ← Nat.cast_mul G R₀]
        _ < K ε ^ 2 * (((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) *
              (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε))) :=
            mul_lt_mul_of_pos_left hGR₀_rpow (pow_pos hK_pos 2)
        _ = K ε ^ 2 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + ε) *
              (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + ε)) := by ring
    have hv_bound :
        (2 * P.v : ℝ) ^ (1 + ε) <
          K ε * ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε := by
      have h2v_pos : (0 : ℝ) < (2 * P.v : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr P.hv_pos)
      have hc'_rpos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr hc'_pos
      have h2vR₀_nat : 2 * P.v * R₀ < (g * q₀ ^ 2) * c' := by
        have hmul_G : G * (2 * P.v * R₀) = G * (a * q₀ * c') := by
          calc
            G * (2 * P.v * R₀) = (G * a') * q₀ * (2 * g * (q₀ - 1) * P.s * P.v ^ 2) := by
                dsimp only [R₀]; ring
            _ = a * q₀ * c := by rw [hGa_eq]
            _ = a * q₀ * (G * c') := by rw [← hGc_eq]
            _ = G * (a * q₀ * c') := by ring
        have heq_nat : 2 * P.v * R₀ = a * q₀ * c' := Nat.mul_left_cancel hG_pos hmul_G
        rw [heq_nat]
        have haq₀_lt : a * q₀ < g * q₀ ^ 2 := by
          calc
            a * q₀ < (g * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right ha_lt_gq₀ hq₀_prime.pos
            _ = g * q₀ ^ 2 := by ring
        exact Nat.mul_lt_mul_of_pos_right haq₀_lt hc'_pos
      have h2vR₀_r : (2 * P.v : ℝ) * (R₀ : ℝ) < ((g * q₀ ^ 2 : ℕ) : ℝ) * (c' : ℝ) := by
        have hcast : ((2 * P.v * R₀ : ℕ) : ℝ) < (((g * q₀ ^ 2) * c' : ℕ) : ℝ) := by
          exact_mod_cast h2vR₀_nat
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
      have h2vR₀_rpow : ((2 * P.v : ℝ) * (R₀ : ℝ)) ^ (1 + ε) <
          ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * (c' : ℝ) ^ ε * (c' : ℝ) := by
        have hlt := Real.rpow_lt_rpow (by positivity) h2vR₀_r (by linarith : (0 : ℝ) < 1 + ε)
        rw [Real.mul_rpow (Nat.cast_nonneg _) hc'_rpos.le,
          Real.rpow_add hc'_rpos, Real.rpow_one] at hlt
        calc
          ((2 * P.v : ℝ) * (R₀ : ℝ)) ^ (1 + ε)
            < ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((c' : ℝ) * (c' : ℝ) ^ ε) := hlt
          _ = ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * (c' : ℝ) ^ ε * (c' : ℝ) := by ring
      have hc'_le_2b : (c' : ℝ) ≤ ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) := by
        have hnat : c' ≤ 2 * q₀ ^ (2 * e₀ + 1) :=
          le_trans (Nat.div_le_self c G) (le_of_lt hc_lt_2b)
        exact_mod_cast hnat
      have hc'_rpow : (c' : ℝ) ^ ε ≤ ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε :=
        Real.rpow_le_rpow hc'_rpos.le hc'_le_2b hε.le
      have hcomb :
          (2 * P.v : ℝ) ^ (1 + ε) * (c' : ℝ) <
            (K ε * ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε) *
              (c' : ℝ) := by
        calc
          (2 * P.v : ℝ) ^ (1 + ε) * (c' : ℝ)
            < (2 * P.v : ℝ) ^ (1 + ε) * (K ε * (R₀ : ℝ) ^ (1 + ε)) :=
              mul_lt_mul_of_pos_left hstep (Real.rpow_pos_of_pos h2v_pos _)
          _ = K ε * ((2 * P.v : ℝ) * (R₀ : ℝ)) ^ (1 + ε) := by
              rw [Real.mul_rpow h2v_pos.le (Nat.cast_nonneg R₀)]
              ring
          _ < K ε * (((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * (c' : ℝ) ^ ε * (c' : ℝ)) :=
              mul_lt_mul_of_pos_left h2vR₀_rpow hK_pos
          _ ≤ K ε * (((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) *
                ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε * (c' : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hc'_rpow (by positivity)) hc'_rpos.le) hK_pos.le
          _ = (K ε * ((g * q₀ ^ 2 : ℕ) : ℝ) ^ (1 + ε) * ((2 * q₀ ^ (2 * e₀ + 1) : ℕ) : ℝ) ^ ε) *
                (c' : ℝ) := by ring
      exact lt_of_mul_lt_mul_right hcomb hc'_rpos.le
    exact ⟨hq_bound, hv_bound⟩
  have he3_branch : 3 ≤ e₀ →
      (q₀ : ℝ) ^ (22 * e₀ - 54) < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      (P.p : ℝ) ^ 2 < 4 * K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ∧
      (P.v : ℝ) ^ 4 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 := by
    intro he3
    have h1 := (hparam (1 / 12) (by norm_num)).1
    have hpow12 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 12 ≠ 0)
    have hL12 : ((q₀ : ℝ) ^ (4 * e₀ + 2)) ^ 12 = (q₀ : ℝ) ^ (22 * e₀ - 54) * (q₀ : ℝ) ^ (26 * e₀ + 78) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hR12 :
        (K (1 / 12) ^ 2 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ (1 + (1 / 12 : ℝ)) *
          (q₀ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + (1 / 12 : ℝ)))) ^ (12 : ℕ) =
          (K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13) * (q₀ : ℝ) ^ (26 * e₀ + 78) := by
      rw [mul_pow, mul_pow, ← pow_mul,
        ← Real.rpow_natCast (((g ^ 3 * P.s : ℕ) : ℝ) ^ _) 12,
        ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 12,
        ← Real.rpow_mul hq₀_rpos.le]
      have h13 : (1 + (1 / 12 : ℝ)) * (12 : ℕ) = (13 : ℕ) := by norm_num
      have h26 : ((2 * e₀ + 6 : ℕ) : ℝ) * (1 + (1 / 12 : ℝ)) * (12 : ℕ) = ((26 * e₀ + 78 : ℕ) : ℝ) := by
        push_cast; ring
      rw [h13, Real.rpow_natCast, h26, Real.rpow_natCast]
    rw [hL12, hR12] at hpow12
    have hq22 : (q₀ : ℝ) ^ (22 * e₀ - 54) < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 :=
      lt_of_mul_lt_mul_right hpow12 (by positivity)
    have hq2e_sq : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 := by
      have hle : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ (22 * e₀ - 54) := by
        rw [Nat.cast_pow, ← pow_mul]
        exact pow_le_pow_right₀ hq₀_ge1 (by omega)
      exact lt_of_le_of_lt hle hq22
    have hσ_lt_2q : σ 1 (q₀ ^ (2 * e₀)) + 1 < 2 * q₀ ^ (2 * e₀) := by
      have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ (2 * e₀ + 1) :=
        one_add_pred_mul_sigma_one_prime_pow hq₀_prime (2 * e₀)
      have hq2e_gt1 : 1 < q₀ ^ (2 * e₀) := one_lt_pow₀ hq₀_prime.one_lt (by omega)
      have hmul : (q₀ - 1) * (σ 1 (q₀ ^ (2 * e₀)) + 1) < (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
        have hL : (q₀ - 1) * (σ 1 (q₀ ^ (2 * e₀)) + 1) + 1 = q₀ ^ (2 * e₀ + 1) + (q₀ - 1) := by
          calc
            (q₀ - 1) * (σ 1 (q₀ ^ (2 * e₀)) + 1) + 1
              = (1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀))) + (q₀ - 1) := by ring
            _ = q₀ ^ (2 * e₀ + 1) + (q₀ - 1) := by rw [hgeom]
        have hR : (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) + 2 * q₀ ^ (2 * e₀) = 2 * q₀ ^ (2 * e₀ + 1) := by
          have hq1 : (q₀ - 1) + 1 = q₀ := Nat.sub_add_cancel hq₀_prime.pos
          calc
            (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) + 2 * q₀ ^ (2 * e₀)
              = ((q₀ - 1) + 1) * (2 * q₀ ^ (2 * e₀)) := by ring
            _ = q₀ * (2 * q₀ ^ (2 * e₀)) := by rw [hq1]
            _ = 2 * (q₀ ^ (2 * e₀) * q₀) := by ring
            _ = 2 * q₀ ^ (2 * e₀ + 1) := by rw [← pow_succ]
        have hdiff : q₀ ^ (2 * e₀) * (q₀ - 2) + 2 * q₀ ^ (2 * e₀) = q₀ ^ (2 * e₀ + 1) := by
          have hq2 : (q₀ - 2) + 2 = q₀ := by omega
          calc
            q₀ ^ (2 * e₀) * (q₀ - 2) + 2 * q₀ ^ (2 * e₀) = q₀ ^ (2 * e₀) * ((q₀ - 2) + 2) := by ring
            _ = q₀ ^ (2 * e₀) * q₀ := by rw [hq2]
            _ = q₀ ^ (2 * e₀ + 1) := (pow_succ q₀ (2 * e₀)).symm
        have hge : q₀ ≤ q₀ ^ (2 * e₀) * (q₀ - 2) := by
          calc
            q₀ ≤ q₀ ^ (2 * e₀) := by
              calc q₀ = q₀ ^ 1 := (pow_one q₀).symm
                _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_prime.pos (by omega)
            _ = q₀ ^ (2 * e₀) * 1 := (mul_one _).symm
            _ ≤ q₀ ^ (2 * e₀) * (q₀ - 2) := Nat.mul_le_mul_left _ (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := by
      rw [← hpg]
      exact Nat.le_mul_of_pos_right P.p hg_pos
    have hp2_bound : (P.p : ℝ) ^ 2 < 4 * K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 := by
      have hp_lt_r : (P.p : ℝ) < 2 * ((q₀ ^ (2 * e₀) : ℕ) : ℝ) := by
        have hnat : P.p < 2 * q₀ ^ (2 * e₀) := by omega
        have hcast : (P.p : ℝ) < ((2 * q₀ ^ (2 * e₀) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
      have hsq := pow_lt_pow_left₀ hp_lt_r (Nat.cast_nonneg P.p) (by decide : 2 ≠ 0)
      calc
        (P.p : ℝ) ^ 2 < (2 * ((q₀ ^ (2 * e₀) : ℕ) : ℝ)) ^ 2 := hsq
        _ = 4 * ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 := by ring
        _ < 4 * (K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13) :=
            mul_lt_mul_of_pos_left hq2e_sq (by norm_num)
        _ = 4 * K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 := by ring
    have hv4_bound : (P.v : ℝ) ^ 4 < K (1 / 12) ^ 24 * ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 := by
      have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
        have h := P.hsigma_p
        rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
          Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
        exact h
      have hv2_lt : P.v ^ 2 < q₀ ^ (2 * e₀) := by
        have h1 : 2 * P.v ^ 2 ≤ 2 * P.s * P.v ^ 2 := by
          have : 2 * P.v ^ 2 = 2 * 1 * P.v ^ 2 := by ring
          rw [this]
          exact Nat.mul_le_mul_right (P.v ^ 2) (Nat.mul_le_mul_left 2 P.hs_pos)
        omega
      have hv2_r : (P.v : ℝ) ^ 2 < ((q₀ ^ (2 * e₀) : ℕ) : ℝ) := by
        have hcast : ((P.v ^ 2 : ℕ) : ℝ) < ((q₀ ^ (2 * e₀) : ℕ) : ℝ) := by exact_mod_cast hv2_lt
        rwa [Nat.cast_pow] at hcast
      have hv4_lt := pow_lt_pow_left₀ hv2_r (sq_nonneg _) (by decide : 2 ≠ 0)
      rw [← pow_mul] at hv4_lt
      exact lt_trans hv4_lt hq2e_sq
    exact ⟨hq22, hq2e_sq, hp2_bound, hv4_bound⟩
  have hthresh : g = 1 → P.s = 1 → q₀ % 4 = 1 → (3125 : ℝ) < K (1 / 12) := by
    intro hg1 hs1 hq1
    have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
    have he8 : 8 ≤ e₀ := ((hg1_spec hg1).2.2.2.2.2 hs1).2 hq1 |>.2
    have hq5 : 5 ≤ q₀ := by omega
    have hq22 := (he3_branch (by omega)).1
    rw [hg1, hs1] at hq22
    have hone : (((1 ^ 3 * 1 : ℕ) : ℝ)) ^ 13 = 1 := by norm_num
    rw [hone, mul_one] at hq22
    have h5_120 : (3125 : ℝ) ^ 24 < (q₀ : ℝ) ^ (22 * e₀ - 54) := by
      have h3125 : (3125 : ℝ) = (5 : ℝ) ^ 5 := by norm_num
      have hq5_r : (5 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq5
      calc
        (3125 : ℝ) ^ 24 = ((5 : ℝ) ^ 5) ^ 24 := by rw [h3125]
        _ = (5 : ℝ) ^ 120 := by rw [← pow_mul]
        _ < (5 : ℝ) ^ 122 := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 5) (by decide)
        _ ≤ (5 : ℝ) ^ (22 * e₀ - 54) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)
        _ ≤ (q₀ : ℝ) ^ (22 * e₀ - 54) := pow_le_pow_left₀ (by norm_num) hq5_r _
    exact lt_of_pow_lt_pow_left₀ 24 hK12_pos.le (lt_trans h5_120 hq22)
  exact ⟨hparam, he3_branch, hthresh⟩

private theorem bounded_cofactor_tuple_finite_core_rlt (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (M : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          3 ≤ P.m.factorization q₀ ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          t = (P.p, q₀, P.m.factorization q₀, eulerGeneratorCofactor P q₀, P.s, P.v)}.Finite := by
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  obtain ⟨B, hB⟩ := exists_nat_gt (4 * K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52)
  refine ((Finset.range B ×ˢ Finset.range B ×ˢ Finset.range B ×ˢ Finset.range (M + 1) ×ˢ
      Finset.range (M + 1) ×ˢ Finset.range B :
      Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
  rintro t ⟨n, hodd, hperf, P, hα1, q₀, hq₀, hp_dvd, he3, hgs_le, rfl⟩
  set e₀ := P.m.factorization q₀
  set g := eulerGeneratorCofactor P q₀
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hg_le_M : g ≤ M := le_trans (Nat.le_mul_of_pos_right g P.hs_pos) hgs_le
  have hs_le_M : P.s ≤ M := le_trans (Nat.le_mul_of_pos_left P.s hg_pos) hgs_le
  have hg3s_le : g ^ 3 * P.s ≤ (max M 1) ^ 4 := by
    have hgm : g ≤ max M 1 := le_trans hg_le_M (le_max_left M 1)
    have hsm : P.s ≤ max M 1 := le_trans hs_le_M (le_max_left M 1)
    calc
      g ^ 3 * P.s ≤ (max M 1) ^ 3 * max M 1 := Nat.mul_le_mul (Nat.pow_le_pow_left hgm 3) hsm
      _ = (max M 1) ^ 4 := (pow_succ (max M 1) 3).symm
  have hg3s_r : ((g ^ 3 * P.s : ℕ) : ℝ) ^ 13 ≤ ((max M 1 : ℕ) : ℝ) ^ 52 := by
    have h1 : ((g ^ 3 * P.s : ℕ) : ℝ) ≤ ((max M 1 : ℕ) : ℝ) ^ 4 := by
      have hcast : ((g ^ 3 * P.s : ℕ) : ℝ) ≤ (((max M 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hg3s_le
      rwa [Nat.cast_pow] at hcast
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 13
    rwa [← pow_mul] at hpow
  obtain ⟨_, hq2e_sq, hp2, hv4⟩ :=
    (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.1 he3
  have hq2e_lt_B : q₀ ^ (2 * e₀) < B := by
    have h1 : ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ≤ ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ((q₀ ^ (2 * e₀) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (pow_pos hq₀_prime.pos (2 * e₀))
      calc
        ((q₀ ^ (2 * e₀) : ℕ) : ℝ) = ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 := pow_le_pow_right₀ hge1 (by decide)
    have h4 : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 ≤
        4 * K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 := by
      have hnn : (0 : ℝ) ≤ K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 := by positivity
      linarith
    exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hq2e_sq
      (le_trans (mul_le_mul_of_nonneg_left hg3s_r (pow_nonneg hK12_pos.le 24)) h4))) hB)
  have hq₀_lt_B : q₀ < B := lt_of_le_of_lt (by
    calc q₀ = q₀ ^ 1 := (pow_one q₀).symm
      _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_prime.pos (by omega)) hq2e_lt_B
  have he₀_lt_B : e₀ < B :=
    lt_trans (lt_of_le_of_lt (by omega : e₀ ≤ 2 * e₀) (Nat.lt_pow_self hq₀_prime.one_lt)) hq2e_lt_B
  have hp_lt_B : P.p < B := by
    have h1 : (P.p : ℝ) ≤ (P.p : ℝ) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
      calc (P.p : ℝ) = (P.p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (P.p : ℝ) ^ 2 := pow_le_pow_right₀ hge1 (by decide)
    exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hp2
      (mul_le_mul_of_nonneg_left hg3s_r (by positivity)))) hB)
  have hv_lt_B : P.v < B := by
    have h1 : (P.v : ℝ) ≤ (P.v : ℝ) ^ 4 := by
      have hge1 : (1 : ℝ) ≤ (P.v : ℝ) := Nat.one_le_cast.mpr P.hv_pos
      calc (P.v : ℝ) = (P.v : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (P.v : ℝ) ^ 4 := pow_le_pow_right₀ hge1 (by decide)
    have h4 : K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 ≤
        4 * K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 := by
      have hnn : (0 : ℝ) ≤ K (1 / 12) ^ 24 * ((max M 1 : ℕ) : ℝ) ^ 52 := by positivity
      linarith
    exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le hv4
      (le_trans (mul_le_mul_of_nonneg_left hg3s_r (pow_nonneg hK12_pos.le 24)) h4))) hB)
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, Finset.mem_range,
    Finset.mem_range, Finset.mem_range, Finset.mem_range]
  dsimp only
  exact ⟨hp_lt_B, hq₀_lt_B, he₀_lt_B, by omega, by omega, hv_lt_B⟩

/-- **[Bloc 3 — T3]** Finitude unifiée sous chacune des 4 variantes de *abc* (`EffectiveABC`,
`ABC`, `NTermABC`, `BakerExplicitABC`) des 6-uplets générateurs `(P.p, q₀, e₀, g, P.s, P.v)`
avec `P.α = 1`, `3 ≤ e₀` et `g * P.s ≤ M`. -/
theorem alpha_one_bounded_cofactor_generator_tuple_finite_of_abc (M : ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧
            eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
            t = (P.p, q₀, P.m.factorization q₀, eulerGeneratorCofactor P q₀, P.s, P.v)}.Finite) ∧
    (ABCConjectureStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧
            eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
            t = (P.p, q₀, P.m.factorization q₀, eulerGeneratorCofactor P q₀, P.s, P.v)}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧
            eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
            t = (P.p, q₀, P.m.factorization q₀, eulerGeneratorCofactor P q₀, P.s, P.v)}.Finite) ∧
    (BakerExplicitABCStmt →
      {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        ∃ n : ℕ, Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
          P.α = 1 ∧ ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            3 ≤ P.m.factorization q₀ ∧
            eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
            t = (P.p, q₀, P.m.factorization q₀, eulerGeneratorCofactor P q₀, P.s, P.v)}.Finite) := by
  refine ⟨fun K hABC ↦ bounded_cofactor_tuple_finite_core_rlt K hABC M, fun hABC ↦ ?_,
    fun K hNT ↦ bounded_cofactor_tuple_finite_core_rlt (K 3) (effective_abc_of_nterm_abc K hNT) M,
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_rlt hABC
    exact bounded_cofactor_tuple_finite_core_rlt K hEff M
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact bounded_cofactor_tuple_finite_core_rlt K hEff M

/-- **[Bloc 3 — T4 (Réduction effective renforcée aux 2 verrous résiduels strictement rétrécis,
anti-`IMP-12`)]** : sous `EffectiveABCConjectureStmt K` et une **unique** borne finie
`GoalNoOddPerfectBelowStmt B`, l'élimination des deux verrous résiduels resserrés
(`(p ^ α) ^ a < s ^ b` pour tout `5 * a < 3 * b`, `S < sB`, `9 ≤ α → S < sA`, `R < rad(d)`,
et `α = 1 → 2 ≤ ω(d)` dans Lock C) entraîne `OddPerfectTarget`. -/
theorem no_odd_perfect_of_effective_abc_and_tight_residual_locks (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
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
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
    OddPerfectTarget := by
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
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
                exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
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
                  exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
                rwa [Nat.cast_pow] at hcast
              have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
              exact hBelow n (Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_sA)) hodd hperf
            · refine hResB n hodd hperf P hα5 hm_lt (Nat.lt_of_not_ge hsb) (Nat.lt_of_not_ge hrad)
                (fun sB y hsB hy hB_eq ↦ ?_) (fun hα9 sA x hsA hx hA_eq ↦ ?_)
              · by_contra hle
                exact hsB_ex ⟨sB, y, hsB, hy, hB_eq, Nat.le_of_not_lt hle⟩
              · by_contra hle
                exact hsA_ex ⟨hα9, sA, x, hsA, hx, hA_eq, Nat.le_of_not_lt hle⟩
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall (Or.inl ⟨K, B, hABC, hB_A, hBelow⟩)
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 3 — T5 (Écrasement total du gap Baker `s ^ 22` → `5 * a < 3 * b`, anti-`IMP-12`)]** :
sous `BakerExplicitABCStmt`, pour tous `0 < b`, `5 * a < 3 * b`, `R S : ℕ`, tout nombre parfait
impair hors des deux verrous résiduels resserrés vérifie `n < B`, et la fermeture des deux verrous
résiduels entraîne une majoration uniforme et la finitude de l'ensemble de tous les nombres
parfaits impairs. -/
theorem two_tight_residual_locks_bound_and_finite_of_baker_abc
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ) :
    (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ¬ (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (P.p ^ P.α) ^ a < P.s ^ b ∧ R < radical P.index ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA)) →
      ¬ (P.p ^ P.α < P.m ∧ R < radical P.index ∧ (P.α = 1 → 2 ≤ omega P.index)) →
      n < B) ∧
    ((∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
        (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
        (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA) → False) →
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) →
      (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite) := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  obtain ⟨B_A, hB_A⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_sB, hB_sB⟩ :=
    exists_nat_gt (((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3)
  obtain ⟨B_sA, hB_sA⟩ := exists_nat_gt ((K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3)
  obtain ⟨B_C, hB_C⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R
  set B : ℕ := max (max (max B_A B_s) (max B_sB B_sA)) B_C
  have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      ¬ (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧ (P.p ^ P.α) ^ a < P.s ^ b ∧ R < radical P.index ∧
          (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) ∧
          (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x →
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 → S < sA)) →
      ¬ (P.p ^ P.α < P.m ∧ R < radical P.index ∧ (P.α = 1 → 2 ≤ omega P.index)) →
      n < B := by
    intro n hodd hperf P hNotB hNotC
    by_cases hrad : radical P.index ≤ R
    · exact lt_of_lt_of_le (hB_C n hodd hperf P hrad) (le_max_right _ _)
    · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
      rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
      · exfalso
        refine hNotC ⟨hlt, hR_lt, fun hα1 ↦ ?_⟩
        have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
        exact (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
      · have hcases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
        rcases hcases with hα1 | hα5
        · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
          obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
            dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
          exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_A))
            (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        · by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
          · have hn_lt :=
              ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
                5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
            have h9 : 9 * 5 * b = 45 * b := by ring
            have h54 : 5 + 4 = 9 := by decide
            rw [h9, h54] at hn_lt
            exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_s))
              (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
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
                  exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
                rwa [Nat.cast_pow] at hcast
              have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
              exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_sB))
                (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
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
                    exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
                  rwa [Nat.cast_pow] at hcast
                have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
                exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_sA))
                  (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              · exfalso
                refine hNotB ⟨hα5, hm_lt, Nat.lt_of_not_ge hsb, hR_lt,
                  fun sB y hsB hy hB_eq ↦ ?_, fun hα9 sA x hsA hx hA_eq ↦ ?_⟩
                · by_contra hle
                  exact hsB_ex ⟨sB, y, hsB, hy, hB_eq, Nat.le_of_not_lt hle⟩
                · by_contra hle
                  exact hsA_ex ⟨hα9, sA, x, hsA, hx, hA_eq, Nat.le_of_not_lt hle⟩
  refine ⟨⟨B, hbound⟩, fun hResB hResC ↦ ?_⟩
  have hAll : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
    intro n hodd hperf
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    exact hbound n hodd hperf P
      (fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ hResB n hodd hperf P h1 h2 h3 h4 h5 h6)
      (fun ⟨h1, h2, h3⟩ ↦ hResC n hodd hperf P h1 h2 h3)
  exact ⟨⟨B, hAll⟩, (Set.finite_lt_nat B).subset fun n ⟨hodd, hperf⟩ ↦ hAll n hodd hperf⟩

private theorem radical_le_prod_filter_prime_rlt {M : ℕ} {S : Finset ℕ}
    (hsub : M.primeFactors ⊆ S) :
    radical M ≤ ∏ q ∈ S.filter Nat.Prime, q := by
  unfold radical
  refine Finset.prod_le_prod_of_subset_of_one_le (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  · exact (Finset.mem_filter.mp hq).2.one_le

private theorem global_tight_captured_finite_core_rlt (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S : ℕ) (S_p : Finset ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
      (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
        (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
          (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
          (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
            σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite := by
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hK8_pos : 0 < K (1 / 8) := (hABC (1 / 8) (by norm_num)).1
  set R₀ : ℕ := max R (∏ q ∈ S_p.filter Nat.Prime, q)
  obtain ⟨B_A, hB_A⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_sB, hB_sB⟩ :=
    exists_nat_gt (((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3)
  obtain ⟨B_sA, hB_sA⟩ := exists_nat_gt ((K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3)
  obtain ⟨B_C, hB_C⟩ := bounded_radical_index_odd_perfect_effective_bound K hABC R₀
  refine (Set.finite_lt_nat (max (max (max B_A B_s) (max B_sB B_sA)) B_C)).subset ?_
  rintro n ⟨hodd, hperf, P, hcap⟩
  rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hB_clause⟩
  · have hα1 : P.α = 1 := (small_m_forces_alpha_one_and_s_eq_one n hodd hperf P hm_lt).1
    obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
      dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt
    exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_A))
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  · exact lt_of_lt_of_le (hB_C n hodd hperf P (le_trans hrad (le_max_left _ _)))
      (le_max_right _ _)
  · exact lt_of_lt_of_le
      (hB_C n hodd hperf P (le_trans (radical_le_prod_filter_prime_rlt hsub) (le_max_right _ _)))
      (le_max_right _ _)
  · rcases hB_clause with hsb | ⟨sB, y, hsB_pos, hy_pos, hB_eq, hsB_le⟩ |
        ⟨hα9, sA, x, hsA_pos, hx_pos, hA_eq, hsA_le⟩
    · have hn_lt :=
        ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
          5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
      have h9 : 9 * 5 * b = 45 * b := by ring
      have h54 : 5 + 4 = 9 := by decide
      rw [h9, h54] at hn_lt
      exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_s))
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · have hpα_lt := ((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).1 sB y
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
          exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
        rwa [Nat.cast_pow] at hcast
      have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
      exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_sB))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · have hpα_lt := (((alpha_ge_five_half_equations_abc_bounds K hABC n P hα5).2 sA x
        hsA_pos hx_pos hA_eq).2 hα9).2.2.2.2
      have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans hsA_le (le_max_left S 1)
      have hpα_le : ((P.p ^ P.α : ℕ) : ℝ) < K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45 :=
        lt_of_lt_of_le hpα_lt
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 45)
            (pow_nonneg hK8_pos.le 80))
      have hn_r : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
        have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) := by
          exact_mod_cast n_lt_euler_pow_cube_rlt P hm_lt
        rwa [Nat.cast_pow] at hcast
      have hn_lt := lt_trans hn_r (pow_lt_pow_left₀ hpα_le (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
      exact lt_of_lt_of_le (Nat.cast_lt.mp (lt_trans hn_lt hB_sA))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))

/-- **[Bloc 3 — T6]** Finitude globale unifiée sous chacune des 4 variantes de *abc*
(`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) pour l'union élargie des clauses capturées
(incluant tout `5 * a < 3 * b`, `sB ≤ S` et `9 ≤ α ∧ sA ≤ S`). -/
theorem global_tight_captured_odd_perfect_finite_of_abc (a b : ℕ) (hb_pos : 0 < b)
    (hab : 5 * a < 3 * b) (R S : ℕ) (S_p : Finset ℕ) :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite) ∧
    (BakerExplicitABCStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.m < P.p ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨
        (5 ≤ P.α ∧ P.m < P.p ^ P.α ∧
          (P.s ^ b ≤ (P.p ^ P.α) ^ a ∨
            (∃ sB y : ℕ, 0 < sB ∧ 0 < y ∧ P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧ sB ≤ S) ∨
            (9 ≤ P.α ∧ ∃ sA x : ℕ, 0 < sA ∧ 0 < x ∧
              σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧ sA ≤ S)))}.Finite) := by
  refine ⟨fun K hABC ↦ global_tight_captured_finite_core_rlt K hABC a b hb_pos hab R S S_p,
    fun hABC ↦ ?_,
    fun K hNT ↦ global_tight_captured_finite_core_rlt (K 3) (effective_abc_of_nterm_abc K hNT)
      a b hb_pos hab R S S_p,
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_rlt hABC
    exact global_tight_captured_finite_core_rlt K hEff a b hb_pos hab R S S_p
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact global_tight_captured_finite_core_rlt K hEff a b hb_pos hab R S S_p

/-- **[Bloc 3 — T7 (Filtre anti-*spoof* et cas frontière `p = 3`, 100 % symbolique `IMP-04`)]** :
Vérifie symboliquement l'optimalité des conditions `p % 4 = 1` (échec sur `p = 3`) et la
séparation sur `descartesSpoof` (`σ 1 (3003 ^ 2) = 22021 * 819` via `isMultiplicative_sigma` sur
`3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2`, absence de générateur `22021 ∣ σ 1 (q ^ 2)`, `22021 % 16 = 5 ≠ 1`,
`91 ≠ 1` et `¬ Nat.Prime 22021`). -/
theorem descartesSpoof_residual_locks_tight_filter :
    (σ 1 (3 ^ 2) % 4 ≠ 3 ∧ Even ((3 ^ 3 + 1) / 2) ∧ σ 1 (3 ^ 4) = 11 ^ 2) ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2)) ∧ σ 1 (q ^ 2) / 22021 = 0) ∧
    σ 1 (3003 ^ 2) = 22021 * 819 ∧
    22021 % 16 = 5 ∧ 22021 % 16 ≠ 1 ∧ (91 : ℕ) ≠ 1 ∧ ¬ Nat.Prime 22021 := by
  have hσ2 : ∀ {q : ℕ}, q.Prime → σ 1 (q ^ 2) = 1 + q + q ^ 2 := fun hq ↦ by
    rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hσ3 : σ 1 (3 ^ 2) = 13 := by rw [hσ2 Nat.prime_three]; decide
  have hσ7 : σ 1 (7 ^ 2) = 57 := by rw [hσ2 (by norm_num)]; decide
  have hσ11 : σ 1 (11 ^ 2) = 133 := by rw [hσ2 (by norm_num)]; decide
  have hσ13 : σ 1 (13 ^ 2) = 183 := by rw [hσ2 (by norm_num)]; decide
  have hσ34 : σ 1 (3 ^ 4) = 11 ^ 2 := sq_sigma_three_pow_even_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  have hp3_fail : σ 1 (3 ^ 2) % 4 ≠ 3 ∧ Even ((3 ^ 3 + 1) / 2) ∧ σ 1 (3 ^ 4) = 11 ^ 2 := by
    rw [hσ3]
    exact ⟨by decide, ⟨7, by decide⟩, hσ34⟩
  have hq_fail : ∀ q ∈ ({3, 7, 11, 13} : Finset ℕ),
      ¬ (22021 ∣ σ 1 (q ^ 2)) ∧ σ 1 (q ^ 2) / 22021 = 0 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hσ3]; decide
    · rw [hσ7]; decide
    · rw [hσ11]; decide
    · rw [hσ13]; decide
  have hσ3003 : σ 1 (3003 ^ 2) = 22021 * 819 := by
    have hfac : 3003 ^ 2 = ((3 ^ 2 * 7 ^ 2) * 11 ^ 2) * 13 ^ 2 := by norm_num
    have hcop1 : Nat.Coprime (3 ^ 2) (7 ^ 2) := by decide
    have hcop2 : Nat.Coprime (3 ^ 2 * 7 ^ 2) (11 ^ 2) := by decide
    have hcop3 : Nat.Coprime ((3 ^ 2 * 7 ^ 2) * 11 ^ 2) (13 ^ 2) := by decide
    rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop3,
      isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      hσ3, hσ7, hσ11, hσ13]
    norm_num
  exact ⟨hp3_fail, hq_fail, hσ3003, by decide, by decide, by decide,
    descartesSpoof_small_euler_power_filter.1⟩

end Strategy.Proofs
