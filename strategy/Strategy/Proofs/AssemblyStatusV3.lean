module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.AssemblyStatusV2
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.RadicalRegimeTight
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Synthèse d'assemblage v3 vers `OddPerfect` (`T7`)

Ce module consolide, sans `sorry` ni `axiom` et sans nouvelle `instance`, l'état unifié de
l'attaque vers `OddPerfectTarget` (`∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) en fusionnant
`AssemblyStatusV2` avec les avancées **T1b** (`OmegaSixComplete`), **T2** (`OmegaSixLowerBoundTight`),
**T3** (`LockCStrataTight`), **T4** (`LockBTightBounds`) et **T6** (`RadicalRegimeTight`) :

## Bloc 0 — Auxiliaires privés (`_as3`)
- `m_pos_as3`, `index_pos_as3`, `index_odd_as3`, `u_odd_as3`, `exists_effective_abc_of_abc_as3`,
  `n_lt_euler_pow_cube_as3`, `le_pow_self_of_prime_pow_lt_as3` ;
- `alpha_one_index_ge_115831_as3` : relèvement inconditionnel `115831 ≤ P.index` pour tout `α = 1` ;
- `omega_two_cofactor_one_ge_three_explicit_bound_as3` : borne explicite `rad(d) < M₀ ^ 23 ∧ n < B`
  dans la strate `ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` ;
- `s_factor_abc_lt_M_as3` : majoration unifiée à `ε = 1 / 24` (`M = 3 ^ 25 * K (1 / 24) ^ 48 * S ^ 25`)
  pour `sB`, `sA` (`9 ≤ α`), et les facteurs individuels `s₀, s₁, s₂` (`17 ≤ α`).

## Bloc 1 — Socle inconditionnel v3, réduction aux 8 verrous enrichis & ponts T1b + T2 + T6
- `kuhnel_t2_upgrade_bridge_v3` ;
- `odd_perfect_unconditional_master_summary_v3` ;
- `odd_perfect_unconditional_locks_reduction_v3` ;
- `perfect_radical_all_perfect_summary_v3` ;
- `no_odd_perfect_alpha_one_of_effective_abc_below_parametric` ;
- `no_odd_perfect_alpha_one_of_effective_abc_below_10_pow_17`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_as3`) -/

private theorem m_pos_as3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_as3 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem odd_of_dvd_odd_as3 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_as3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_as3 hodd hd_dvd_n

private theorem u_odd_as3 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.u := by
  have hu_dvd_n : P.u ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hu_dvd_m : P.u ∣ P.m := by
      dsimp only [OddPerfectParams.m]
      exact ⟨P.s * P.v, by ring⟩
    exact dvd_mul_of_dvd_right (dvd_pow hu_dvd_m (by decide)) _
  exact odd_of_dvd_odd_as3 hodd hu_dvd_n

private theorem exists_effective_abc_of_abc_as3 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem n_lt_euler_pow_cube_as3 {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

private theorem factorization_le_one_of_squarefree_as3 {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem eq_of_squarefree_mul_sq_eq_as3 {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_as3 hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_as3 hs₂ hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

private theorem le_pow_self_of_prime_pow_lt_as3 {M B : ℕ} (hM : 0 < M) (hB : 1 ≤ B)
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

private theorem alpha_one_index_ge_115831_as3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 := by
  have hd_ge : 115831 ≤ P.index := by
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt' | hm_lt'
    · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hp_lt'
      have h2m : 2 * P.m ≤ P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.1.mp hp_lt
      have hm57915 : 57915 ≤ P.m := m_ge_57915 n hodd hperf P
      have hd_odd : Odd P.index := index_odd_as3 hodd P
      have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
      omega
    · have hm_lt : P.m < P.p := by rwa [hα1, pow_one] at hm_lt'
      have h13_16 : 13 ^ 16 ≤ P.index :=
        (dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt).2.2.1
      have h115831 : 115831 ≤ 13 ^ 5 := by norm_num
      have h13_5_16 : 13 ^ 5 ≤ 13 ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
  have hprod : P.p * P.index < 2 * P.m ^ 2 := by
    have h := (sigma_m_sq_lt_two_mul_m_sq n P).2
    rwa [hα1, pow_one] at h
  have hprod_lt : 115831 * P.p < 2 * P.m ^ 2 := by
    calc
      115831 * P.p ≤ P.index * P.p := Nat.mul_le_mul_right P.p hd_ge
      _ = P.p * P.index := mul_comm _ _
      _ < 2 * P.m ^ 2 := hprod
  exact ⟨hd_ge, hprod_lt⟩

private theorem omega_two_cofactor_one_ge_three_explicit_bound_as3 (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (M₀ B₀ B : ℕ)
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB : (B₀ ^ B₀) ^ 6 ≤ B)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hg1 : eulerGeneratorCofactor P q₀ = 1)
    (hcase : 3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)) :
    radical P.index < M₀ ^ 23 ∧ n < B := by
  set e₀ : ℕ := P.m.factorization q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hK6_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hM₀_ge1 : 1 ≤ M₀ := Nat.cast_pos.mp (lt_trans hK24_pos hM₀)
  have hM₀_rge1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM₀_ge1
  have hB₀_pos : 1 ≤ B₀ := Nat.cast_pos.mp (lt_trans (by positivity) hB₀)
  have htight_w2 := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
  have hp_lt : P.p < P.m := htight_w2.1.1
  have hlg := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have he₀_ge3 : 3 ≤ e₀ := by
    rcases hcase with he3 | ⟨hs1, hq1⟩
    · exact he3
    · have he8 := ((hlg.2.2.2.2.1 hs1).2.2.2.2.2.2.2 hq1).2.1
      exact le_trans (by decide : 3 ≤ 8) he8
  obtain ⟨q₁, q₂, hpf_d, hq₁_lt_q₂, hs_cases, _, _, hq01_imp, _, _⟩ :=
    alpha_one_omega_two_cofactor_one_structure n hodd hperf P hα1 hω2 q₀ hq₀ hp_dvd hg1
  have hq₁_prime : q₁.Prime :=
    Nat.prime_of_mem_primeFactors (by rw [hpf_d]; exact Finset.mem_insert_self q₁ {q₂})
  have hq₂_prime : q₂.Prime :=
    Nat.prime_of_mem_primeFactors
      (by rw [hpf_d]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := Nat.one_le_cast.mpr hq₁_prime.one_le
  have hq₂_ge1 : (1 : ℝ) ≤ (q₂ : ℝ) := Nat.one_le_cast.mpr hq₂_prime.one_le
  have hq₁_rpos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_prime.pos
  have hq₂_rpos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_prime.pos
  have hrad_eq : radical P.index = q₁ * q₂ := by
    unfold radical
    rw [hpf_d, Finset.prod_pair hq₁_lt_q₂.ne]
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  have hm₀_pf : m₀.primeFactors = P.m.primeFactors.erase q₀ := hm₀_spec.2.2.2.1
  have hm₀_fact : ∀ r ∈ m₀.primeFactors, m₀.factorization r = P.m.factorization r :=
    hm₀_spec.2.2.2.2.2.2.1
  have hq₀_lt_of_s_le : P.s ≤ q₀ → q₀ < M₀ ^ 5 := by
    intro hsq₀
    have hq11 := ((alpha_one_cofactor_one_tight_abc_and_baker_bounds n hodd hperf P hα1 hp_lt q₀
      hq₀ hp_dvd hg1).1 K hABC).2.1 hsq₀ he₀_ge3 |>.2.1
    have hK_pow : K (1 / 24) ^ 48 < (M₀ : ℝ) ^ 48 :=
      pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 48 ≠ 0)
    have hM_pow : (M₀ : ℝ) ^ 48 ≤ ((M₀ ^ 5 : ℕ) : ℝ) ^ 11 := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hM₀_rge1 (by decide)
    have hlt11 : (q₀ : ℝ) ^ 11 < ((M₀ ^ 5 : ℕ) : ℝ) ^ 11 :=
      lt_of_lt_of_le (lt_trans hq11 hK_pow) hM_pow
    exact Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 11 (Nat.cast_nonneg _) hlt11)
  have hq₂_abc_of_q₀_eq1 : q₀ = q₁ → (q₂ : ℝ) ^ 22 < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 := by
    intro hq01
    obtain ⟨_, ⟨b, hb_eq, _, hb_ge3, _⟩, _⟩ := hq01_imp hq01
    have hq₂_mem_d : q₂ ∈ P.index.primeFactors := by
      rw [hpf_d]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
    have hq₂_mem_m : q₂ ∈ P.m.primeFactors := by
      have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hq₂_prime, hq₂_prime.dvd_of_dvd_pow
          (dvd_trans (Nat.dvd_of_mem_primeFactors hq₂_mem_d) hd_dvd_m2), (m_pos_as3 P).ne'⟩
    have hq₂_mem_m₀ : q₂ ∈ m₀.primeFactors := by
      rw [hm₀_pf]
      exact Finset.mem_erase.mpr ⟨by omega, hq₂_mem_m⟩
    have he₂_pos : 1 ≤ P.m.factorization q₂ :=
      (hq₂_prime.dvd_iff_one_le_factorization (m_pos_as3 P).ne').mp
        (Nat.dvd_of_mem_primeFactors hq₂_mem_m)
    have hσ2_eq : σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b := by
      rwa [← hm₀_fact q₂ hq₂_mem_m₀]
    have hrad_σ2 : radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤ q₁ := by
      rw [hσ2_eq]
      exact le_trans (radical_pow_le b)
        (Nat.le_of_dvd hq₁_prime.pos (radical_dvd_self hq₁_prime.ne_zero).1)
    have hrad_nat : q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) ≤
        q₂ ^ 2 * q₁ := by
      calc
        q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂)))
          ≤ q₂ * q₂ * q₁ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left q₂ (Nat.sub_le q₂ 1)) hrad_σ2
        _ = q₂ ^ 2 * q₁ := by ring
    have hrad_r :
        ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
          (q₂ : ℝ) ^ 2 * (q₁ : ℝ) := by
      have hcast :
          ((q₂ * (q₂ - 1) * radical (σ 1 (q₂ ^ (2 * P.m.factorization q₂))) : ℕ) : ℝ) ≤
            ((q₂ ^ 2 * q₁ : ℕ) : ℝ) := by
        exact_mod_cast hrad_nat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have habc := (per_component_abc_bound K hABC n hodd hperf P q₂ hq₂_mem_m (1 / 24)
      (by norm_num)).1
    have hstep : (q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1) <
        K (1 / 24) * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24) := by
      have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
      rw [h25] at habc
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 25 / 24)
      exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK24_pos.le)
    have hpow24 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 24 ≠ 0)
    have hL24 : ((q₂ : ℝ) ^ (2 * P.m.factorization q₂ + 1)) ^ 24 =
        (q₂ : ℝ) ^ (48 * P.m.factorization q₂ - 26) * (q₂ : ℝ) ^ 50 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hR24 : (K (1 / 24) * ((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24)) ^ 24 =
        (K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25) * (q₂ : ℝ) ^ 50 := by
      rw [mul_pow, ← Real.rpow_natCast (((q₂ : ℝ) ^ 2 * (q₁ : ℝ)) ^ ((25 : ℝ) / 24)) 24,
        ← Real.rpow_mul (by positivity)]
      have h25 : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
      rw [h25, Real.rpow_natCast, mul_pow, ← pow_mul]
      ring
    rw [hL24, hR24] at hpow24
    have hmain : (q₂ : ℝ) ^ (48 * P.m.factorization q₂ - 26) < K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 :=
      lt_of_mul_lt_mul_right hpow24 (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ hq₂_ge1 (by omega)) hmain
  have hrad_lt : radical P.index < M₀ ^ 23 := by
    have hq₀_mem_d : q₀ ∈ P.index.primeFactors := by
      have hd_eq : P.index = σ 1 (m₀ ^ 2) := hlg.1.2.1
      have hq₀_dvd : q₀ ∣ P.index := hd_eq ▸ hlg.1.2.2.1
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq₀, hq₀_dvd, (index_pos_as3 P).ne'⟩
    have hq₀_cases : q₀ = q₁ ∨ q₀ = q₂ := by
      rw [hpf_d, Finset.mem_insert, Finset.mem_singleton] at hq₀_mem_d
      exact hq₀_mem_d
    rcases hs_cases with hs1 | ⟨hsq1, hq02⟩ | ⟨hsq2, hq01⟩
    · rcases hq₀_cases with hq01 | hq02
      · have hsq₀ : P.s ≤ q₀ := by rw [hs1]; exact (Nat.prime_of_mem_primeFactors hq₀).one_le
        have hq₁_lt : q₁ < M₀ ^ 5 := hq01 ▸ hq₀_lt_of_s_le hsq₀
        have hq₂_22 := hq₂_abc_of_q₀_eq1 hq01
        have hq₁_rlt : (q₁ : ℝ) < ((M₀ ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq₁_lt
        have hq₂_bound : (q₂ : ℝ) ^ 22 < ((M₀ ^ 7 : ℕ) : ℝ) ^ 22 := by
          have h1 : K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 <
              (M₀ : ℝ) ^ 24 * ((M₀ ^ 5 : ℕ) : ℝ) ^ 25 :=
            mul_lt_mul' (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 24 ≠ 0)).le
              (pow_lt_pow_left₀ hq₁_rlt hq₁_rpos.le (by decide : 25 ≠ 0))
              (pow_nonneg hq₁_rpos.le 25) (pow_pos (by positivity) 24)
          have h2 : (M₀ : ℝ) ^ 24 * ((M₀ ^ 5 : ℕ) : ℝ) ^ 25 ≤ ((M₀ ^ 7 : ℕ) : ℝ) ^ 22 := by
            rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ hM₀_rge1 (by decide)
          exact lt_of_lt_of_le (lt_trans hq₂_22 h1) h2
        have hq₂_lt : q₂ < M₀ ^ 7 :=
          Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 22 (Nat.cast_nonneg _) hq₂_bound)
        calc
          radical P.index = q₁ * q₂ := hrad_eq
          _ < M₀ ^ 5 * M₀ ^ 7 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
          _ = M₀ ^ 12 := (pow_add M₀ 5 7).symm
          _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
      · have hsq₀ : P.s ≤ q₀ := by rw [hs1]; exact (Nat.prime_of_mem_primeFactors hq₀).one_le
        have hq₂_lt : q₂ < M₀ ^ 5 := hq02 ▸ hq₀_lt_of_s_le hsq₀
        have hq₁_lt : q₁ < M₀ ^ 5 := lt_trans hq₁_lt_q₂ hq₂_lt
        calc
          radical P.index = q₁ * q₂ := hrad_eq
          _ < M₀ ^ 5 * M₀ ^ 5 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
          _ = M₀ ^ 10 := (pow_add M₀ 5 5).symm
          _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
    · have hsq₀ : P.s ≤ q₀ := by rw [hsq1, hq02]; exact le_of_lt hq₁_lt_q₂
      have hq₂_lt : q₂ < M₀ ^ 5 := hq02 ▸ hq₀_lt_of_s_le hsq₀
      have hq₁_lt : q₁ < M₀ ^ 5 := lt_trans hq₁_lt_q₂ hq₂_lt
      calc
        radical P.index = q₁ * q₂ := hrad_eq
        _ < M₀ ^ 5 * M₀ ^ 5 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
        _ = M₀ ^ 10 := (pow_add M₀ 5 5).symm
        _ ≤ M₀ ^ 23 := Nat.pow_le_pow_right hM₀_ge1 (by decide)
    · have hABC_cof :=
        (alpha_one_generator_cofactor_abc_bounds K hABC n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
          (1 / 24) (by norm_num)
      have hcof1 := hABC_cof.1
      rw [hg1, one_pow, one_mul, hsq2, hq01] at hcof1
      have hpow24 := pow_lt_pow_left₀ hcof1 (by positivity) (by decide : 24 ≠ 0)
      have he₀_eq1 : P.m.factorization q₁ = e₀ := by rw [← hq01]
      have hL24 : ((q₁ : ℝ) ^ (4 * e₀ + 2)) ^ 24 =
          (q₁ : ℝ) ^ (46 * e₀ - 102) * (q₁ : ℝ) ^ ((2 * e₀ + 6) * 25) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have h125 : (1 + 1 / 24 : ℝ) * (24 : ℕ) = (25 : ℕ) := by norm_num
      have hR24 :
          (K (1 / 24) ^ 2 * (q₂ : ℝ) ^ (1 + 1 / 24 : ℝ) *
            (q₁ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / 24))) ^ 24 =
          K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 * (q₁ : ℝ) ^ ((2 * e₀ + 6) * 25) := by
        rw [mul_pow, mul_pow, ← pow_mul,
          ← Real.rpow_natCast ((q₂ : ℝ) ^ (1 + 1 / 24 : ℝ)) 24,
          ← Real.rpow_mul hq₂_rpos.le, h125, Real.rpow_natCast,
          ← Real.rpow_natCast ((q₁ : ℝ) ^ (((2 * e₀ + 6 : ℕ) : ℝ) * (1 + 1 / 24))) 24,
          ← Real.rpow_mul hq₁_rpos.le, mul_assoc (((2 * e₀ + 6 : ℕ) : ℝ)) (1 + 1 / 24) (24 : ℕ),
          h125]
        have hexp : ((2 * e₀ + 6 : ℕ) : ℝ) * ((25 : ℕ) : ℝ) =
            (((2 * e₀ + 6) * 25 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_natCast]
      rw [he₀_eq1] at hpow24
      rw [hL24, hR24] at hpow24
      have hq₁_main : (q₁ : ℝ) ^ (46 * e₀ - 102) < K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 :=
        lt_of_mul_lt_mul_right hpow24 (by positivity)
      have hq₁_36 : (q₁ : ℝ) ^ 36 < K (1 / 24) ^ 48 * (q₂ : ℝ) ^ 25 :=
        lt_of_le_of_lt (pow_le_pow_right₀ hq₁_ge1 (by omega)) hq₁_main
      have hq₁_792 : (q₁ : ℝ) ^ 792 < K (1 / 24) ^ 1056 * (q₂ : ℝ) ^ 550 := by
        have hpow22 := pow_lt_pow_left₀ hq₁_36 (by positivity) (by decide : 22 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow22
        simpa only [show 36 * 22 = 792 by decide, show 48 * 22 = 1056 by decide,
          show 25 * 22 = 550 by decide] using hpow22
      have hq₂_22 := hq₂_abc_of_q₀_eq1 hq01
      have hq₂_pow25 : (q₂ : ℝ) ^ 550 < K (1 / 24) ^ 600 * (q₁ : ℝ) ^ 625 := by
        have hpow25 := pow_lt_pow_left₀ hq₂_22 (by positivity) (by decide : 25 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hpow25
        simpa only [show 22 * 25 = 550 by decide, show 24 * 25 = 600 by decide,
          show 25 * 25 = 625 by decide] using hpow25
      have hq₁_comb : (q₁ : ℝ) ^ 792 < K (1 / 24) ^ 1656 * (q₁ : ℝ) ^ 625 := by
        have hmul := mul_lt_mul_of_pos_left hq₂_pow25 (pow_pos hK24_pos 1056)
        have hlt := lt_trans hq₁_792 hmul
        have hR : K (1 / 24) ^ 1056 * (K (1 / 24) ^ 600 * (q₁ : ℝ) ^ 625) =
            K (1 / 24) ^ 1656 * (q₁ : ℝ) ^ 625 := by
          rw [← mul_assoc, ← pow_add]
        rwa [hR] at hlt
      have hq₁_167 : (q₁ : ℝ) ^ 167 < K (1 / 24) ^ 1656 := by
        have hL : (q₁ : ℝ) ^ 792 = (q₁ : ℝ) ^ 167 * (q₁ : ℝ) ^ 625 := by
          rw [← pow_add]
        rw [hL] at hq₁_comb
        exact lt_of_mul_lt_mul_right hq₁_comb (by positivity)
      have hq₁_bound : (q₁ : ℝ) ^ 167 < ((M₀ ^ 10 : ℕ) : ℝ) ^ 167 := by
        have hK_pow : K (1 / 24) ^ 1656 < (M₀ : ℝ) ^ 1656 :=
          pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 1656 ≠ 0)
        have hM_pow : (M₀ : ℝ) ^ 1656 ≤ ((M₀ ^ 10 : ℕ) : ℝ) ^ 167 := by
          rw [Nat.cast_pow, ← pow_mul]
          exact pow_le_pow_right₀ hM₀_rge1 (by decide)
        exact lt_of_lt_of_le (lt_trans hq₁_167 hK_pow) hM_pow
      have hq₁_lt : q₁ < M₀ ^ 10 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 167 (Nat.cast_nonneg _) hq₁_bound)
      have hq₁_rlt : (q₁ : ℝ) < ((M₀ ^ 10 : ℕ) : ℝ) := by exact_mod_cast hq₁_lt
      have hq₂_bound : (q₂ : ℝ) ^ 22 < ((M₀ ^ 13 : ℕ) : ℝ) ^ 22 := by
        have h1 : K (1 / 24) ^ 24 * (q₁ : ℝ) ^ 25 <
            (M₀ : ℝ) ^ 24 * ((M₀ ^ 10 : ℕ) : ℝ) ^ 25 :=
          mul_lt_mul' (pow_lt_pow_left₀ hM₀ hK24_pos.le (by decide : 24 ≠ 0)).le
            (pow_lt_pow_left₀ hq₁_rlt hq₁_rpos.le (by decide : 25 ≠ 0))
            (pow_nonneg hq₁_rpos.le 25) (pow_pos (by positivity) 24)
        have h2 : (M₀ : ℝ) ^ 24 * ((M₀ ^ 10 : ℕ) : ℝ) ^ 25 ≤ ((M₀ ^ 13 : ℕ) : ℝ) ^ 22 := by
          rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hM₀_rge1 (by decide)
        exact lt_of_lt_of_le (lt_trans hq₂_22 h1) h2
      have hq₂_lt : q₂ < M₀ ^ 13 :=
        Nat.cast_lt.mp (lt_of_pow_lt_pow_left₀ 22 (Nat.cast_nonneg _) hq₂_bound)
      calc
        radical P.index = q₁ * q₂ := hrad_eq
        _ < M₀ ^ 10 * M₀ ^ 13 := Nat.mul_lt_mul'' hq₁_lt hq₂_lt
        _ = M₀ ^ 23 := (pow_add M₀ 10 13).symm
  have hm₀_lt_B₀ : ∀ r ∈ m₀.primeFactors, r ^ (2 * m₀.factorization r) < B₀ := by
    intro r hr_m₀
    have hr_erase : r ∈ P.m.primeFactors.erase q₀ := hm₀_pf ▸ hr_m₀
    rcases Finset.mem_erase.mp hr_erase with ⟨hr_ne, hr_m⟩
    obtain ⟨_, _, _, huniq, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have hr_ndvd : ¬ (P.p ∣ σ 1 (r ^ (2 * P.m.factorization r))) := fun h ↦
      hr_ne ((huniq r hr_m h).trans (huniq q₀ hq₀ hp_dvd).symm)
    have hcomp :=
      ((per_component_abc_radical_index_bounds K hABC n hodd hperf P r hr_m).2.2.2 hr_ndvd).2.1
    have hrad_r : (radical P.index : ℝ) ≤ ((M₀ ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt hrad_lt
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 7
    have hlt : ((r ^ (2 * m₀.factorization r) : ℕ) : ℝ) < (B₀ : ℝ) := by
      rw [hm₀_fact r hr_m₀, Nat.cast_pow]
      exact lt_trans
        (lt_of_lt_of_le hcomp (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK6_pos.le 6))) hB₀
    exact Nat.cast_lt.mp hlt
  have hm₀_le : m₀ ≤ B₀ ^ B₀ := le_pow_self_of_prime_pow_lt_as3 hm₀_pos hB₀_pos hm₀_lt_B₀
  have htight := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have h3n_lt : 3 * n < 2 * m₀ ^ 6 := htight.2.1.2.2.2
  have hn_lt_m₀6 : n < m₀ ^ 6 := by omega
  have hn_lt_B : n < B := by
    calc
      n < m₀ ^ 6 := hn_lt_m₀6
      _ ≤ (B₀ ^ B₀) ^ 6 := Nat.pow_le_pow_left hm₀_le 6
      _ ≤ B := hB
  exact ⟨hrad_lt, hn_lt_B⟩

private theorem s_factor_abc_lt_M_as3 (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (S : ℕ) :
    let M : ℝ := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25
    (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → sB ≤ S →
      ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
    (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
      sA ≤ S → ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
    (17 ≤ P.α → 3 ∣ (P.α + 1) / 2 →
      (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 →
        s₀ ≤ S → ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
      (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
        s₁ ≤ S → ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3)) ∧
      (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ →
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
        s₂ ≤ S → ((P.p ^ P.α : ℕ) : ℝ) < M ∧ (P.m < P.p ^ P.α → (n : ℝ) < M ^ 3))) := by
  intro M
  have hK_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hpα_ge1 : (1 : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow P.α P.p P.hp_prime.pos)
  have hcube : ∀ (_ : ((P.p ^ P.α : ℕ) : ℝ) < M), P.m < P.p ^ P.α → (n : ℝ) < M ^ 3 := by
    intro hpa_lt hm_lt
    have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      have hcast : (n : ℝ) < (((P.p ^ P.α) ^ 3 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (n_lt_euler_pow_cube_as3 P hm_lt)
      rwa [Nat.cast_pow] at hcast
    exact lt_trans hnr (pow_lt_pow_left₀ hpa_lt (Nat.cast_nonneg _) (by decide : 3 ≠ 0))
  have hT5 := alpha_ge_five_half_equations_abc_one_twentyfourth_bounds K hABC n P hα5
  dsimp only at hT5
  refine ⟨?_, ?_, ?_⟩
  · intro sB y hsB_pos hy_pos hB_eq hsB_le
    have hpa3 := (hT5.1 sB y hsB_pos hy_pos hB_eq).2.2.1
    have hsB_r : (sB : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hsB_le (le_max_left S 1))
    have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 :=
      le_self_pow₀ hpα_ge1 (by decide)
    have hM_lt : ((P.p ^ P.α : ℕ) : ℝ) < M := by
      calc
        ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := hpa_le
        _ < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 := hpa3
        _ ≤ M := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg sB) hsB_r 25) (by positivity)
    exact ⟨hM_lt, hcube hM_lt⟩
  · intro hα9 sA x hsA_pos hx_pos hA_eq hsA_le
    have hpa4 := ((hT5.2 sA x hsA_pos hx_pos hA_eq).2 hα9).2.1
    have hsA_r : (sA : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hsA_le (le_max_left S 1))
    have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
      le_self_pow₀ hpα_ge1 (by decide)
    have hK_le : K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ≤ M := by
      calc
        K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 := by ring
        _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (pow_le_pow_left₀ (Nat.cast_nonneg sA) hsA_r 25) (by positivity) (by positivity)
    have hM_lt : ((P.p ^ P.α : ℕ) : ℝ) < M := lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
    exact ⟨hM_lt, hcube hM_lt⟩
  · intro hα17 hk3
    have hT6 := alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds K hABC n P hα17 hk3
    dsimp only at hT6
    refine ⟨?_, ?_, ?_⟩
    · intro s₀ y₀ hs₀_pos hy₀_pos hF0 hs₀_le
      have hpa1 := (hT6.2.2.2.1 s₀ y₀ hs₀_pos hy₀_pos hF0).2.2.1
      have hs₀_r : (s₀ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hs₀_le (le_max_left S 1))
      have hM_lt : ((P.p ^ P.α : ℕ) : ℝ) < M := lt_of_lt_of_le hpa1
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg s₀) hs₀_r 25) (by positivity))
      exact ⟨hM_lt, hcube hM_lt⟩
    · intro s₁ z₁ hs₁_pos hz₁_pos hF1 hs₁_le
      have hpa4 := (hT6.2.2.2.2.1 s₁ z₁ hs₁_pos hz₁_pos hF1).2.2.1
      have hs₁_r : (s₁ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hs₁_le (le_max_left S 1))
      have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
        le_self_pow₀ hpα_ge1 (by decide)
      have h2_le : 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ≤ M :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (pow_le_pow_left₀ (Nat.cast_nonneg s₁) hs₁_r 25) (by positivity) (by positivity)
      have hM_lt : ((P.p ^ P.α : ℕ) : ℝ) < M := lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) h2_le
      exact ⟨hM_lt, hcube hM_lt⟩
    · intro s₂ z₂ hs₂_pos hz₂_pos hF2 hs₂_le
      have hpa4 := (hT6.2.2.2.2.2 s₂ z₂ hs₂_pos hz₂_pos hF2).2.2.1
      have hs₂_r : (s₂ : ℝ) ≤ ((max S 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hs₂_le (le_max_left S 1))
      have hpa_le : ((P.p ^ P.α : ℕ) : ℝ) ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 := by
        calc
          ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ 4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 :=
              mul_le_mul (by norm_num) (le_self_pow₀ hpα_ge1 (by decide))
                (by positivity) (by positivity)
      have hK_le : K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ≤ M := by
        calc
          K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 = 1 * K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 := by ring
          _ ≤ 3 ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                (pow_le_pow_left₀ (Nat.cast_nonneg s₂) hs₂_r 25) (by positivity) (by positivity)
      have hM_lt : ((P.p ^ P.α : ℕ) : ℝ) < M := lt_of_lt_of_le (lt_of_le_of_lt hpa_le hpa4) hK_le
      exact ⟨hM_lt, hcube hM_lt⟩

/-! ### Bloc 1 — Socle inconditionnel v3, réduction aux 8 verrous enrichis & ponts T1b + T2 + T6 -/

/-- **[Bloc 1 — T1.0 (Pont paramétré Kühnel T1b + T2 `10 ^ 17`)]** :
Relève `10 ^ 17 ≤ n`, `6 ≤ omega n`, `15 ≤ bigOmega n`, `5 ≤ α → 19 ≤ bigOmega n`,
`1969111 ≤ P.index` (`1405 ≤ P.u`, `1974025 ≤ P.index` si `P.s = 1`), `993 ≤ m₀`
(`1053 ≤ m₀` si `P.s = 1`), et abaisse le seuil Lock A à `K (2 / 11) ^ 12 ≤ 10 ^ 17`. -/
theorem kuhnel_t2_upgrade_bridge_v3
    (hk6 : ∀ n : ℕ, Odd n → Nat.Perfect n → 6 ≤ omega n)
    (hm984 : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 984555 ≤ P.m)
    (hBelow17 : GoalNoOddPerfectBelowStmt (10 ^ 17)) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      10 ^ 17 ≤ n ∧
      6 ≤ omega n ∧ 15 ≤ bigOmega n ∧
      (5 ≤ P.α → 19 ≤ bigOmega n) ∧
      (P.α = 1 →
        1969111 ≤ P.index ∧ 1969111 * P.p < 2 * P.m ^ 2 ∧
        (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) ∧
        (P.p < P.m → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          eulerGeneratorCofactor P q₀ = 1 →
          993 ≤ nonGeneratorPart P q₀ ∧
          (P.s = 1 → 1053 ≤ nonGeneratorPart P q₀)))) ∧
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      K (2 / 11) ^ 12 ≤ ((10 ^ 17 : ℕ) : ℝ) →
      GoalNoOddPerfectSmallEulerPowerStmt → GoalNoOddPerfectAlphaOneStmt) := by
  refine ⟨?_, fun K hABC hB hSmall ↦
    no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC (10 ^ 17) hB hBelow17 hSmall⟩
  intro n hodd hperf P
  have hn17 : 10 ^ 17 ≤ n := by
    by_contra hlt
    exact hBelow17 n (by omega) hodd hperf
  have hω6 : 6 ≤ omega n := hk6 n hodd hperf
  have hBO := odd_perfect_bigOmega_lower_bounds_tight n hodd hperf P
  have hΩ15 : 15 ≤ bigOmega n := by have := hBO.2.1; omega
  have hΩ19 : 5 ≤ P.α → 19 ≤ bigOmega n := fun hα5 ↦ by
    have := (hBO.2.2.2.1 hα5).1
    omega
  refine ⟨hn17, hω6, hΩ15, hΩ19, fun hα1 ↦ ?_⟩
  have hm984_n : 984555 ≤ P.m := hm984 n hodd hperf P
  have hd_odd : Odd P.index := index_odd_as3 hodd P
  have hu_odd : Odd P.u := u_odd_as3 hodd P
  have hd_ge : 1969111 ≤ P.index := by
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt' | hm_lt'
    · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hp_lt'
      have h2m : 2 * P.m ≤ P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.1.mp hp_lt
      have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
      omega
    · have hm_lt : P.m < P.p := by rwa [hα1, pow_one] at hm_lt'
      have h13_16 : 13 ^ 16 ≤ P.index :=
        (dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt).2.2.1
      have h1969111 : 1969111 ≤ 13 ^ 6 := by norm_num
      have h13_6_16 : 13 ^ 6 ≤ 13 ^ 16 := Nat.pow_le_pow_right (by decide) (by decide)
      omega
  have hprod : P.p * P.index < 2 * P.m ^ 2 := by
    have h := (sigma_m_sq_lt_two_mul_m_sq n P).2
    rwa [hα1, pow_one] at h
  have hd_prod : 1969111 * P.p < 2 * P.m ^ 2 := by
    calc
      1969111 * P.p ≤ P.index * P.p := Nat.mul_le_mul_right P.p hd_ge
      _ = P.p * P.index := mul_comm _ _
      _ < 2 * P.m ^ 2 := hprod
  have hs1_part : P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2 := by
    intro hs1
    have hd_eq : P.index = P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      rw [hs1, one_mul]
    have hu_ge : 1405 ≤ P.u := by
      by_contra hlt
      have hmod : P.u % 2 = 1 := Nat.odd_iff.mp hu_odd
      have hle : P.u ≤ 1403 := by omega
      have hsq : P.u ^ 2 ≤ 1403 ^ 2 := Nat.pow_le_pow_left hle 2
      have hnum : 1403 ^ 2 < 1969111 := by norm_num
      rw [hd_eq] at hd_ge
      omega
    have hd_ge2 : 1974025 ≤ P.index := by
      calc
        1974025 = 1405 ^ 2 := by norm_num
        _ ≤ P.u ^ 2 := Nat.pow_le_pow_left hu_ge 2
        _ = P.index := hd_eq.symm
    have hd_prod2 : 1974025 * P.p < 2 * P.m ^ 2 := by
      calc
        1974025 * P.p ≤ P.index * P.p := Nat.mul_le_mul_right P.p hd_ge2
        _ = P.p * P.index := mul_comm _ _
        _ < 2 * P.m ^ 2 := hprod
    exact ⟨hu_ge, hd_ge2, hd_prod2⟩
  refine ⟨hd_ge, hd_prod, hs1_part, ?_⟩
  intro hp_lt q₀ hq₀ hp_dvd hg1
  set m₀ : ℕ := nonGeneratorPart P q₀
  have hco := alpha_one_large_m_cofactor_one_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have hm₀_spec := alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hσ_eq : P.index = σ 1 (m₀ ^ 2) := hco.1.2.1
  have hσ_lt : σ 1 (m₀ ^ 2) < 2 * m₀ ^ 2 := hm₀_spec.2.2.2.2.2.2.2.2.2.1
  have hm₀_993 : 993 ≤ m₀ := by
    by_contra hlt
    have hle : m₀ ≤ 992 := by omega
    have hsq : 2 * m₀ ^ 2 ≤ 2 * 992 ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
    have hnum : 2 * 992 ^ 2 < 1969111 := by norm_num
    rw [hσ_eq] at hd_ge
    omega
  refine ⟨hm₀_993, fun hs1 ↦ ?_⟩
  have htight := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
  have h27n : 27 * n < 2 * m₀ ^ 6 := (htight.2.2.1 hs1).2.2.2.2
  have hm₀_odd : Odd m₀ := hco.2.2.1.2.2.1
  by_contra hlt
  have hmod : m₀ % 2 = 1 := Nat.odd_iff.mp hm₀_odd
  have hle : m₀ ≤ 1051 := by omega
  have hpow6 : 2 * m₀ ^ 6 ≤ 2 * 1051 ^ 6 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 6)
  have hnum : 2 * 1051 ^ 6 < 27 * 10 ^ 17 := by norm_num
  omega

/-- **[Bloc 1 — T1.1 (Socle inconditionnel v3 unifié)]** :
Agrège l'ensemble des bornes inconditionnelles v2, la percée radicale **T6** (`(radical n) ^ 62 < n ^ 39`,
quotients `15/21/35/77`, hiérarchie de Zelinsky, `968877`, `34453125`, `463203125`, `(radical n) ^ 8 < n ^ 5`),
les régimes serrés **T3** (`α = 1`) et **T4** (`5 ≤ α`), et le relèvement **T1b + T2**
(`10 ^ 17 ≤ n`, `6 ≤ omega n`, `15 ≤ bigOmega n`, `5 ≤ α → 19 ≤ bigOmega n`, `984555 ≤ P.m`,
`1969111 ≤ P.index`, `1405 ≤ P.u`, `1974025 ≤ P.index`, `993 ≤ m₀`, `1053 ≤ m₀`). -/
theorem odd_perfect_unconditional_master_summary_v3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Socle v2 + relèvement T1b/T2
    (10 ^ 17 ≤ n ∧
      6 ≤ omega n ∧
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
      (2 * omega n + 3 ≤ bigOmega n ∧ 15 ≤ bigOmega n) ∧
      984555 ≤ P.m ∧ 15 ≤ P.index ∧ 15 * P.p ^ P.α < 2 * P.m ^ 2) ∧
    -- (2) Percée radicale T6 : rad^62 < n^39, quotients 15/21/35/77, hiérarchie Zelinsky
    ((radical n) ^ 62 < n ^ 39 ∧
      (radical n) ^ 30 < n ^ 19 ∧
      (radical n) ^ 14 < n ^ 9 ∧
      (radical n) ^ 26 < n ^ 17 ∧
      15 * radical P.m ≤ P.m ∧
      (¬ (5 ∣ P.m) → 21 * radical P.m ≤ P.m) ∧
      (¬ (3 ∣ P.m) → 35 * radical P.m ≤ P.m) ∧
      (¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 * radical P.m ≤ P.m) ∧
      225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
      (P.p ≤ nthLargestPrimeFactor n 2 → 15 ^ 5 * (radical n) ^ 5 < n ^ 3) ∧
      (P.p ≤ nthLargestPrimeFactor n 3 → 225 ^ 6 * (radical n) ^ 12 < n ^ 7) ∧
      (∀ k : ℕ, 1 ≤ k → P.p ≤ nthLargestPrimeFactor n k →
        (15 * radical n) ^ (2 * k - 1) < n ^ k)) ∧
    -- (3) Régime α = 1 serré (T3 + relèvement T2)
    (P.α = 1 →
      1969111 ≤ P.index ∧ 1969111 * P.p < 2 * P.m ^ 2 ∧ 4 * n < 5 * P.index ^ 3 ∧
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) ∧
      (omega P.index = 2 →
        P.p < P.m ∧ (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index) ∧
        ∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧ 35 ≤ q₁ * q₂ ∧
          (q₁ = 3 → 13 ≤ q₂) ∧ (q₁ = 5 → 31 ≤ q₂)) ∧
      (P.p < P.m → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6))) ∧
    -- (4) Régime 5 ≤ α serré (T4 + T6 + T1b)
    (5 ≤ P.α →
      3 ≤ P.s ∧ ¬ (P.s ∣ P.p + 1) ∧ P.p ^ 2 < P.m ∧ 15 * P.s ≤ P.m ∧
      2 * omega n + 7 ≤ bigOmega n ∧ 19 ≤ bigOmega n ∧
      968877 * (radical n) ^ 2 ≤ n ∧ (radical n) ^ 8 < n ^ 5 ∧
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) ∧
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) ∧
      (3 ∣ (P.α + 1) / 2 →
        13 ≤ P.p ∧ 3 ∣ n ∧ n % 36 = 9 ∧ 217 ≤ P.s ∧ 217 ≤ radical P.index ∧
        (P.p % 7 ≠ 1 → 7 ∣ n ∧ ¬ (5 ∣ n) ∧ 6 ≤ omega n ∧ 19 ≤ bigOmega n)) ∧
      (¬ (3 ∣ (P.α + 1) / 2) → 9 ≤ P.α)) := by
  have hv2 := odd_perfect_unconditional_master_summary_v2 n hodd hperf P
  rcases hv2 with ⟨_, _, h8ω, h6ω, h15ω, h27ω, hgrun, hniel, hp3, hz2, hz12, hz3, hzk,
    hrob1, hrob2, hrob3, h15radm, h225rad, ⟨hBO1, _⟩, _, hd15, h15p, hrad14, hrad26,
    hv2_α1_fn, hv2_α5_fn⟩
  have hT2 := (kuhnel_t2_upgrade_bridge_v3 kuhnel_omega_ge_six m_ge_984555
    no_odd_perfect_below_10_pow_17).1 n hodd hperf P
  rcases hT2 with ⟨hn17, hω6, hΩ15, hΩ19, hT2_α1⟩
  have hrad62 := odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine n hodd hperf
  have hrad30 := odd_perfect_radical_pow_thirty_lt_pow_nineteen n hodd hperf
  have hquot := radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P
  have hzel := odd_perfect_radical_bounds_of_zelinsky_prime_hierarchy n hodd hperf P
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hn17, hω6, h8ω, h6ω, h15ω, h27ω, hgrun, hniel, hp3, hz2, hz12, hz3, hzk,
      hrob1, hrob2, hrob3, ⟨hBO1, hΩ15⟩, m_ge_984555 n hodd hperf P, hd15, h15p⟩
  · exact ⟨hrad62, hrad30, hrad14, hrad26,
      hquot.1, hquot.2.1, hquot.2.2.1, hquot.2.2.2.1,
      h225rad, hzel.1, hzel.2.1, hzel.2.2⟩
  · intro hα1
    obtain ⟨hd_ge, hd_prod, hs1_part, hm₀_part⟩ := hT2_α1 hα1
    have hv2_α1 := hv2_α1_fn hα1
    refine ⟨hd_ge, hd_prod, hv2_α1.2.2, hs1_part, ?_, ?_⟩
    · intro hω2
      have ht2 := alpha_one_omega_index_eq_two_tight n hodd hperf P hα1 hω2
      obtain ⟨q₁, q₂, hpf, hq12, h35, _, _, _, _, _, hq1_3, hq1_5, _⟩ := ht2.2
      exact ⟨ht2.1.1, fun hs1 ↦ ⟨(hs1_part hs1).1, (hs1_part hs1).2.1⟩,
        q₁, q₂, hpf, hq12, h35,
        fun h3 ↦ (hq1_3 h3).2.2.2.2.2.2.1,
        fun h5 ↦ (hq1_5 h5).1⟩
    · intro hp_lt q₀ hq₀ hp_dvd hg1
      have hm₀_bd := hm₀_part hp_lt q₀ hq₀ hp_dvd hg1
      have htc := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀ hq₀ hp_dvd hg1
      refine ⟨hm₀_bd.1, htc.2.1.2.2.2, htc.2.2.2.1, fun hs1 ↦ ?_⟩
      exact ⟨(hs1_part hs1).1, (hs1_part hs1).2.1, hm₀_bd.2 hs1, (htc.2.2.1 hs1).2.2.2.2⟩
  · intro hα5
    have hv2_α5 := hv2_α5_fn hα5
    have hcoup := alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5
    have hq5 := hquot.2.2.2.2 hα5
    refine ⟨hv2_α5.1, hv2_α5.2.1, hv2_α5.2.2.1, hcoup.1, hcoup.2.2.2.1, hΩ19 hα5,
      hq5.1, hq5.2.2.2, hq5.2.1, hq5.2.2.1, ?_, ?_⟩
    · intro hk3
      have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
      have hcoup3 := hcoup.2.2.2.2.2.2 hk3
      exact ⟨hsr.2.2.2.2.1, hsr.2.1, hsr.2.2.1, hcoup3.1, hcoup3.2.1, fun hp7 ↦ by
        have h7 := hcoup3.2.2.2.2.2.2 hp7
        exact ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.2⟩⟩
    · intro hnk3
      exact (alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hnk3).1

/-- **[Bloc 1 — T1.2 (Réduction inconditionnelle aux 8 verrous enrichis v3)]** :
Réduit inconditionnellement `OddPerfectTarget` aux 8 sous-verrous disjoints et exhaustifs
enrichis par **T1b**, **T2**, **T3**, **T4** et **T6**. -/
theorem odd_perfect_unconditional_locks_reduction_v3
    (hLockA : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.m < P.p → P.s = 1 → P.v < P.u → P.u < 2 * P.v →
      omega P.index = 1 → 13 ^ 16 ≤ P.index → 10 ^ 53 < n → P.p % 16 = 1 →
      6 ≤ omega n → 15 ≤ bigOmega n →
      2 * (radical n) ^ 48 < 25 * n ^ 25 → (radical n) ^ 62 < n ^ 39 →
      (∃ q ∈ P.m.primeFactors, 8 ≤ P.m.factorization q ∧ P.u = q ^ P.m.factorization q ∧
        P.p = σ 1 (q ^ (2 * P.m.factorization q))) → False)
    (hLockB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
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
        (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA)) → False)
    (hLockB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 → P.m < P.p ^ 5 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m → 984555 ≤ P.m →
      19 ≤ bigOmega n → 968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
        (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧
        P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
        P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
        P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
        sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧
        P.s = s₂ * sB ∧ P.v = z₂ * y ∧ 219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hLockB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
      P.m < P.p ^ P.α → 10 ^ 17 ≤ n → 6 ≤ omega n → 217 ≤ P.s → 15 * P.s ≤ P.m →
      984555 ≤ P.m → 19 ≤ bigOmega n → 34453125 * (radical n) ^ 2 ≤ n →
      (radical n) ^ 8 < n ^ 5 →
      (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
        0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
        Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
        (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
        (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
        σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
        P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
        P.s = sA * sB ∧ P.v = x * y ∧ 219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧
        5 * (s₁ * s₂) ≤ P.m ∧
        (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
    (hLockC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ 3 ≤ q₁ ∧ 7 ≤ q₂ ∧ 35 ≤ q₁ * q₂ ∧
        (q₁ = 3 → 13 ≤ q₂) ∧ (q₁ = 5 → 31 ≤ q₂) ∧ P.index.primeFactors = {q₁, q₂}) → False)
    (hLockC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hLockC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hLockC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → 10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    OddPerfectTarget := by
  intro n hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hsum := odd_perfect_unconditional_master_summary_v3 n hodd hperf P
  rcases hsum with
    ⟨⟨hn17, hω6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hΩ15⟩, hm984, _, _⟩,
     ⟨hrad62, _⟩, hα1_part, hα5_part⟩
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hα_cases with hα1 | hα5
  · obtain ⟨hd_ge, hd_prod, _, hs1_part, hω2_part, hm₀_part⟩ := hα1_part hα1
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt' | hm_lt'
    · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hp_lt'
      have hω2 : 2 ≤ omega P.index :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
      have hω_cases : omega P.index = 2 ∨ 3 ≤ omega P.index := by omega
      rcases hω_cases with hω2_eq | hω3
      · obtain ⟨_, _, q₁, q₂, hpf, hq12, h35, hq1_3, hq1_5⟩ := hω2_part hω2_eq
        have hq₁_p' : q₁.Prime :=
          Nat.prime_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_self q₁ {q₂})
        have hq₂_p' : q₂.Prime :=
          Nat.prime_of_mem_primeFactors
            (by rw [hpf]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂))
        have hq₁_ge3 : 3 ≤ q₁ := by
          have hd_odd := index_odd_as3 hodd P
          have hq₁_dvd : q₁ ∣ P.index := Nat.dvd_of_mem_primeFactors
            (by rw [hpf]; exact Finset.mem_insert_self q₁ {q₂})
          have hq₁_odd := odd_of_dvd_odd_as3 hd_odd hq₁_dvd
          have := hq₁_p'.two_le; have := Nat.odd_iff.mp hq₁_odd; omega
        have hq₂_ge7 : 7 ≤ q₂ := by
          nlinarith
        exact hLockC_omega2 n hodd hperf P hα1 hp_lt hω2_eq hn17 hω6 hΩ15 hm984
          hd_ge hd_prod hs1_part hrad62
          ⟨q₁, q₂, hq₁_p', hq₂_p', hq12, hq₁_ge3, hq₂_ge7, h35, hq1_3, hq1_5, hpf⟩
      · obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
        have hst := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
        have hg_pos : 0 < eulerGeneratorCofactor P q₀ := hst.1
        have hg_odd : Odd (eulerGeneratorCofactor P q₀) := hst.2.2.1
        have hg_lt : 3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) :=
          hst.2.2.2.2.2.2.2.1
        have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
          omega
        rcases hg_cases with hg1 | hg_gt1
        · exact hLockC_omega_ge3_g1 n hodd hperf P hα1 hp_lt hω3 hn17 hω6 hΩ15 hm984
            hd_ge hd_prod hrad62 q₀ hq₀ hp_dvd hg1 (hm₀_part hp_lt q₀ hq₀ hp_dvd hg1)
        · exact hLockC_omega_ge3_g_gt1 n hodd hperf P hα1 hp_lt hω3 hn17 hω6 hΩ15 hm984
            hd_ge hd_prod hrad62 q₀ hq₀ hp_dvd hg_gt1 ⟨hg_odd, hg_lt⟩
    · have hm_lt : P.m < P.p := by rwa [hα1, pow_one] at hm_lt'
      have hch := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
      have hω1 : omega P.index = 1 :=
        (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.1.mp hm_lt
      have hti := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
      obtain ⟨q, hq_mem, _, he8, _, _, hu_eq, _, hp_eq, _⟩ := hti.2.2.2.2.2.2.2.2.2.2
      exact hLockA n hodd hperf P hα1 hm_lt hch.1 hch.2.1 hch.2.2.1 hω1
        hti.2.2.1 hti.2.2.2.2.2.2.1 hti.1 hω6 hΩ15 hti.2.2.2.2.2.2.2.1 hrad62
        ⟨q, hq_mem, he8, hu_eq, hp_eq⟩
  · obtain ⟨hs3, hndvd, hp2_lt, h15s, _, hΩ19, h968, hrad8, h344, h463, hk3_part, _⟩ :=
      hα5_part hα5
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hp_lt | hm_lt
    · exact hLockC_alpha_ge5 n hodd hperf P hα5 hp_lt hn17 hω6 hs3 hndvd hp2_lt h15s hm984
        hΩ19 h968 hrad8 h344 h463
    · by_cases hk3 : 3 ∣ (P.α + 1) / 2
      · obtain ⟨hp13, h3n, hn36, h217, _, _⟩ := hk3_part hk3
        have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
        have h3m : 3 ∣ P.m := hsr.1
        have hα_odd_r : Odd ((P.α + 1) / 2 / 3) := by
          have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
          have := P.hα4
          rw [Nat.odd_iff]
          omega
        have hcoup3 := (alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5).2.2.2.2.2.2 hk3
        by_cases hr_eq1 : (P.α + 1) / 2 / 3 = 1
        · have hα_eq5 : P.α = 5 := by
            have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
            have := P.hα4
            omega
          obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
              hPs, hPv, _⟩ := alpha_five_exact_three_factorization n P hα_eq5
          have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
          dsimp only at h3f
          rcases h3f with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
            s₀', s₁', s₂', y₀', z₁', z₂', sA', sB', x', y',
            hs₀'_pos, hs₁'_pos, hs₂'_pos, hy₀'_pos, hz₁'_pos, hz₂'_pos, hsA'_pos, hsB'_pos,
            hx'_pos, hy'_pos,
            hs₀'_sf, hs₁'_sf, hs₂'_sf, hsA'_sf, hsB'_sf, _, _,
            hF0', hF1', hF2', hA_fac', hB_fac', hPs', hPv', hs12_dvd', _⟩
          have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
            n hodd hperf P hα5 hk3).2.2 s₀' s₁' s₂' y₀' z₁' z₂' sA' sB' x' y'
            hs₀'_pos hs₁'_pos hs₂'_pos hy₀'_pos hz₁'_pos hz₂'_pos hsA'_pos hsB'_pos
            hx'_pos hy'_pos hs₀'_sf hs₁'_sf hs₂'_sf hsA'_sf hsB'_sf
            hF0' hF1' hF2' hA_fac' hB_fac' hPs' hPv'
          have h219_5m := hcoup3.2.2.2.2.2.1 s₁' s₂' z₁' z₂' hs₁'_pos hs₂'_pos hz₁'_pos hz₂'_pos
            hs₁'_sf hs₂'_sf hF1' hF2'
          have hp32_clause : P.p % 3 = 2 →
              3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := by
            have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
            have hF0'' : (P.p + 1) / 2 = s₀' * y₀' ^ 2 := by rwa [hQ1] at hF0'
            have hs₀_eq : s₀' = s₀ := eq_of_squarefree_mul_sq_eq_as3 hs₀'_sf hs₀_sf hy₀'_pos hy₀_pos
              (hF0''.symm.trans hF0_fac)
            intro hp32
            have h := hT1.2.2.2.2.2.2.2 hp32
            refine ⟨h.2.1, fun h3ns0 ↦ ?_⟩
            have h3ns0' : ¬ (3 ∣ s₀') := by rwa [hs₀_eq]
            exact ⟨(h.2.2.2.2.2.2 h3ns0').2.2.2.2.2.2.1,
              (h.2.2.2.2.2.2 h3ns0').2.2.2.2.2.2.2.2.1⟩
          have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
          have hF1'' : P.p ^ 2 - P.p + 1 = s₁' * z₁' ^ 2 := by rwa [hQ1] at hF1'
          have hF2'' : P.p ^ 2 + P.p + 1 = s₂' * z₂' ^ 2 := by rwa [hQ1] at hF2'
          have hs₁_eq : s₁' = s₁ := eq_of_squarefree_mul_sq_eq_as3 hs₁'_sf hs₁_sf hz₁'_pos hz₁_pos
            (hF1''.symm.trans hF1_fac)
          have hs₂_eq : s₂' = s₂ := eq_of_squarefree_mul_sq_eq_as3 hs₂'_sf hs₂_sf hz₂'_pos hz₂_pos
            (hF2''.symm.trans hF2_fac)
          have h219_5m' : 219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m := by
            rwa [← hs₁_eq, ← hs₂_eq]
          exact hLockB_alpha5 n hodd hperf P hα_eq5 hp13 h3m h3n hn36 (hα_eq5 ▸ hm_lt)
            hn17 hω6 h217 h15s hm984 hΩ19 h968 hrad8
            ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hF0_fac, hF1_fac, hF2_fac, hB_fac, hsBy2,
              hPs, hPv, h219_5m'.1, h219_5m'.2, hp32_clause⟩
        · have hα_ge17 : 17 ≤ P.α := by
            have hr_ge3 : 3 ≤ (P.α + 1) / 2 / 3 := by
              have := Nat.odd_iff.mp hα_odd_r
              omega
            have h3r : 3 * ((P.α + 1) / 2 / 3) = (P.α + 1) / 2 := Nat.mul_div_cancel' hk3
            have := P.hα4
            omega
          have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
          dsimp only at h3f
          rcases h3f with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
            s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
            hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
            hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
            hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
          have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
            n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
            hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos hx_pos hy_pos
            hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf hF0 hF1 hF2 hA_fac hB_fac hPs hPv
          have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
            hs₁_sf hs₂_sf hF1 hF2
          have hp32_clause : P.p % 3 = 2 →
              3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
            have h := hT1.2.2.2.2.2.2.2 hp32
            exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
              (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
          exact hLockB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hp13 h3m h3n hn36 hm_lt
            hn17 hω6 h217 h15s hm984 hΩ19 (h344 (by omega)) hrad8
            ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
              hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
              hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
              h219_5m.1, hs12_dvd, h219_5m.2, hp32_clause⟩
      · have hT3 := alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hk3
        dsimp only at hT3
        have hα9 : 9 ≤ P.α := hT3.1
        obtain ⟨_, _, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
          hsA_sf, hsB_sf, _, _, _, _, _, _, hPs, hPv, hA_fac, hB_fac, _⟩ :=
          alpha_ge_five_cyclotomic_half_factorization n P hα5
        have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
        exact hLockB_not3 n hodd hperf P hα9 hk3 hm_lt hn17 hω6 h15s hm984 hΩ19 (h344 hα9) hrad8
          ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
            hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
            hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2⟩

/-- **[Bloc 1 — T1.3 (Synthèse radicale tous parfaits `T6`)]** :
Regroupe `(radical n) ^ 62 < n ^ 39` et `(radical n) ^ 30 < n ^ 19` pour tout parfait impair,
`(radical n) ^ 62 < 2 ^ 62 * n ^ 39` pour tout nombre parfait (pair ou impair), et
`(radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 62 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 39` pour tout
nombre parfait d'Euclide–Euler avec `7 ≤ k`. -/
theorem perfect_radical_all_perfect_summary_v3 :
    (∀ n : ℕ, Odd n → Nat.Perfect n →
      (radical n) ^ 62 < n ^ 39 ∧ (radical n) ^ 30 < n ^ 19) ∧
    (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 62 < 2 ^ 62 * n ^ 39) ∧
    (∀ k : ℕ, 7 ≤ k → Nat.Prime (2 ^ k - 1) →
      (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 62 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 39) :=
  ⟨fun n hodd hperf ↦
      ⟨odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine n hodd hperf,
       odd_perfect_radical_pow_thirty_lt_pow_nineteen n hodd hperf⟩,
    perfect_radical_pow_sixty_two_lt_all_perfect.1,
    perfect_radical_pow_sixty_two_lt_all_perfect.2⟩

/-- **[Bloc 1 — T1.4 (Fermeture paramétrique de `α = 1`, anti-`IMP-12`)]** :
Pour une unique borne `B` fixée à l'avance et `hBelow : GoalNoOddPerfectBelowStmt B`,
décharge `GoalNoOddPerfectAlphaOneStmt` dès que `K (2 / 11) ^ 12 ≤ max 19538715893697 B`. -/
theorem no_odd_perfect_alpha_one_of_effective_abc_below_parametric
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (B : ℕ)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hB : K (2 / 11) ^ 12 ≤ (max 19538715893697 B : ℝ))
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt := by
  have hBelow_max : GoalNoOddPerfectBelowStmt (max 19538715893697 B) := by
    intro n hlt hodd hperf
    rcases lt_max_iff.mp hlt with h1 | h2
    · exact no_odd_perfect_below_19538715893697 n h1 hodd hperf
    · exact hBelow n h2 hodd hperf
  exact no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC (max 19538715893697 B)
    (by simpa only [Nat.cast_max, Nat.cast_ofNat] using hB) hBelow_max hSmall

/-- **[Bloc 1 — T1.5 (Fermeture de `α = 1` sous borne `10 ^ 17`)]** :
Décharge `GoalNoOddPerfectBelowStmt (10 ^ 17)` via `no_odd_perfect_below_10_pow_17` dès que
`K (2 / 11) ^ 12 ≤ ((10 ^ 17 : ℕ) : ℝ)`. -/
theorem no_odd_perfect_alpha_one_of_effective_abc_below_10_pow_17
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hB : K (2 / 11) ^ 12 ≤ ((10 ^ 17 : ℕ) : ℝ))
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt :=
  no_odd_perfect_alpha_one_of_effective_abc_and_below K hABC (10 ^ 17)
    hB no_odd_perfect_below_10_pow_17 hSmall

/-! ### Bloc 2 — Réductions effectives v3 anti-`IMP-12` & Hiérarchie *abc* -/

private theorem close_locks_bc_v3_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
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
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.p ^ P.α < P.m → n < B) ∧
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α → n < B) := by
  have hT2 := (kuhnel_t2_upgrade_bridge_v3 kuhnel_omega_ge_six m_ge_984555
    no_odd_perfect_below_10_pow_17).1
  have hSmall : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.p ^ P.α < P.m → n < B := by
    intro n hodd hperf P hlt
    by_cases hrad : radical P.index ≤ R
    · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
        hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
      exact lt_of_le_of_lt hn_le hB_C
    · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
      have hsum := odd_perfect_unconditional_master_summary_v3 n hodd hperf P
      rcases hsum with
        ⟨⟨hn17, hω6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hΩ15⟩, hm984, _, _⟩,
         ⟨hrad62, _⟩, hα1_part, hα5_part⟩
      have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
      rcases hα_cases with hα1 | hα5
      · have hp_lt : P.p < P.m := by rwa [hα1, pow_one] at hlt
        obtain ⟨hd_ge, hd_prod, _, hs1_part, _, hm₀_part⟩ := hα1_part hα1
        have hω2_ge : 2 ≤ omega P.index :=
          (alpha_one_small_euler_power_characterization n hodd hperf P hα1).2.2.2.1.mp hp_lt
        have hω_cases : omega P.index = 2 ∨ 3 ≤ omega P.index := by omega
        rcases hω_cases with hω2 | hω3
        · obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
          have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
            (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
          have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
            omega
          rcases hg_cases with hg1 | hg_gt1
          · by_cases hcase : 3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)
            · exact (omega_two_cofactor_one_ge_three_explicit_bound_as3 K hABC M₀ B₀ B hM₀ hB₀
                hB_omega2 hodd hperf P hα1 hω2 hq₀ hp_dvd hg1 hcase).2
            · exfalso
              have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
              have he₀_pos : 1 ≤ P.m.factorization q₀ :=
                (hq₀_prime.dvd_iff_one_le_factorization (m_pos_as3 P).ne').mp
                  (Nat.dvd_of_mem_primeFactors hq₀)
              have htight := alpha_one_cofactor_one_tight_structure n hodd hperf P hα1 hp_lt q₀
                hq₀ hp_dvd hg1
              have he12 : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 := by omega
              rcases he12 with he1 | he2
              · obtain ⟨hq4, hq3, _, _, _⟩ := htight.2.2.2.2.1 he1
                exact hResC_omega2 n hodd hperf P hα1 hp_lt hR_lt hω2 hn17 hω6 hΩ15 hm984
                  hd_ge hd_prod hs1_part hrad62 q₀ hq₀ hp_dvd
                  (Or.inr ⟨hg1, Or.inl ⟨he1, hq4, hq3⟩⟩)
              · have hq5 : q₀ % 5 ≠ 1 := (htight.2.2.2.2.2.1 he2).1
                have hnot_s1q1 : ¬ (P.s = 1 ∧ q₀ % 4 = 1) := fun h ↦ hcase (Or.inr h)
                exact hResC_omega2 n hodd hperf P hα1 hp_lt hR_lt hω2 hn17 hω6 hΩ15 hm984
                  hd_ge hd_prod hs1_part hrad62 q₀ hq₀ hp_dvd
                  (Or.inr ⟨hg1, Or.inr ⟨he2, hq5, hnot_s1q1⟩⟩)
          · exfalso
            exact hResC_omega2 n hodd hperf P hα1 hp_lt hR_lt hω2 hn17 hω6 hΩ15 hm984
              hd_ge hd_prod hs1_part hrad62 q₀ hq₀ hp_dvd (Or.inl hg_gt1)
        · exfalso
          obtain ⟨q₀, hq₀, hp_dvd, _, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
          have hst := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
          have hg_pos : 0 < eulerGeneratorCofactor P q₀ := hst.1
          have hg_odd : Odd (eulerGeneratorCofactor P q₀) := hst.2.2.1
          have hg_lt : 3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) :=
            hst.2.2.2.2.2.2.2.1
          have hg_cases : eulerGeneratorCofactor P q₀ = 1 ∨ 1 < eulerGeneratorCofactor P q₀ := by
            omega
          rcases hg_cases with hg1 | hg_gt1
          · exact hResC_omega_ge3_g1 n hodd hperf P hα1 hp_lt hR_lt hω3 hn17 hω6 hΩ15 hm984
              hd_ge hd_prod hrad62 q₀ hq₀ hp_dvd hg1 (hm₀_part hp_lt q₀ hq₀ hp_dvd hg1)
          · exact hResC_omega_ge3_g_gt1 n hodd hperf P hα1 hp_lt hR_lt hω3 hn17 hω6 hΩ15 hm984
              hd_ge hd_prod hrad62 q₀ hq₀ hp_dvd hg_gt1 ⟨hg_odd, hg_lt⟩
      · exfalso
        obtain ⟨hs3, hndvd, hp2_lt, h15s, _, hΩ19, h968, hrad8, h344, h463, _, _⟩ :=
          hα5_part hα5
        exact hResC_alpha_ge5 n hodd hperf P hα5 hlt hR_lt hn17 hω6 hs3 hndvd hp2_lt h15s hm984
          hΩ19 h968 hrad8 h344 h463
  have hAlpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → n < B := by
    intro n hodd hperf P hα5
    rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
    · exact hSmall n hodd hperf P hlt
    · by_cases hrad : radical P.index ≤ R
      · have hn_le := bounded_radical_index_pointwise_explicit_abc_bound K hABC R B₁ B_p B₂
          hB₁_pos hB₁ hBp hB₂_pos hB₂ n hodd hperf P hrad
        exact lt_of_le_of_lt hn_le hB_C
      · have hR_lt : R < radical P.index := Nat.lt_of_not_ge hrad
        by_cases hsb : P.s ^ b ≤ (P.p ^ P.α) ^ a
        · have hn_lt :=
            ((alpha_ge_five_euler_abc_continuous_s_family K hABC n hodd hperf P hα5).1
              5 a b (le_refl 5) hα5 hb_pos (by omega) hsb).2.2 hm_lt
          have h9 : 9 * 5 * b = 45 * b := by ring
          have h54 : 5 + 4 = 9 := by decide
          rw [h9, h54] at hn_lt
          exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_s)
        · have hsb_lt : (P.p ^ P.α) ^ a < P.s ^ b := Nat.lt_of_not_ge hsb
          have hT2_n := hT2 n hodd hperf P
          have hn17 : 10 ^ 17 ≤ n := hT2_n.1
          have hω6 : 6 ≤ omega n := hT2_n.2.1
          have hΩ19 : 19 ≤ bigOmega n := hT2_n.2.2.2.1 hα5
          have hm984 : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
          have hcoup := alpha_ge_five_lock_b_run3_coupling n hodd hperf P hα5
          have h15s : 15 * P.s ≤ P.m := hcoup.1
          have hrad_t6 := (radical_m_quotient_and_alpha_ge_five_tight n hodd hperf P).2.2.2.2 hα5
          have h968 : 968877 * (radical n) ^ 2 ≤ n := hrad_t6.1
          have h344 : 9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n := hrad_t6.2.1
          have hrad8 : (radical n) ^ 8 < n ^ 5 := hrad_t6.2.2.2
          have hsf := s_factor_abc_lt_M_as3 K hABC P hα5 S
          dsimp only at hsf
          by_cases hk3 : 3 ∣ (P.α + 1) / 2
          · have hsr := alpha_mod_six_eq_five_sylvester_and_roberts n hodd hperf P hα5 hk3
            have h3m : 3 ∣ P.m := hsr.1
            have h3n : 3 ∣ n := hsr.2.1
            have hn36 : n % 36 = 9 := hsr.2.2.1
            have hp13 : 13 ≤ P.p := hsr.2.2.2.2.1
            have hcoup3 := hcoup.2.2.2.2.2.2 hk3
            have h217 : 217 ≤ P.s := hcoup3.1
            have hα_odd_r : Odd ((P.α + 1) / 2 / 3) := by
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
                hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0, hF1, hF2, hB_fac, hsBy2,
                hPs, hPv, _⟩ := alpha_five_exact_three_factorization n P hα_eq5
              have hk3_eq : (P.α + 1) / 2 = 3 := by omega
              have hB_fac' : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 := by rwa [hk3_eq]
              by_cases hsB_le : sB ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le
                  ((hsf.1 sB y hsB_pos hy_pos hB_fac' hsB_le).2 hm_lt) hB_S)
              · exfalso
                have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr_eq1, pow_one]
                have hk_sub : (P.α + 1) / 2 - 1 = 2 := by omega
                have hA_fac' : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = s₂ * z₂ ^ 2 := by
                  rw [hk_sub, sigma_one_prime_pow P.hp_prime]
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
                  rw [← hF2]
                  ring
                have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
                  n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ s₂ sB z₂ y
                  hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hs₂_pos hsB_pos hz₂_pos hy_pos
                  hs₀_sf hs₁_sf hs₂_sf hs₂_sf hsB_sf
                  (by rwa [hQ1]) (by rwa [hQ1]) (by rwa [hQ1]) hA_fac' hB_fac' hPs hPv
                have hp32_clause : P.p % 3 = 2 →
                    3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
                  have h := hT1.2.2.2.2.2.2.2 hp32
                  exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
                    (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
                have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
                  hs₁_sf hs₂_sf (by rwa [hQ1]) (by rwa [hQ1])
                exact hResB_alpha5 n hodd hperf P hα_eq5 hp13 h3m h3n hn36
                  (hα_eq5 ▸ hm_lt) (hα_eq5 ▸ hsb_lt) hR_lt hn17 hω6 h217 h15s hm984 hΩ19
                  h968 hrad8
                  ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
                    hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
                    hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, hF0, hF1, hF2, hB_fac, hsBy2,
                    hPs, hPv, h219_5m.1, h219_5m.2, Nat.lt_of_not_ge hsB_le, hp32_clause⟩
            · have hα_ge17 : 17 ≤ P.α := by
                have := Nat.odd_iff.mp hα_odd_r
                have := P.hα4
                omega
              have h3f := alpha_mod_six_eq_five_three_factorization n P hα5 hk3
              dsimp only at h3f
              rcases h3f with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
                s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                hx_pos, hy_pos,
                hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf, _, _,
                hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv, hs12_dvd, _⟩
              by_cases hs₀_le : s₀ ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le
                  (((hsf.2.2 hα_ge17 hk3).1 s₀ y₀ hs₀_pos hy₀_pos hF0 hs₀_le).2 hm_lt) hB_S)
              · by_cases hs₁_le : s₁ ≤ S
                · exact Nat.cast_lt.mp (lt_of_lt_of_le
                    (((hsf.2.2 hα_ge17 hk3).2.1 s₁ z₁ hs₁_pos hz₁_pos hF1 hs₁_le).2 hm_lt) hB_S)
                · by_cases hs₂_le : s₂ ≤ S
                  · exact Nat.cast_lt.mp (lt_of_lt_of_le
                      (((hsf.2.2 hα_ge17 hk3).2.2 s₂ z₂ hs₂_pos hz₂_pos hF2 hs₂_le).2 hm_lt) hB_S)
                  · by_cases hsA_le : sA ≤ S
                    · exact Nat.cast_lt.mp (lt_of_lt_of_le
                        ((hsf.2.1 (by omega) sA x hsA_pos hx_pos hA_fac hsA_le).2 hm_lt) hB_S)
                    · by_cases hsB_le : sB ≤ S
                      · exact Nat.cast_lt.mp (lt_of_lt_of_le
                          ((hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).2 hm_lt) hB_S)
                      · exfalso
                        have hT1 := (alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
                          n hodd hperf P hα5 hk3).2.2 s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y
                          hs₀_pos hs₁_pos hs₂_pos hy₀_pos hz₁_pos hz₂_pos hsA_pos hsB_pos
                          hx_pos hy_pos hs₀_sf hs₁_sf hs₂_sf hsA_sf hsB_sf
                          hF0 hF1 hF2 hA_fac hB_fac hPs hPv
                        have hp32_clause : P.p % 3 = 2 →
                            3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81) := fun hp32 ↦ by
                          have h := hT1.2.2.2.2.2.2.2 hp32
                          exact ⟨h.2.1, fun h3ns0 ↦ ⟨(h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.1,
                            (h.2.2.2.2.2.2 h3ns0).2.2.2.2.2.2.2.2.1⟩⟩
                        have h219_5m := hcoup3.2.2.2.2.2.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
                          hs₁_sf hs₂_sf hF1 hF2
                        exact hResB_alpha_ge17 n hodd hperf P hα_ge17 hk3 hp13 h3m h3n hn36
                          hm_lt hsb_lt hR_lt hn17 hω6 h217 h15s hm984 hΩ19 (h344 (by omega)) hrad8
                          ⟨s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y,
                            hs₀_pos, hs₁_pos, hs₂_pos, hy₀_pos, hz₁_pos, hz₂_pos, hsA_pos, hsB_pos,
                            hx_pos, hy_pos,
                            hs₀_sf, hs₁_sf, hs₂_sf, hsA_sf, hsB_sf,
                            hF0, hF1, hF2, hA_fac, hB_fac, hPs, hPv,
                            h219_5m.1, hs12_dvd, h219_5m.2,
                            Nat.lt_of_not_ge hs₀_le, Nat.lt_of_not_ge hs₁_le,
                            Nat.lt_of_not_ge hs₂_le, Nat.lt_of_not_ge hsA_le,
                            Nat.lt_of_not_ge hsB_le, hp32_clause⟩
          · have hT3 := alpha_ge_five_not_three_dvd_k_obstructions n hodd hperf P hα5 hk3
            dsimp only at hT3
            have hα9 : 9 ≤ P.α := hT3.1
            obtain ⟨_, _, _, _, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
              hsA_sf, hsB_sf, _, _, _, _, _, _, hPs, hPv, hA_fac, hB_fac, _⟩ :=
              alpha_ge_five_cyclotomic_half_factorization n P hα5
            by_cases hsA_le : sA ≤ S
            · exact Nat.cast_lt.mp (lt_of_lt_of_le
                ((hsf.2.1 hα9 sA x hsA_pos hx_pos hA_fac hsA_le).2 hm_lt) hB_S)
            · by_cases hsB_le : sB ≤ S
              · exact Nat.cast_lt.mp (lt_of_lt_of_le
                  ((hsf.1 sB y hsB_pos hy_pos hB_fac hsB_le).2 hm_lt) hB_S)
              · exfalso
                have hT3_w := hT3.2.2.2 sA sB x y hsA_pos hsB_pos hx_pos hy_pos hA_fac hB_fac hPs
                exact hResB_not3 n hodd hperf P hα9 hk3 hm_lt hsb_lt hR_lt
                  hn17 hω6 h15s hm984 hΩ19 (h344 hα9) hrad8
                  ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf,
                    hA_fac, hB_fac, hPs, hPv, hT3_w.1, hT3_w.2.2.2.2.2.1,
                    hT3_w.2.2.1, hT3_w.2.2.2.1, fun hk5 ↦ (hT3_w.2.2.2.2.2.2.1 hk5).2.2,
                    Nat.lt_of_not_ge hsA_le, Nat.lt_of_not_ge hsB_le⟩
  exact ⟨hSmall, hAlpha5⟩

/-- **[Bloc 2 — T2.1 (Réduction effective v3 sous `EffectiveABC`)]** :
Sous `EffectiveABCConjectureStmt K`, l'unique borne unifiée `hB_S` à `ε = 1 / 24`, les bornes
`hM₀`, `hB₀`, `hB_omega2` et une **unique** vérification finie `GoalNoOddPerfectBelowStmt B`,
réduit `OddPerfectTarget` aux 7 verrous résiduels enrichis (T1b + T2 + T3 + T4 + T6). -/
theorem no_odd_perfect_of_effective_abc_and_locks_v3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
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
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    OddPerfectTarget := by
  have hClose := close_locks_bc_v3_bound K hABC a b hb_pos hab R S B₁ B_p B₂ M₀ B₀ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hB₀ hB_s hB_S hB_C hB_omega2
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt :=
    fun n hodd hperf P hlt ↦ hBelow n (hClose.1 n hodd hperf P hlt) hodd hperf
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt :=
    fun n hodd hperf P hα5 ↦ hBelow n (hClose.2 n hodd hperf P hα5) hodd hperf
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall (Or.inl ⟨K, B, hABC, hB_A, hBelow⟩)
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.2 (Variante à seuil sur `K (2 / 11)` avec `10 ^ 17` pour Lock A)]** :
Ferme le Verrou A via `K (2 / 11) ≤ 28561`, `OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ 10 ^ 125`,
ou `K (2 / 11) ^ 12 ≤ 10 ^ 17` (déchargé par `no_odd_perfect_alpha_one_of_effective_abc_below_10_pow_17`),
et réduit `OddPerfectTarget` aux 7 verrous résiduels enrichis sous une unique borne `B`. -/
theorem no_odd_perfect_of_effective_abc_threshold_and_locks_v3
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hLockA_thresh : K (2 / 11) ≤ 28561 ∨
      (OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125) ∨
      K (2 / 11) ^ 12 ≤ ((10 ^ 17 : ℕ) : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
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
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    OddPerfectTarget := by
  have hClose := close_locks_bc_v3_bound K hABC a b hb_pos hab R S B₁ B_p B₂ M₀ B₀ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hB₀ hB_s hB_S hB_C hB_omega2
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt :=
    fun n hodd hperf P hlt ↦ hBelow n (hClose.1 n hodd hperf P hlt) hodd hperf
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt :=
    fun n hodd hperf P hα5 ↦ hBelow n (hClose.2 n hodd hperf P hα5) hodd hperf
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt := by
    rcases hLockA_thresh with h28561 | ⟨hOR, h125⟩ | h17
    · exact lock_a_effective_alpha_one_closure hSmall (Or.inr (Or.inl ⟨K, hABC, h28561⟩))
    · exact lock_a_effective_alpha_one_closure hSmall
        (Or.inr (Or.inr (Or.inl ⟨hOR, Or.inl ⟨K, hABC, h125⟩⟩)))
    · exact no_odd_perfect_alpha_one_of_effective_abc_below_10_pow_17 K hABC h17 hSmall
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.3 (Réduction effective v3 sous `NTermABC`)]** :
Spécialise `NTermABCConjectureStmt K` à `k = 3` (et optionnellement `k = 4` pour Lock A)
pour réduire `OddPerfectTarget` aux 7 verrous résiduels enrichis sous une unique borne `B`. -/
theorem no_odd_perfect_of_nterm_abc_and_locks_v3
    (K : ℕ → ℝ → ℝ) (hNT : NTermABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K 3 (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K 3 (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K 3 (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K 3 (1 / 24) < (M₀ : ℝ))
    (hB₀ : K 3 (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_A : K 3 (2 / 11) ^ 12 ≤ (B : ℝ) ∨ K 4 (1 / 22) ^ 96 ≤ (B : ℝ))
    (hB_s : K 3 (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K 3 (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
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
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    OddPerfectTarget := by
  have hEff : EffectiveABCConjectureStmt (K 3) := effective_abc_of_nterm_abc K hNT
  have hClose := close_locks_bc_v3_bound (K 3) hEff a b hb_pos hab R S B₁ B_p B₂ M₀ B₀ B
    hB₁_pos hB₁ hBp hB₂_pos hB₂ hM₀ hB₀ hB_s hB_S hB_C hB_omega2
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hSmall : GoalNoOddPerfectSmallEulerPowerStmt :=
    fun n hodd hperf P hlt ↦ hBelow n (hClose.1 n hodd hperf P hlt) hodd hperf
  have hAlpha5 : GoalNoOddPerfectAlphaGeFiveStmt :=
    fun n hodd hperf P hα5 ↦ hBelow n (hClose.2 n hodd hperf P hα5) hodd hperf
  have hAlpha1 : GoalNoOddPerfectAlphaOneStmt :=
    lock_a_effective_alpha_one_closure hSmall
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨K, B, hNT, hB_A, hBelow⟩))))
  exact no_odd_perfect_of_alpha_dichotomy_discharged hAlpha1 hAlpha5

/-- **[Bloc 2 — T2.4 (Majoration uniforme et finitude v3 sous Baker)]** :
Sous `BakerExplicitABCStmt`, la fermeture des 7 verrous résiduels enrichis v3 (T1b + T2 + T3 + T4 + T6)
entraîne une borne uniforme `∃ B, ∀ n, Odd n → Nat.Perfect n → n < B` et la finitude de
`{n : ℕ | Odd n ∧ Nat.Perfect n}` (strictement anti-`IMP-12`). -/
theorem odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v3
    (hBaker : BakerExplicitABCStmt) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b) (R S : ℕ)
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
    (hResC_omega2 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → omega P.index = 2 →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 →
      (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) →
      (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ ∨
        (eulerGeneratorCofactor P q₀ = 1 ∧
          ((P.m.factorization q₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨
           (P.m.factorization q₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1)))) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        993 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 →
          1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1053 ≤ nonGeneratorPart P q₀ ∧
          27 * n < 2 * (nonGeneratorPart P q₀) ^ 6) → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 15 ≤ bigOmega n → 984555 ≤ P.m →
      1969111 ≤ P.index → 1969111 * P.p < 2 * P.m ^ 2 → (radical n) ^ 62 < n ^ 39 →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ →
        Odd (eulerGeneratorCofactor P q₀) ∧
        3 * eulerGeneratorCofactor P q₀ < q₀ ^ (2 * P.m.factorization q₀) → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index →
      10 ^ 17 ≤ n → 6 ≤ omega n → 3 ≤ P.s → ¬ (P.s ∣ P.p + 1) →
      P.p ^ 2 < P.m → 15 * P.s ≤ P.m → 984555 ≤ P.m → 19 ≤ bigOmega n →
      968877 * (radical n) ^ 2 ≤ n → (radical n) ^ 8 < n ^ 5 →
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) →
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) → False) :
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
  obtain ⟨K, hABC⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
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
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K (1 / 24))
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7)
  obtain ⟨B_A, hB_A₀⟩ := exists_nat_gt (K (2 / 11) ^ 12)
  obtain ⟨B_s, hB_s₀⟩ :=
    exists_nat_gt (K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b))
  obtain ⟨B_S, hB_S₀⟩ :=
    exists_nat_gt (((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3)
  set B_C : ℕ := max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) + 1
  set B_omega2 : ℕ := (B₀ ^ B₀) ^ 6
  set B : ℕ := max (max B_A B_s) (max B_S (max B_C B_omega2))
  have hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ) := le_trans hB_A₀.le
    (by exact_mod_cast le_trans (le_max_left B_A B_s) (le_max_left _ _))
  have hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ) :=
    le_trans hB_s₀.le (by exact_mod_cast le_trans (le_max_right B_A B_s) (le_max_left _ _))
  have hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ) :=
    le_trans hB_S₀.le (by exact_mod_cast le_trans (le_max_left B_S _) (le_max_right _ _))
  have hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_max_left B_C B_omega2) (le_trans (le_max_right B_S _) (le_max_right _ _)))
  have hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B :=
    le_trans (le_max_right B_C B_omega2) (le_trans (le_max_right B_S _) (le_max_right _ _))
  have hClose := close_locks_bc_v3_bound K hABC a b hb_pos hab R S B₁ B_p B₂ M₀ B₀ B
    (le_max_right _ _) hB₁ hBp (le_max_right _ _) hB₂ hM₀ hB₀ hB_s hB_S hB_C hB_omega2
    hResB_not3 hResB_alpha5 hResB_alpha_ge17
    hResC_omega2 hResC_omega_ge3_g1 hResC_omega_ge3_g_gt1 hResC_alpha_ge5
  have hbound : ∀ n : ℕ, Odd n → Nat.Perfect n → n < B := by
    intro n hodd hperf
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    rcases (by have := P.hα4; omega : P.α = 1 ∨ 5 ≤ P.α) with hα1 | hα5
    · rcases lt_or_gt_of_ne (euler_power_ne_square_root n P) with hlt | hm_lt
      · exact hClose.1 n hodd hperf P hlt
      · have hm_lt_p : P.m < P.p := by rwa [hα1, pow_one] at hm_lt
        obtain ⟨_, _, _, _, _, _, hn_lt, _⟩ :=
          dris_narrow_band_effective_abc_tight K hABC n hodd hperf P hα1 hm_lt_p
        exact Nat.cast_lt.mp (lt_of_lt_of_le hn_lt hB_A)
    · exact hClose.2 n hodd hperf P hα5
  refine ⟨⟨B, hbound⟩, (Finset.range B).finite_toSet.subset fun n ⟨hodd, hperf⟩ ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_range]
  exact hbound n hodd hperf

/-! ### Bloc 3 — Finitude globale unifiée v3 & Filtre anti-*spoof* (`IMP-04` / `IMP-13`) -/

/-- **[Bloc 3 — T3.1 (Finitude globale unifiée v3 sous les 4 variantes de *abc*)]** :
Pour tous `a b : ℕ` (`0 < b`, `5 * a < 3 * b`), `D M M₂ Q₁ Q R S : ℕ` et `S_p : Finset ℕ`,
l'union complète des clauses capturées v2, de la branche **T4** (`17 ≤ α ∧ 3 ∣ (α + 1) / 2`
avec facteurs individuels `s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S`) et des 3 strates **T3** (`ω(d) = 2`)
est finie sous `EffectiveABC`, `ABC`, `NTermABC` et `BakerExplicitABC`. -/
theorem global_captured_odd_perfect_finite_v3_of_abc
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (D M M₂ Q₁ Q R S : ℕ) (S_p : Finset ℕ) :
    let Captured : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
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
        (P.α = 1 ∧ P.p < P.m ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧ nonGeneratorPart P q₀ ≤ M) ∨
        (P.α = 1 ∧ P.p < P.m ∧ omega P.index = 2 ∧ P.index ≤ D) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ * P.s ≤ M ∧
          (3 ≤ P.m.factorization q₀ ∨
            (eulerGeneratorCofactor P q₀ = 1 ∧ P.s = 1 ∧ q₀ % 4 = 1)) ∧
          P.u / q₀ ^ P.u.factorization q₀ ≤ M₂) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          eulerGeneratorCofactor P q₀ = 1 ∧
          (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)) ∨
        (P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q)}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → Captured.Finite) ∧
    (ABCConjectureStmt → Captured.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → Captured.Finite) ∧
    (BakerExplicitABCStmt → Captured.Finite) := by
  intro Captured
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → Captured.Finite := by
    intro K hABC
    have hv2 := (global_captured_odd_perfect_finite_v2_of_abc a b hb_pos hab D M M₂ R S S_p).1 K hABC
    have hT4 := ((alpha_mod_six_eq_five_individual_factors_captured_finite_of_abc
      a b hb_pos hab R S S_p).1 K hABC).2
    have hT3 := (omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc Q₁ Q).1 K hABC
    refine ((((hv2.union hT4).union hT3.1).union hT3.2.1).union hT3.2.2).subset ?_
    rintro n ⟨hodd, hperf, P, hcap⟩
    rcases hcap with hm_lt | hrad | hsub | ⟨hα5, hm_lt, hB⟩ | hC1 | hC2 | hC3 | hT3_1 | hT3_2 | hT3_3
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inl hm_lt⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inl hrad)⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inl hsub))⟩)))
    · rcases hB with hsb | ⟨hk3, hsS⟩ | hsB | hsA | ⟨hα17, hk3, h17⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inl ⟨hα5, hm_lt, Or.inl hsb⟩)))⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hodd, hperf, P,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hα5, hm_lt, Or.inr (Or.inl ⟨hk3, hsS⟩)⟩)))⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hodd, hperf, P,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hα5, hm_lt, Or.inr (Or.inr (Or.inl hsB))⟩)))⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl
          ⟨hodd, hperf, P,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hα5, hm_lt, Or.inr (Or.inr (Or.inr hsA))⟩)))⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨hodd, hperf, P, hα5, hk3, Or.inr (Or.inr ⟨hm_lt, Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hα17, h17⟩)))⟩)⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC1))))⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC2)))))⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hodd, hperf, P, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hC3)))))⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hodd, hperf, P, hT3_1⟩))
    · exact Or.inl (Or.inr ⟨hodd, hperf, P, hT3_2⟩)
    · exact Or.inr ⟨hodd, hperf, P, hT3_3⟩
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_as3 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-- **[Bloc 3 — T3.2 (Filtre anti-*spoof* v3 et témoins frontières `IMP-04` / `IMP-13`)]** :
Certifie symboliquement sur `descartesSpoof` (`198585576189 = 22021 * 3003 ^ 2`, `d = 819`)
et sa base formelle `F = spoofFormalBaseProduct descartesSpoof` l'ensemble des séparations v2,
T1b/T2 (`N < 10 ^ 17`, `3003 < 984555`, `57057 < 984555`, `819 < 115831 < 1136867 < 1969111`,
`bigOmega N < 15`), T3, T4 (dont les 5 témoins frontières `p = 5, 17, 41, 89, 313`) et T6
(`F` viole `19/30`, `39/62`, `5/8`, `968877`, alors que `radical N = 3480477` les satisfait). -/
theorem descartesSpoof_assembly_status_v3_filter :
    let N := (spoofValue descartesSpoof).natAbs
    let F := spoofFormalBaseProduct descartesSpoof
    (N = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect N ∧
      radical N = 3480477 ∧ radical N < F) ∧
    (N < 10 ^ 17 ∧ 3003 < 984555 ∧ 57057 < 984555 ∧
      819 < 115831 ∧ 115831 < 1136867 ∧ 1136867 < 1969111 ∧
      omega N = 6 ∧ bigOmega N = 11 ∧ bigOmega N < 15) ∧
    (N ^ 19 < F ^ 30 ∧ N ^ 39 < F ^ 62 ∧ N ^ 5 < F ^ 8 ∧ N < 968877 * F ^ 2 ∧
      (radical N) ^ 8 < N ^ 5 ∧ (radical N) ^ 62 < N ^ 39) ∧
    (¬ (15 * radical 3003 ≤ 3003) ∧ omega 819 = 3 ∧ omega 819 ≠ 2 ∧
      (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2)))) ∧
    ((σ 1 (5 ^ 5) = 2 * 217 * 3 ^ 2 ∧ 217 ^ 25 < 2 ^ 25 * 13 ^ 63 ∧
        2 ^ 25 * 5 ^ 63 < 217 ^ 25) ∧
      (Nat.Prime 313 ∧ 313 % 24 = 1 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) ∧
      (Nat.Prime 41 ∧ 41 % 24 = 17 ∧ Nat.Prime 89 ∧ 89 % 24 = 17) ∧
      (Nat.Prime 17 ∧ 17 % 9 = 8 ∧ (17 ^ 5 + 1) / 2 = 9 * 78881 ∧ ¬ (27 ∣ (17 ^ 5 + 1) / 2))) := by
  intro N F
  have hv2 := descartesSpoof_assembly_status_v2_filter
  have hlc := descartesSpoof_lock_c_strata_tight_filter
  have hlb := descartesSpoof_and_boundary_lock_b_tight_filter
  have hrr := descartesSpoof_radical_regime_tight_filter
  have htlb := descartesSpoof_tight_lower_bound_filter
  have hΩ11 : bigOmega N = 11 := hv2.2.1.2.2.2.2.2.2.1
  refine ⟨hv2.1,
    ⟨htlb.2.2.2.2.2.2, by decide, htlb.2.2.2.2.1, hlc.2.1, by decide, by decide,
      htlb.2.2.2.1, hΩ11, by omega⟩,
    ⟨hrr.1.1, hrr.2.1.1, hrr.2.2.1.1, hrr.2.2.2.1.2.2, hrr.2.2.2.2.2.1, hrr.2.2.2.2.2.2⟩,
    ⟨hlc.2.2.2.1, hlc.2.2.2.2.1.1, hlc.2.2.2.2.1.2, hlc.2.2.2.2.2.2.1⟩,
    ⟨⟨hlb.2.1.1, hlb.2.1.2.2.1, hlb.2.1.2.2.2⟩,
      hlb.2.2.1,
      ⟨hlb.2.2.2.1.1, hlb.2.2.2.1.2.1, hlb.2.2.2.1.2.2.2.2.2.1, hlb.2.2.2.1.2.2.2.2.2.2.1⟩,
      hlb.2.2.2.2.2⟩⟩

end Strategy.Proofs
