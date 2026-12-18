module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.LockCOmegaGeThreeDeep
public import Strategy.Proofs.CyclotomicValuations
public import Strategy.Proofs.EisensteinDescent
public import Strategy.Proofs.LogBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.Prime

/-!
# Verrou B (`α ≡ 5 [MOD 6]`, en particulier `α = 5`) — Percée paires `s₁·s₂`, `s₀·s₂`, `Padic.log` & Eisenstein

Formalisation intégrale en Lean 4 (`v4.37.0`, zéro `sorry`, zéro `axiom`, zéro `native_decide`,
zéro `instance` [`IMP-06`]) :

- **Bloc 1** (`alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds`) :
  Percée mono-équation sous `EffectiveABCConjectureStmt K` (zéro hypersurface `Poly = 0` !)
  sur l'identité `1 + (Q - 1)(Q + 1) s₁ s₂ (z₁ z₂)² = Q⁶ = p^(6r)` (`Q = P.p ^ r`, `r = (P.α + 1) / 6`) :
  - pour **`s₁ * s₂`** à `ε = 1 / 24` : `16 ^ 25 * p ^ (88 * r - 50) < K (1 / 24) ^ 48 * (s₁ * s₂) ^ 25`,
    ce qui à `α = 5` (`r = 1`) donne `16 ^ 25 * p ^ 38 < K (1 / 24) ^ 48 * (s₁ * s₂) ^ 25`
    (**brise le mur de genre 1 `D Y² = X⁴ + X² + 1` de Sprint 05 !**) ;
  - pour **`s₀ * s₂`** à `ε = 1 / 24` : `8 ^ 25 * p ^ (63 * r - 50) < K (1 / 24) ^ 48 * (s₀ * s₂) ^ 25`,
    ce qui à `α = 5` (`r = 1`) donne `8 ^ 25 * p ^ 13 < K (1 / 24) ^ 48 * (s₀ * s₂) ^ 25`.
  Les deux bornes rentrent dans la **même enveloppe unifiée `X_S / B_S`** de `AssemblyStatusV4`
  sans augmenter `B` ni introduire de nouveau paramètre `ε`.
- **Bloc 2** (`alpha_five_pairwise_product_and_eisenstein_tight`, `alpha_five_pairwise_nielsen_and_finite_of_abc`) :
  Structure exacte `Nat.gcd s₀ s₁ ∣ 3`, `sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁`,
  minoration `S ^ 3 < 81 * P.s ^ 2` (et `S ^ 3 < P.s ^ 2` si `P.p % 3 = 1`),
  intégration de `EisensteinDescent` et `CyclotomicValuations` (`Padic.log`),
  couplage universel de Nielsen pour `hResC_alpha_ge5_tight` à `α = 5`, et finitude 4-variantes *abc*.
- **Bloc 3** (`descartesSpoof_and_alpha_five_pairwise_filter`) :
  Filtre anti-*spoof* et témoins frontières `p ∈ {5, 13, 17, 313}` (100 % `ℕ`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma Strategy.Proofs.LogBounds

/-! ### Bloc 0 — Auxiliaires privés (`_lb5`) -/

private theorem rpow_div24_pow24_lb5 {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x ^ ((m : ℝ) / 24)) ^ 24 = x ^ m := by
  rw [← Real.rpow_natCast (x ^ ((m : ℝ) / 24)) 24, ← Real.rpow_mul hx]
  have h : (m : ℝ) / 24 * (24 : ℕ) = (m : ℝ) := by push_cast; ring
  rw [h, Real.rpow_natCast]

private theorem rpow_25_24_pow24_lb5 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 + 1 / 24 : ℝ)) ^ 24 = x ^ 25 := by
  rw [show (1 + 1 / 24 : ℝ) = ((25 : ℕ) : ℝ) / 24 by norm_num]
  exact rpow_div24_pow24_lb5 hx 25

private theorem n_lt_euler_pow_cube_lb5 {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

private theorem rad_sub_one_dvd_half_lb5 {Q q : ℕ} (hQ4 : Q % 4 = 1) (hq : q.Prime)
    (hdvd : q ∣ Q - 1) : q ∣ (Q - 1) / 2 := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · obtain ⟨t, ht⟩ : 4 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [ht, show 4 * t = 2 * (2 * t) by ring, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_right 2 t
  · have h2dvd : 2 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmul : q ∣ 2 * ((Q - 1) / 2) := by rwa [Nat.mul_div_cancel' h2dvd]
    have hcop : Nat.Coprime q 2 :=
      hq.coprime_iff_not_dvd.mpr fun h ↦ by
        have hle := Nat.le_of_dvd (by decide) h
        have h2 := hq.two_le
        have hq2 : q = 2 := by omega
        subst hq2
        exact (by decide : ¬ Odd 2) hq_odd
    exact hcop.dvd_of_dvd_mul_left hmul

private theorem rad_pred_mul_succ_dvd_halves_lb5 {Q q : ℕ} (hQ4 : Q % 4 = 1) (hq : q.Prime)
    (hdvd : q ∣ (Q - 1) * (Q + 1)) : q ∣ ((Q - 1) / 2) * ((Q + 1) / 2) := by
  rcases hq.dvd_mul.mp hdvd with hq1 | hq2
  · exact dvd_mul_of_dvd_left (rad_sub_one_dvd_half_lb5 hQ4 hq hq1) _
  · rcases hq.eq_two_or_odd' with rfl | hq_odd
    · have h2_sub : 2 ∣ (Q - 1) / 2 := rad_sub_one_dvd_half_lb5 hQ4 Nat.prime_two (by omega)
      exact dvd_mul_of_dvd_left h2_sub _
    · have h2dvd : 2 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hmul : q ∣ 2 * ((Q + 1) / 2) := by rwa [Nat.mul_div_cancel' h2dvd]
      have hcop : Nat.Coprime q 2 :=
        hq.coprime_iff_not_dvd.mpr fun h ↦ by
          have hle := Nat.le_of_dvd (by decide) h
          have h2 := hq.two_le
          have hq2 : q = 2 := by omega
          subst hq2
          exact (by decide : ¬ Odd 2) hq_odd
      exact dvd_mul_of_dvd_right (hcop.dvd_of_dvd_mul_left hmul) _

private theorem eq_of_squarefree_mul_sq_eq_lb5 {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hle1 : ∀ {s q : ℕ}, Squarefree s → q.Prime → s.factorization q ≤ 1 := by
    intro s q hs hq
    by_contra h
    have h2 : 2 ≤ s.factorization q := by omega
    have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
    rw [sq] at hq2
    exact hq.not_isUnit (hs q hq2)
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 := hle1 hs₁ hq
      have h2 := hle1 hs₂ hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hLR : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

private theorem exists_effective_abc_of_abc_lb5 (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem pair_s1_s2_abc_lb5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2)
    {s₁ s₂ z₁ z₂ : ℕ} (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂) (hz₁_pos : 0 < z₁) (hz₂_pos : 0 < z₂)
    (hF1 : (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2)
    (hF2 : (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) :
    let r := (P.α + 1) / 2 / 3
    (∀ ε : ℝ, 0 < ε →
      (16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε)) <
        K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) ∧
    (16 : ℝ) ^ 25 * (P.p : ℝ) ^ (88 * r - 50) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
    ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
    ((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
    (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25) := by
  set r : ℕ := (P.α + 1) / 2 / 3
  set Q : ℕ := P.p ^ r
  have hα4 := P.hα4
  have hp4 := P.hp4
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; omega
  have hr_ge1 : 1 ≤ r := by omega
  have hα_eq : P.α = 6 * r - 1 := by
    have hk_eq : (P.α + 1) / 2 = 3 * r := (Nat.mul_div_cancel' hk3).symm
    omega
  have hQ_ge5 : 5 ≤ Q := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have hQ4 : Q % 4 = 1 := by
    dsimp only [Q]
    rw [Nat.pow_mod, hp4, one_pow]
    decide
  have hQ_le_sq : Q ≤ Q ^ 2 := by nlinarith
  have hQ6_eq : Q ^ 6 = P.p ^ (6 * r) := by
    dsimp only [Q]; rw [← pow_mul, mul_comm r 6]
  have h2_Qm1 : 2 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2_Qp1 : 2 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2half_m : 2 * ((Q - 1) / 2) = Q - 1 := Nat.mul_div_cancel' h2_Qm1
  have h2half_p : 2 * ((Q + 1) / 2) = Q + 1 := Nat.mul_div_cancel' h2_Qp1
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have h6id : 1 + (Q - 1) * (Q + 1) * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)) = P.p ^ (6 * r) := by
    rw [← hQ6_eq]
    zify [(by omega : 1 ≤ Q), hQ_le_sq]
    ring
  have habc_eq : 1 + (Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2 = P.p ^ (6 * r) := by
    have h1 := h6id
    rw [hF1, hF2] at h1
    linarith
  have hb_pos : 0 < (Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2 := by
    have hQm1 : 0 < Q - 1 := by omega
    positivity
  set R₁₂ : ℕ := P.p * ((Q - 1) / 2) * ((Q + 1) / 2) * s₁ * z₁ * s₂ * z₂
  have hR₁₂_pos : 0 < R₁₂ := by
    have h1 : 0 < (Q - 1) / 2 := by omega
    have h2 : 0 < (Q + 1) / 2 := by omega
    positivity
  have hrad12 : radical (1 * ((Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2) * P.p ^ (6 * r)) ≤ R₁₂ := by
    refine radical_le_of_primeFactors_dvd hR₁₂_pos fun q hq_mem ↦ ?_
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqdvd : q ∣ ((Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2) * P.p ^ (6 * r) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq_mem
    rcases hq.dvd_mul.mp hqdvd with hqb | hqp6
    · rcases hq.dvd_mul.mp hqb with hqb1 | hqz2
      · rcases hq.dvd_mul.mp hqb1 with hqQ | hqs12
        · exact dvd_trans (rad_pred_mul_succ_dvd_halves_lb5 hQ4 hq hqQ)
            ⟨P.p * s₁ * z₁ * s₂ * z₂, by dsimp only [R₁₂]; ring⟩
        · rcases hq.dvd_mul.mp hqs12 with hqs1 | hqs2
          · exact dvd_trans hqs1 ⟨P.p * ((Q - 1) / 2) * ((Q + 1) / 2) * z₁ * s₂ * z₂,
              by dsimp only [R₁₂]; ring⟩
          · exact dvd_trans hqs2 ⟨P.p * ((Q - 1) / 2) * ((Q + 1) / 2) * s₁ * z₁ * z₂,
              by dsimp only [R₁₂]; ring⟩
      · rcases hq.dvd_mul.mp (hq.dvd_of_dvd_pow hqz2) with hqz1 | hqz2'
        · exact dvd_trans hqz1 ⟨P.p * ((Q - 1) / 2) * ((Q + 1) / 2) * s₁ * s₂ * z₂,
            by dsimp only [R₁₂]; ring⟩
        · exact dvd_trans hqz2' ⟨P.p * ((Q - 1) / 2) * ((Q + 1) / 2) * s₁ * z₁ * s₂,
            by dsimp only [R₁₂]; ring⟩
    · exact dvd_trans (hq.dvd_of_dvd_pow hqp6)
        ⟨((Q - 1) / 2) * ((Q + 1) / 2) * s₁ * z₁ * s₂ * z₂, by dsimp only [R₁₂]; ring⟩
  have h16R12_sq : 16 * R₁₂ ^ 2 < P.p ^ (8 * r + 2) * (s₁ * s₂) := by
    have hmul_eq : 16 * R₁₂ ^ 2 =
        P.p ^ 2 * (s₁ * s₂) * (((Q - 1) * (Q + 1)) *
          ((Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2)) := by
      have h1 : 16 * R₁₂ ^ 2 =
          P.p ^ 2 * (s₁ * s₂) * (((2 * ((Q - 1) / 2)) * (2 * ((Q + 1) / 2))) *
            ((2 * ((Q - 1) / 2)) * (2 * ((Q + 1) / 2)) * (s₁ * s₂) * (z₁ * z₂) ^ 2)) := by
        dsimp only [R₁₂]; ring
      rwa [h2half_m, h2half_p] at h1
    have hlt_a : (Q - 1) * (Q + 1) < Q ^ 2 := by
      zify [(by omega : 1 ≤ Q)]; nlinarith
    have hlt_b : (Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2 < P.p ^ (6 * r) := by omega
    have hlt_prod := Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
    calc
      16 * R₁₂ ^ 2 = P.p ^ 2 * (s₁ * s₂) * (((Q - 1) * (Q + 1)) *
          ((Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2)) := hmul_eq
      _ < P.p ^ 2 * (s₁ * s₂) * (Q ^ 2 * P.p ^ (6 * r)) :=
          Nat.mul_lt_mul_of_pos_left hlt_prod (Nat.mul_pos (pow_pos P.hp_prime.pos 2)
            (Nat.mul_pos hs₁_pos hs₂_pos))
      _ = P.p ^ (8 * r + 2) * (s₁ * s₂) := by
          dsimp only [Q]
          rw [← pow_mul, ← pow_add,
            show P.p ^ (8 * r + 2) = P.p ^ 2 * P.p ^ (r * 2 + 6 * r) by
              rw [← pow_add]; congr 1; omega]
          ring
  have hparam12 : ∀ ε : ℝ, 0 < ε →
      (16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε)) <
        K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
    have habc := hABC_ineq 1 ((Q - 1) * (Q + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2) (P.p ^ (6 * r))
      Nat.zero_lt_one hb_pos habc_eq (Nat.coprime_one_left _)
    have hc_lt : ((P.p ^ (6 * r) : ℕ) : ℝ) < K ε * (R₁₂ : ℝ) ^ (1 + ε) :=
      lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad12) (by linarith))
        hK_pos.le)
    have hsq := pow_lt_pow_left₀ hc_lt (by positivity) (by decide : 2 ≠ 0)
    have hsq_R : (K ε * (R₁₂ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₁₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [mul_pow, ← Real.rpow_natCast ((R₁₂ : ℝ) ^ (1 + ε)),
        ← Real.rpow_mul (Nat.cast_nonneg R₁₂), mul_comm (1 + ε),
        Real.rpow_mul (Nat.cast_nonneg R₁₂), Real.rpow_natCast, Nat.cast_pow]
    rw [hsq_R] at hsq
    have hmul16 := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < (16 : ℝ) ^ (1 + ε))
    have h16R_rew : (16 : ℝ) ^ (1 + ε) * (K ε ^ 2 * ((R₁₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε)) =
        K ε ^ 2 * ((16 * R₁₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [Nat.cast_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      push_cast; ring
    rw [h16R_rew] at hmul16
    have h16R_r : ((16 * R₁₂ ^ 2 : ℕ) : ℝ) < (P.p : ℝ) ^ (8 * r + 2) * ((s₁ * s₂ : ℕ) : ℝ) := by
      exact_mod_cast h16R12_sq
    have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) h16R_r (by linarith : (0 : ℝ) < 1 + ε)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hrpow
    have hsq2 : (16 : ℝ) ^ (1 + ε) * ((P.p ^ (6 * r) : ℕ) : ℝ) ^ 2 <
        K ε ^ 2 * (((P.p : ℝ) ^ (8 * r + 2)) ^ (1 + ε) * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) :=
      lt_trans hmul16 (mul_lt_mul_of_pos_left hrpow (by positivity))
    have hpos_div : (0 : ℝ) < (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by positivity
    have hL_eq : ((P.p ^ (6 * r) : ℕ) : ℝ) ^ 2 =
        (P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε)) *
          (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_add hp_rpos, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hR_eq : ((P.p : ℝ) ^ (8 * r + 2)) ^ (1 + ε) =
        (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le]
    rw [hL_eq, hR_eq] at hsq2
    have hL_reord : (16 : ℝ) ^ (1 + ε) *
        ((P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε)) *
          (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε))) =
        ((16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε))) *
          (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
    have hR_reord : K ε ^ 2 *
        ((P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) =
        (K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          (P.p : ℝ) ^ (((8 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
    rw [hL_reord, hR_reord] at hsq2
    exact lt_of_mul_lt_mul_right hsq2 hpos_div.le
  have h25 : (16 : ℝ) ^ 25 * (P.p : ℝ) ^ (88 * r - 50) <
      K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
    have h := hparam12 (1 / 24) (by norm_num)
    have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
    have hL : ((16 : ℝ) ^ (1 + 1 / 24 : ℝ) *
        (P.p : ℝ) ^ ((4 - 8 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
        (16 : ℝ) ^ 25 * (P.p : ℝ) ^ (88 * r - 50) := by
      have hle : 50 ≤ 88 * r := by omega
      rw [mul_pow, rpow_25_24_pow24_lb5 (by norm_num),
        show (4 - 8 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
          ((88 * r - 50 : ℕ) : ℝ) / 24 by rw [Nat.cast_sub hle]; push_cast; ring,
        rpow_div24_pow24_lb5 hp_rpos.le (88 * r - 50)]
    have hR : (K (1 / 24) ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
        K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
      rw [mul_pow, ← pow_mul, rpow_25_24_pow24_lb5 (Nat.cast_nonneg _)]
    rwa [hL, hR] at hpow
  have hpa7 : ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
    have hle1 : ((P.p ^ P.α : ℕ) : ℝ) ^ 7 ≤ (P.p : ℝ) ^ (88 * r - 50) := by
      rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ hp_ge1 (by omega)
    have hle2 : (P.p : ℝ) ^ (88 * r - 50) ≤ (16 : ℝ) ^ 25 * (P.p : ℝ) ^ (88 * r - 50) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
    exact lt_of_le_of_lt (le_trans hle1 hle2) h25
  have hpa_XS : ((P.p ^ P.α : ℕ) : ℝ) <
      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 7 := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)) (by decide : 1 ≤ 7)
    have h2 : K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ≤
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 hpa7) h2
  have hn_lt : P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 := by
    intro hmlt
    have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast n_lt_euler_pow_cube_lb5 P hmlt
    have h37 : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 7 :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)) (by decide : 3 ≤ 7)
    exact lt_trans (lt_of_lt_of_le hnr h37) hpa7
  exact ⟨hparam12, h25, hpa7, hpa_XS, hn_lt⟩

private theorem pair_s0_s2_abc_lb5
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2)
    {s₀ s₂ y₀ z₂ : ℕ} (hs₀_pos : 0 < s₀) (hs₂_pos : 0 < s₂) (hy₀_pos : 0 < y₀) (hz₂_pos : 0 < z₂)
    (hF0 : (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2)
    (hF2 : (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2) :
    let r := (P.α + 1) / 2 / 3
    (∀ ε : ℝ, 0 < ε →
      (8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε)) <
        K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) ∧
    (8 : ℝ) ^ 25 * (P.p : ℝ) ^ (63 * r - 50) < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
    ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
    ((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
    (P.m < P.p ^ P.α →
      (n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25) ^ 3) := by
  set r : ℕ := (P.α + 1) / 2 / 3
  set Q : ℕ := P.p ^ r
  have hα4 := P.hα4
  have hp4 := P.hp4
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; omega
  have hr_ge1 : 1 ≤ r := by omega
  have hα_eq : P.α = 6 * r - 1 := by
    have hk_eq : (P.α + 1) / 2 = 3 * r := (Nat.mul_div_cancel' hk3).symm
    omega
  have hQ_ge5 : 5 ≤ Q := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have hQ4 : Q % 4 = 1 := by
    dsimp only [Q]
    rw [Nat.pow_mod, hp4, one_pow]
    decide
  have hQ_le_sq : Q ≤ Q ^ 2 := by nlinarith
  have hQ6_eq : Q ^ 6 = P.p ^ (6 * r) := by
    dsimp only [Q]; rw [← pow_mul, mul_comm r 6]
  have h2_Qm1 : 2 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2_Qp1 : 2 ∣ Q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h2half_m : 2 * ((Q - 1) / 2) = Q - 1 := Nat.mul_div_cancel' h2_Qm1
  have h2half_p : 2 * ((Q + 1) / 2) = Q + 1 := Nat.mul_div_cancel' h2_Qp1
  have hp_rpos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have h6id : 1 + (Q - 1) * (Q + 1) * ((Q ^ 2 - Q + 1) * (Q ^ 2 + Q + 1)) = P.p ^ (6 * r) := by
    rw [← hQ6_eq]
    zify [(by omega : 1 ≤ Q), hQ_le_sq]
    ring
  have hQp1_eq : Q + 1 = 2 * s₀ * y₀ ^ 2 := by
    have := h2half_p
    rw [hF0] at this
    linarith
  have habc_eq : 1 + (Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2) =
      P.p ^ (6 * r) := by
    have h1 := h6id
    rw [hQp1_eq, hF2] at h1
    linarith
  have hQ2_pos : 0 < Q ^ 2 - Q + 1 := by nlinarith
  have hb_pos : 0 < (Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2) := by
    have hQm1 : 0 < Q - 1 := by omega
    positivity
  set R₀₂ : ℕ := P.p * ((Q - 1) / 2) * (Q ^ 2 - Q + 1) * s₀ * y₀ * s₂ * z₂
  have hR₀₂_pos : 0 < R₀₂ := by
    have h1 : 0 < (Q - 1) / 2 := by omega
    positivity
  have hrad02 : radical (1 * ((Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2)) *
      P.p ^ (6 * r)) ≤ R₀₂ := by
    refine radical_le_of_primeFactors_dvd hR₀₂_pos fun q hq_mem ↦ ?_
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqdvd : q ∣ ((Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2)) *
        P.p ^ (6 * r) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq_mem
    rcases hq.dvd_mul.mp hqdvd with hqb | hqp6
    · rcases hq.dvd_mul.mp hqb with hqb1 | hqs2z2
      · rcases hq.dvd_mul.mp hqb1 with hqb2 | hqQ2
        · rcases hq.dvd_mul.mp hqb2 with hqQm1 | hq2sy
          · exact dvd_trans (rad_sub_one_dvd_half_lb5 hQ4 hq hqQm1)
              ⟨P.p * (Q ^ 2 - Q + 1) * s₀ * y₀ * s₂ * z₂, by dsimp only [R₀₂]; ring⟩
          · rcases hq.dvd_mul.mp hq2sy with hq2s | hqy2
            · rcases hq.dvd_mul.mp hq2s with hq2 | hqs0
              · have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
                rw [hq_eq2]
                exact dvd_trans (rad_sub_one_dvd_half_lb5 hQ4 Nat.prime_two (by omega))
                  ⟨P.p * (Q ^ 2 - Q + 1) * s₀ * y₀ * s₂ * z₂, by dsimp only [R₀₂]; ring⟩
              · exact dvd_trans hqs0 ⟨P.p * ((Q - 1) / 2) * (Q ^ 2 - Q + 1) * y₀ * s₂ * z₂,
                  by dsimp only [R₀₂]; ring⟩
            · exact dvd_trans (hq.dvd_of_dvd_pow hqy2)
                ⟨P.p * ((Q - 1) / 2) * (Q ^ 2 - Q + 1) * s₀ * s₂ * z₂, by dsimp only [R₀₂]; ring⟩
        · exact dvd_trans hqQ2 ⟨P.p * ((Q - 1) / 2) * s₀ * y₀ * s₂ * z₂,
            by dsimp only [R₀₂]; ring⟩
      · rcases hq.dvd_mul.mp hqs2z2 with hqs2 | hqz2
        · exact dvd_trans hqs2 ⟨P.p * ((Q - 1) / 2) * (Q ^ 2 - Q + 1) * s₀ * y₀ * z₂,
            by dsimp only [R₀₂]; ring⟩
        · exact dvd_trans (hq.dvd_of_dvd_pow hqz2)
            ⟨P.p * ((Q - 1) / 2) * (Q ^ 2 - Q + 1) * s₀ * y₀ * s₂, by dsimp only [R₀₂]; ring⟩
    · exact dvd_trans (hq.dvd_of_dvd_pow hqp6)
        ⟨((Q - 1) / 2) * (Q ^ 2 - Q + 1) * s₀ * y₀ * s₂ * z₂, by dsimp only [R₀₂]; ring⟩
  have h8R02_sq : 8 * R₀₂ ^ 2 < P.p ^ (9 * r + 2) * (s₀ * s₂) := by
    have hmul_eq : 8 * R₀₂ ^ 2 =
        P.p ^ 2 * (s₀ * s₂) * (((Q - 1) * (Q ^ 2 - Q + 1)) *
          ((Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2))) := by
      have h1 : 8 * R₀₂ ^ 2 =
          P.p ^ 2 * (s₀ * s₂) * (((2 * ((Q - 1) / 2)) * (Q ^ 2 - Q + 1)) *
            ((2 * ((Q - 1) / 2)) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2))) := by
        dsimp only [R₀₂]; ring
      rwa [h2half_m] at h1
    have hlt_a : (Q - 1) * (Q ^ 2 - Q + 1) < Q ^ 3 := by
      zify [(by omega : 1 ≤ Q), hQ_le_sq]; nlinarith
    have hlt_b : (Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2) < P.p ^ (6 * r) := by
      omega
    have hlt_prod := Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
    calc
      8 * R₀₂ ^ 2 = P.p ^ 2 * (s₀ * s₂) * (((Q - 1) * (Q ^ 2 - Q + 1)) *
          ((Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2))) := hmul_eq
      _ < P.p ^ 2 * (s₀ * s₂) * (Q ^ 3 * P.p ^ (6 * r)) :=
          Nat.mul_lt_mul_of_pos_left hlt_prod (Nat.mul_pos (pow_pos P.hp_prime.pos 2)
            (Nat.mul_pos hs₀_pos hs₂_pos))
      _ = P.p ^ (9 * r + 2) * (s₀ * s₂) := by
          dsimp only [Q]
          rw [← pow_mul, ← pow_add,
            show P.p ^ (9 * r + 2) = P.p ^ 2 * P.p ^ (r * 3 + 6 * r) by
              rw [← pow_add]; congr 1; omega]
          ring
  have hparam02 : ∀ ε : ℝ, 0 < ε →
      (8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε)) <
        K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε) := by
    intro ε hε
    obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
    have habc := hABC_ineq 1
      ((Q - 1) * (2 * s₀ * y₀ ^ 2) * (Q ^ 2 - Q + 1) * (s₂ * z₂ ^ 2)) (P.p ^ (6 * r))
      Nat.zero_lt_one hb_pos habc_eq (Nat.coprime_one_left _)
    have hc_lt : ((P.p ^ (6 * r) : ℕ) : ℝ) < K ε * (R₀₂ : ℝ) ^ (1 + ε) :=
      lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad02) (by linarith))
        hK_pos.le)
    have hsq := pow_lt_pow_left₀ hc_lt (by positivity) (by decide : 2 ≠ 0)
    have hsq_R : (K ε * (R₀₂ : ℝ) ^ (1 + ε)) ^ 2 = K ε ^ 2 * ((R₀₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [mul_pow, ← Real.rpow_natCast ((R₀₂ : ℝ) ^ (1 + ε)),
        ← Real.rpow_mul (Nat.cast_nonneg R₀₂), mul_comm (1 + ε),
        Real.rpow_mul (Nat.cast_nonneg R₀₂), Real.rpow_natCast, Nat.cast_pow]
    rw [hsq_R] at hsq
    have hmul8 := mul_lt_mul_of_pos_left hsq (by positivity : (0 : ℝ) < (8 : ℝ) ^ (1 + ε))
    have h8R_rew : (8 : ℝ) ^ (1 + ε) * (K ε ^ 2 * ((R₀₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε)) =
        K ε ^ 2 * ((8 * R₀₂ ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [Nat.cast_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      push_cast; ring
    rw [h8R_rew] at hmul8
    have h8R_r : ((8 * R₀₂ ^ 2 : ℕ) : ℝ) < (P.p : ℝ) ^ (9 * r + 2) * ((s₀ * s₂ : ℕ) : ℝ) := by
      exact_mod_cast h8R02_sq
    have hrpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) h8R_r (by linarith : (0 : ℝ) < 1 + ε)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hrpow
    have hsq2 : (8 : ℝ) ^ (1 + ε) * ((P.p ^ (6 * r) : ℕ) : ℝ) ^ 2 <
        K ε ^ 2 * (((P.p : ℝ) ^ (9 * r + 2)) ^ (1 + ε) * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) :=
      lt_trans hmul8 (mul_lt_mul_of_pos_left hrpow (by positivity))
    have hpos_div : (0 : ℝ) < (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by positivity
    have hL_eq : ((P.p ^ (6 * r) : ℕ) : ℝ) ^ 2 =
        (P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε)) *
          (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_add hp_rpos, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    have hR_eq : ((P.p : ℝ) ^ (9 * r + 2)) ^ (1 + ε) =
        (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by
      rw [← Real.rpow_natCast (P.p : ℝ), ← Real.rpow_mul hp_rpos.le]
    rw [hL_eq, hR_eq] at hsq2
    have hL_reord : (8 : ℝ) ^ (1 + ε) *
        ((P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε)) *
          (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε))) =
        ((8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε))) *
          (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
    have hR_reord : K ε ^ 2 *
        ((P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) =
        (K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          (P.p : ℝ) ^ (((9 * r + 2 : ℕ) : ℝ) * (1 + ε)) := by ring
    rw [hL_reord, hR_reord] at hsq2
    exact lt_of_mul_lt_mul_right hsq2 hpos_div.le
  have h25 : (8 : ℝ) ^ 25 * (P.p : ℝ) ^ (63 * r - 50) <
      K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 := by
    have h := hparam02 (1 / 24) (by norm_num)
    have hpow := pow_lt_pow_left₀ h (by positivity) (by decide : 24 ≠ 0)
    have hL : ((8 : ℝ) ^ (1 + 1 / 24 : ℝ) *
        (P.p : ℝ) ^ ((3 - 9 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)))) ^ 24 =
        (8 : ℝ) ^ 25 * (P.p : ℝ) ^ (63 * r - 50) := by
      have hle : 50 ≤ 63 * r := by omega
      rw [mul_pow, rpow_25_24_pow24_lb5 (by norm_num),
        show (3 - 9 * (1 / 24 : ℝ)) * (r : ℝ) - (2 + 2 * (1 / 24 : ℝ)) =
          ((63 * r - 50 : ℕ) : ℝ) / 24 by rw [Nat.cast_sub hle]; push_cast; ring,
        rpow_div24_pow24_lb5 hp_rpos.le (63 * r - 50)]
    have hR : (K (1 / 24) ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + 1 / 24 : ℝ)) ^ 24 =
        K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 := by
      rw [mul_pow, ← pow_mul, rpow_25_24_pow24_lb5 (Nat.cast_nonneg _)]
    rwa [hL, hR] at hpow
  have hpa2 : ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 := by
    have hle1 : ((P.p ^ P.α : ℕ) : ℝ) ^ 2 ≤ (P.p : ℝ) ^ (63 * r - 50) := by
      rw [Nat.cast_pow, ← pow_mul]; exact pow_le_pow_right₀ hp_ge1 (by omega)
    have hle2 : (P.p : ℝ) ^ (63 * r - 50) ≤ (8 : ℝ) ^ 25 * (P.p : ℝ) ^ (63 * r - 50) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8))
    exact lt_of_le_of_lt (le_trans hle1 hle2) h25
  have hpa_XS : ((P.p ^ P.α : ℕ) : ℝ) <
      (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 := by
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 2 := by
      simpa only [pow_one] using
        pow_le_pow_right₀ (Nat.one_le_cast.mpr (pow_pos P.hp_prime.pos P.α)) (by decide : 1 ≤ 2)
    have h2 : K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ≤
        (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 hpa2) h2
  have hn_lt : P.m < P.p ^ P.α →
      (n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25) ^ 3 := by
    intro hmlt
    have hnr : (n : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast n_lt_euler_pow_cube_lb5 P hmlt
    exact lt_trans hnr (pow_lt_pow_left₀ hpa_XS (by positivity) (by decide : 3 ≠ 0))
  exact ⟨hparam02, h25, hpa2, hpa_XS, hn_lt⟩

/-! ### Bloc 1 — Percée `EffectiveABC` (`ε = 1 / 24`) sur `s₁ · s₂` et `s₀ · s₂` (`α ≡ 5 [MOD 6]`) -/

/-- **[Bloc 1 — Thm 1 : Percée mono-équation sur `s₁ · s₂` et `s₀ · s₂` (`α ≡ 5 [MOD 6]`)]** :
Sous `EffectiveABCConjectureStmt K`, pour tout nombre parfait impair `P : OddPerfectParams n`
avec `5 ≤ P.α` et `3 ∣ (P.α + 1) / 2`, en posant `r := (P.α + 1) / 2 / 3` (`1 ≤ r`, impair) et
`Q := P.p ^ r` :
1. (**Paire `s₁ * s₂`**, brise le mur de genre 1 de Sprint 05 à `α = 5` !) :
   `16 ^ 25 * (P.p : ℝ) ^ (88 * r - 50) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25`,
   d'où `((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25`,
   `((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25`,
   et (si `P.m < P.p ^ P.α`) `(n : ℝ) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25` ;
2. (**Paire `s₀ * s₂`**) :
   `8 ^ 25 * (P.p : ℝ) ^ (63 * r - 50) < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25`,
   d'où `((P.p ^ P.α : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25`,
   `((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25`,
   et (si `P.m < P.p ^ P.α`) `(n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25) ^ 3`. -/
theorem alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
    let r := (P.α + 1) / 2 / 3
    let Q := P.p ^ r
    (∀ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ → 0 < s₂ → 0 < z₁ → 0 < z₂ →
      Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((4 - 8 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) ∧
      (16 : ℝ) ^ 25 * (P.p : ℝ) ^ (88 * r - 50) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ∧
      (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * ((s₁ * s₂ : ℕ) : ℝ) ^ 25)) ∧
    (∀ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ → 0 < s₂ → 0 < y₀ → 0 < z₂ →
      (Q + 1) / 2 = s₀ * y₀ ^ 2 → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
      (∀ ε : ℝ, 0 < ε →
        (8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((3 - 9 * ε) * (r : ℝ) - (2 + 2 * ε)) <
          K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) ∧
      (8 : ℝ) ^ 25 * (P.p : ℝ) ^ (63 * r - 50) < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
      ((P.p ^ P.α : ℕ) : ℝ) < (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ∧
      (P.m < P.p ^ P.α →
        (n : ℝ) < ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((s₀ * s₂ : ℕ) : ℝ) ^ 25) ^ 3)) :=
  ⟨fun _ _ _ _ hs₁ hs₂ hz₁ hz₂ hF1 hF2 ↦
      pair_s1_s2_abc_lb5 K hABC P hα5 hk3 hs₁ hs₂ hz₁ hz₂ hF1 hF2,
    fun _ _ _ _ hs₀ hs₂ hy₀ hz₂ hF0 hF2 ↦
      pair_s0_s2_abc_lb5 K hABC P hα5 hk3 hs₀ hs₂ hy₀ hz₂ hF0 hF2⟩

/-! ### Bloc 2 — Structure exacte `α = 5` (gcd, `S³ < 81·s²`, Eisenstein, `Padic.log`) & Finitude -/

/-- **[Bloc 2 — Thm 2 : Structure exacte des paires à `α = 5` (`hResB_alpha5`)]** :
Pour `P.α = 5` avec la 3-factorisation `(p + 1) / 2 = s₀ * y₀ ^ 2`, `p² - p + 1 = s₁ * z₁ ^ 2`,
`p² + p + 1 = s₂ * z₂ ^ 2`, `sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2`, `P.s = s₂ * sB` :
1. `Nat.gcd s₀ s₁ ∣ 3` et `sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁` (`sB ≤ s₀ * s₁`) ;
2. Si `S < sB`, `S < s₁ * s₂` et `S < s₀ * s₂`, alors **`S < s₀ * s₁`**,
   **`S ^ 3 < 81 * P.s ^ 2`**, et au plus un des trois facteurs `{s₀, s₁, s₂}` vérifie `· ≤ T`
   pour tout `T ^ 2 ≤ S` ;
3. Si `P.p % 3 = 1` (via `Padic.log` + `EisensteinDescent`) :
   `3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧ (S < sB → S < s₁ * s₂ → S < s₀ * s₂ → S ^ 3 < P.s ^ 2)` ;
4. Les formes normiques d'Eisenstein `u² + u v + v²` et `4 · = A² + 3 B²` valent pour
   `s₁`, `s₂` et `s₁ * s₂`. -/
theorem alpha_five_pairwise_product_and_eisenstein_tight
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    {s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ}
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hs₂_pos : 0 < s₂) (_hsB_pos : 0 < sB)
    (hy₀_pos : 0 < y₀) (hz₁_pos : 0 < z₁) (_hz₂_pos : 0 < z₂) (hy_pos : 0 < y)
    (hs₀_sf : Squarefree s₀) (hs₁_sf : Squarefree s₁) (_hs₂_sf : Squarefree s₂)
    (hsB_sf : Squarefree sB)
    (hF0 : (P.p + 1) / 2 = s₀ * y₀ ^ 2) (hF1 : P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2)
    (hF2 : P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2)
    (hsBy2 : sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2) (hPs : P.s = s₂ * sB) :
    Nat.gcd s₀ s₁ ∣ 3 ∧ sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ ∧
    (∀ S : ℕ, S < sB → S < s₁ * s₂ → S < s₀ * s₂ →
      S < s₀ * s₁ ∧ S ^ 3 < 81 * P.s ^ 2 ∧
      (∀ T : ℕ, T ^ 2 ≤ S →
        ¬ (s₀ ≤ T ∧ s₁ ≤ T) ∧ ¬ (s₀ ≤ T ∧ s₂ ≤ T) ∧ ¬ (s₁ ≤ T ∧ s₂ ≤ T))) ∧
    (P.p % 3 = 1 →
      3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧
      (∀ S : ℕ, S < sB → S < s₁ * s₂ → S < s₀ * s₂ → S ^ 3 < P.s ^ 2)) ∧
    ((∃ u₁ v₁ : ℕ, s₁ = u₁ ^ 2 + u₁ * v₁ + v₁ ^ 2) ∧
     (∃ A₁ B₁ : ℕ, 4 * s₁ = A₁ ^ 2 + 3 * B₁ ^ 2) ∧
     (∃ u₂ v₂ : ℕ, s₂ = u₂ ^ 2 + u₂ * v₂ + v₂ ^ 2) ∧
     (∃ A₂ B₂ : ℕ, 4 * s₂ = A₂ ^ 2 + 3 * B₂ ^ 2) ∧
     (∃ u v : ℕ, s₁ * s₂ = u ^ 2 + u * v + v ^ 2) ∧
     (∃ A B : ℕ, 4 * (s₁ * s₂) = A ^ 2 + 3 * B ^ 2)) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_p1 : 2 ∣ P.p + 1 := by have := P.hp4; omega
  have hp1_eq : P.p + 1 = 2 * s₀ * y₀ ^ 2 := by
    have h := Nat.mul_div_cancel' h2_p1
    rw [hF0] at h
    linarith
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s₁ hs₀_pos
  have hg_dvd_s0 : g ∣ s₀ := Nat.gcd_dvd_left s₀ s₁
  have hg_dvd_s1 : g ∣ s₁ := Nat.gcd_dvd_right s₀ s₁
  have hg_dvd_3 : g ∣ 3 := by
    have hg_p1 : g ∣ P.p + 1 := dvd_trans hg_dvd_s0 ⟨2 * y₀ ^ 2, by linarith⟩
    have hg_q : g ∣ P.p ^ 2 - P.p + 1 := dvd_trans hg_dvd_s1 ⟨z₁ ^ 2, hF1⟩
    have hid : (P.p + 1) * (P.p - 2) + 3 = P.p ^ 2 - P.p + 1 := by
      zify [(by omega : 2 ≤ P.p), (by nlinarith : P.p ≤ P.p ^ 2)]; ring
    have hg_prod : g ∣ (P.p + 1) * (P.p - 2) := dvd_mul_of_dvd_left hg_p1 (P.p - 2)
    have hsub : (P.p ^ 2 - P.p + 1) - (P.p + 1) * (P.p - 2) = 3 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hg_q hg_prod
  have hsB_g2 : sB * g ^ 2 = s₀ * s₁ := by
    set s₀' : ℕ := s₀ / g
    set s₁' : ℕ := s₁ / g
    have hs₀_eq : g * s₀' = s₀ := Nat.mul_div_cancel' hg_dvd_s0
    have hs₁_eq : g * s₁' = s₁ := Nat.mul_div_cancel' hg_dvd_s1
    have hcop : Nat.Coprime s₀' s₁' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hs₀'_sf : Squarefree s₀' := hs₀_sf.squarefree_of_dvd ⟨g, by linarith⟩
    have hs₁'_sf : Squarefree s₁' := hs₁_sf.squarefree_of_dvd ⟨g, by linarith⟩
    have hprod_sf : Squarefree (s₀' * s₁') := (Nat.squarefree_mul hcop).mpr ⟨hs₀'_sf, hs₁'_sf⟩
    have heq_sq : sB * y ^ 2 = (s₀' * s₁') * (g * y₀ * z₁) ^ 2 := by
      rw [hsBy2, ← hs₀_eq, ← hs₁_eq]; ring
    have hsB_eq : sB = s₀' * s₁' :=
      eq_of_squarefree_mul_sq_eq_lb5 hsB_sf hprod_sf hy_pos
        (Nat.mul_pos (Nat.mul_pos hg_pos hy₀_pos) hz₁_pos) heq_sq
    rw [hsB_eq, ← hs₀_eq, ← hs₁_eq]; ring
  have hS_conseq : ∀ S : ℕ, S < sB → S < s₁ * s₂ → S < s₀ * s₂ →
      S < s₀ * s₁ ∧ S ^ 3 < 81 * P.s ^ 2 ∧
      (∀ T : ℕ, T ^ 2 ≤ S →
        ¬ (s₀ ≤ T ∧ s₁ ≤ T) ∧ ¬ (s₀ ≤ T ∧ s₂ ≤ T) ∧ ¬ (s₁ ≤ T ∧ s₂ ≤ T)) := by
    intro S hSB hS12 hS02
    have hg2_ge1 : 1 ≤ g ^ 2 := pow_pos hg_pos 2
    have hsB_le : sB ≤ s₀ * s₁ := by rw [← hsB_g2]; exact Nat.le_mul_of_pos_right sB hg2_ge1
    have hS01 : S < s₀ * s₁ := lt_of_lt_of_le hSB hsB_le
    have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd_3
    have hprod_eq : (s₀ * s₁) * (s₀ * s₂) * (s₁ * s₂) = (g ^ 2 * P.s) ^ 2 := by
      calc
        (s₀ * s₁) * (s₀ * s₂) * (s₁ * s₂) = (s₀ * s₁) ^ 2 * s₂ ^ 2 := by ring
        _ = (sB * g ^ 2) ^ 2 * s₂ ^ 2 := by rw [← hsB_g2]
        _ = (g ^ 2 * (s₂ * sB)) ^ 2 := by ring
        _ = (g ^ 2 * P.s) ^ 2 := by rw [hPs]
    have hcube : S ^ 3 < (g ^ 2 * P.s) ^ 2 := by
      rw [← hprod_eq, show S ^ 3 = S * S * S by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hS01 hS02) hS12
    have h81 : (g ^ 2 * P.s) ^ 2 ≤ 81 * P.s ^ 2 := by
      have hg4 : g ^ 4 ≤ 81 := Nat.pow_le_pow_left hg_le3 4
      calc
        (g ^ 2 * P.s) ^ 2 = g ^ 4 * P.s ^ 2 := by ring
        _ ≤ 81 * P.s ^ 2 := Nat.mul_le_mul_right _ hg4
    refine ⟨hS01, lt_of_lt_of_le hcube h81, fun T hT2 ↦ ?_⟩
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have := le_trans (Nat.mul_le_mul h0 h1) (by simpa only [sq] using hT2); omega
    · have := le_trans (Nat.mul_le_mul h0 h2) (by simpa only [sq] using hT2); omega
    · have := le_trans (Nat.mul_le_mul h1 h2) (by simpa only [sq] using hT2); omega
  have hp31_conseq : P.p % 3 = 1 →
      3 ∣ P.s ∧ ¬ 3 ∣ P.v ∧ sB = s₀ * s₁ ∧
      (∀ S : ℕ, S < sB → S < s₁ * s₂ → S < s₀ * s₂ → S ^ 3 < P.s ^ 2) := by
    intro hp31
    have h3_dvd_pm1 : 3 ∣ P.p - 1 := by omega
    have hpadic := lock_b_alpha_five_three_dvd_s_of_mod_three P hα5 h3_dvd_pm1
    have hg_eq1 : g = 1 := by
      rcases (Nat.prime_three).eq_one_or_self_of_dvd g hg_dvd_3 with h1 | h3
      · exact h1
      · exfalso
        have h3_p1 : 3 ∣ P.p + 1 := dvd_trans (h3 ▸ hg_dvd_s0) ⟨2 * y₀ ^ 2, by linarith⟩
        omega
    have hsB_eq : sB = s₀ * s₁ := by rw [← hsB_g2, hg_eq1]; ring
    refine ⟨hpadic.1, hpadic.2, hsB_eq, fun S hSB hS12 hS02 ↦ ?_⟩
    have hprod_eq : (s₀ * s₁) * (s₀ * s₂) * (s₁ * s₂) = P.s ^ 2 := by
      calc
        (s₀ * s₁) * (s₀ * s₂) * (s₁ * s₂) = (s₀ * s₁) ^ 2 * s₂ ^ 2 := by ring
        _ = (s₂ * (s₀ * s₁)) ^ 2 := by ring
        _ = P.s ^ 2 := by rw [hPs, hsB_eq]
    have hS01 : S < s₀ * s₁ := hsB_eq ▸ hSB
    rw [← hprod_eq, show S ^ 3 = S * S * S by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hS01 hS02) hS12
  have heis := lock_b_alpha_mod_six_eq_five_eisenstein_descent P (by omega : P.α % 6 = 5)
    hs₁_pos hs₂_pos (by simpa [hα5] using hF1) (by simpa [hα5] using hF2)
  exact ⟨hg_dvd_3, hsB_g2, hS_conseq, hp31_conseq,
    ⟨heis.1, heis.2.1, heis.2.2.1, heis.2.2.2.1, heis.2.2.2.2.1, heis.2.2.2.2.2.1⟩⟩

/-- **[Bloc 2 — Thm 3 : Couplage Nielsen (`hResC_alpha_ge5_tight`) & Finitude 4-variantes `α = 5`]** :
1. Sous `EffectiveABCConjectureStmt K`, pour `P.α = 5`, `omega P.index ≤ K_d` et la même enveloppe
   `X_S` de `AssemblyStatusV4` (`3^25 * K(1/24)^48 * (max S 1)^25 ≤ X_S`), si `s₁ * s₂ ≤ S` ou
   `s₀ * s₂ ≤ S`, alors `P.p ^ 5 < X_S` et `n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S))`
   (sans `P.m < P.p ^ 5` !) ;
2. L'ensemble des nombres parfaits impairs à `P.α = 5`, `(P.m < P.p ^ 5 ∨ omega P.index ≤ K_d)`,
   et `(s₁ * s₂ ≤ S ∨ s₀ * s₂ ≤ S)` est **fini** sous `EffectiveABC`, `ABC`, `NTermABC` et
   `BakerExplicitABC`. -/
theorem alpha_five_pairwise_nielsen_and_finite_of_abc (K_d S : ℕ) :
    let CapturedPair5 : Set ℕ :=
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 5 ∧ (P.m < P.p ^ 5 ∨ omega P.index ≤ K_d) ∧
        ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₁ * s₂ ≤ S) ∨
         (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
            (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₀ * s₂ ≤ S))}
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (X_S : ℕ), (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 5 → omega P.index ≤ K_d →
        ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₁ * s₂ ≤ S) ∨
         (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
            (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₀ * s₂ ≤ S)) →
        P.p ^ 5 < X_S ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S))) ∧
    ((∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedPair5.Finite) ∧
     (ABCConjectureStmt → CapturedPair5.Finite) ∧
     (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K → CapturedPair5.Finite) ∧
     (BakerExplicitABCStmt → CapturedPair5.Finite)) := by
  intro CapturedPair5
  have hpa_lt : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (X_S : ℕ), (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
      ∀ (n : ℕ) (P : OddPerfectParams n), P.α = 5 →
        ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₁ * s₂ ≤ S) ∨
         (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
            (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₀ * s₂ ≤ S)) →
        P.p ^ 5 < X_S := by
    intro K hABC X_S hXS n P hα5 hpair
    have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
    have hmain := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P
      (by omega : 5 ≤ P.α) (by rw [hα5])
    have hQ_eq : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hα5]; simp
    have hpa_r : ((P.p ^ 5 : ℕ) : ℝ) < (X_S : ℝ) := by
      rcases hpair with ⟨s₁, s₂, z₁, z₂, hs₁, hs₂, hz₁, hz₂, hF1, hF2, hle⟩ |
        ⟨s₀, s₂, y₀, z₂, hs₀, hs₂, hy₀, hz₂, hF0, hF2, hle⟩
      · have h1 := (hmain.1 s₁ s₂ z₁ z₂ hs₁ hs₂ hz₁ hz₂
          (by simpa [hQ_eq] using hF1) (by simpa [hQ_eq] using hF2)).2.2.2.1
        rw [hα5] at h1
        have hs_le : ((s₁ * s₂ : ℕ) : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hle (le_max_left S 1)
        have hpow_le : ((s₁ * s₂ : ℕ) : ℝ) ^ 25 ≤ ((max S 1 : ℕ) : ℝ) ^ 25 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 25
        exact lt_of_lt_of_le h1 (le_trans
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hXS)
      · have h1 := (hmain.2 s₀ s₂ y₀ z₂ hs₀ hs₂ hy₀ hz₂
          (by simpa [hQ_eq] using hF0) (by simpa [hQ_eq] using hF2)).2.2.2.1
        rw [hα5] at h1
        have hs_le : ((s₀ * s₂ : ℕ) : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans hle (le_max_left S 1)
        have hpow_le : ((s₀ * s₂ : ℕ) : ℝ) ^ 25 ≤ ((max S 1 : ℕ) : ℝ) ^ 25 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 25
        exact lt_of_lt_of_le h1 (le_trans
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hXS)
    exact Nat.cast_lt.mp hpa_r
  have hniel : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (X_S : ℕ), (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25 ≤ (X_S : ℝ) →
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 5 → omega P.index ≤ K_d →
        ((∃ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 0 < z₁ ∧ 0 < z₂ ∧
            P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₁ * s₂ ≤ S) ∨
         (∃ s₀ s₂ y₀ z₂ : ℕ, 0 < s₀ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₂ ∧
            (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧
            s₀ * s₂ ≤ S)) →
        P.p ^ 5 < X_S ∧ n < 2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)) := by
    intro K hABC X_S hXS n hodd hperf P hα5 hKd hpair
    have h5 := hpa_lt K hABC X_S hXS n P hα5 hpair
    have hbridge := (nielsen_bridge_and_alpha_ge_five_small_euler_bounds n hodd hperf P).1.2.2.2.2.2.2
      K_d X_S hKd (by rwa [hα5])
    exact ⟨h5, hbridge.2⟩
  refine ⟨hniel, ?_⟩
  have heff : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → CapturedPair5.Finite := by
    intro K hABC
    obtain ⟨X_S, hXS⟩ := exists_nat_gt ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25)
    set B : ℕ := max (X_S ^ 3) (2 ^ (4 ^ (1 + K_d + Nat.log 9 X_S)))
    refine (Set.finite_lt_nat B).subset ?_
    rintro n ⟨hodd, hperf, P, hα5, hbr, hpair⟩
    rcases hbr with hmlt | hKd
    · have h5 := hpa_lt K hABC X_S hXS.le n P hα5 hpair
      have hn3 : n < (P.p ^ 5) ^ 3 := by
        have := n_lt_euler_pow_cube_lb5 P (hα5.symm ▸ hmlt)
        rwa [hα5] at this
      have hcube : (P.p ^ 5) ^ 3 < X_S ^ 3 := Nat.pow_lt_pow_left h5 (by decide : 3 ≠ 0)
      exact lt_of_lt_of_le (lt_trans hn3 hcube) (le_max_left _ _)
    · exact lt_of_lt_of_le (hniel K hABC X_S hXS.le n hodd hperf P hα5 hKd hpair).2
        (le_max_right _ _)
  refine ⟨heff, fun hABC ↦ ?_, fun K hNT ↦ heff (K 3) (effective_abc_of_nterm_abc K hNT),
    fun hBaker ↦ ?_⟩
  · obtain ⟨K, hEff⟩ := exists_effective_abc_of_abc_lb5 hABC
    exact heff K hEff
  · obtain ⟨K, hEff⟩ := baker_explicit_abc_imp_effective_abc.2 hBaker
    exact heff K hEff

/-! ### Bloc 3 — Filtre anti-*spoof* & témoins frontières (`100 % ℕ`) -/

/-- Certification symbolique sur `descartesSpoof` (`198585576189 = 22021 * 3003^2`), sur les
témoins frontières de `α = 5` (`p = 17` avec `s₀ = 1`, `p = 313` avec `s₂ = 3` Pell), et sur
l'identité `16 * R₁₂² < p¹⁰ * s₁ * s₂`, `8 * R₀₂² < p¹¹ * s₀ * s₂`. -/
theorem descartesSpoof_and_alpha_five_pairwise_filter :
    ((313 + 1) / 2 = 157 * 1 ^ 2 ∧ 313 ^ 2 - 313 + 1 = 1993 * 7 ^ 2 ∧
      313 ^ 2 + 313 + 1 = 3 * 181 ^ 2 ∧
      Nat.gcd 157 1993 = 1 ∧ 16 * (313 * 156 * 157 * 1993 * 7 * 3 * 181) ^ 2 < 313 ^ 10 * (1993 * 3) ∧
      8 * (313 * 156 * (313 ^ 2 - 313 + 1) * 157 * 1 * 3 * 181) ^ 2 < 313 ^ 11 * (157 * 3)) ∧
    ((17 + 1) / 2 = 1 * 3 ^ 2 ∧ 17 ^ 2 - 17 + 1 = 273 * 1 ^ 2 ∧ 17 ^ 2 + 17 + 1 = 307 * 1 ^ 2 ∧
      27 ∣ 17 ^ 3 + 1 ∧ ¬ (81 ∣ 17 ^ 3 + 1)) ∧
    (198585576189 = 22021 * 3003 ^ 2 ∧ ¬ Nat.Prime 22021) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, ?_⟩⟩
  intro hprime
  have h19 : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
  rcases hprime.eq_one_or_self_of_dvd 19 h19 with h | h <;> omega

end Strategy.Proofs
