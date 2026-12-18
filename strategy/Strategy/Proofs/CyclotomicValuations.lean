module

public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.PadicLogarithms

/-!
# Valuations $\ell$-adiques cyclotomiques & pont `Padic.log` pour le Verrou B

Combine deux techniques issues de l'analyse des dépôts de référence :
1. Le motif de valuation de sommes géométriques de `GaussValuation.lean`
   (`external/riemann-hypothesis`, commit `406bf42fd1aa`, Apache-2.0) réécrit en pur Mathlib `v4.37.0` ;
2. L'isométrie locale du logarithme $p$-adique `Padic.norm_log` portée dans
   `Strategy.Proofs.PadicLogarithms` (`openai/math`, commit `d8a83e95f278`, Apache-2.0).

## Résultats principaux (zéro `sorry`, zéro `axiom`, zéro `native_decide`, zéro `instance`)

- **Bloc 1 (Sommes géométriques `ℕ`)** : `geom_sum_range_mul_nat`,
  `pow_dvd_geom_sum_prime_pow_of_dvd_sub_one`, `sigma_one_prime_pow_dvd_of_prime_pow_dvd`.
- **Bloc 2 (Pont `Padic.log` ↔ LTE exact pour tout premier impair `ℓ ≥ 3`)** :
  - `padicNorm_log_pow_eq_sub_one` : pour `ℓ` premier impair et `ℓ ∣ a - 1`,
    `‖(a : ℚ_[ℓ]) ^ k - 1‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) - 1‖` via `Padic.norm_log` et `Padic.log_pow` ;
  - `lte_multiplicity_pow_sub_one_via_padic_log` :
    `multiplicity ℓ (a ^ k - 1) = multiplicity ℓ (a - 1) + multiplicity ℓ k` ;
  - `lte_multiplicity_sigma_prime_pow_via_padic_log` : pour `p` premier et `ℓ ∣ p - 1` (`2 < ℓ`),
    `multiplicity ℓ (σ 1 (p ^ α)) = multiplicity ℓ (α + 1)`.
- **Bloc 3 (Application au Verrou B)** :
  - `lock_b_padic_log_sigma_identity` & `lock_b_odd_prime_dvd_s_iff_odd_val` :
    pour tout premier impair `ℓ ∣ P.p - 1`,
    `multiplicity ℓ (P.α + 1) = multiplicity ℓ P.s + 2 * multiplicity ℓ P.v` et
    **`ℓ ∣ P.s ↔ Odd (multiplicity ℓ (P.α + 1))`** ;
  - `lock_b_alpha_five_three_dvd_s_of_mod_three` : à `P.α = 5`, si `3 ∣ P.p - 1` alors
    `3 ∣ P.s ∧ ¬ 3 ∣ P.v`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset PadicComplex
open scoped sigma

/-! ### Bloc 1 — Sommes géométriques et divisibilité $\ell$-adique -/

/-- Factorisation multiplicative des sommes géométriques sur `ℕ` :
`∑_{i < m * n} a ^ i = (∑_{i < m} a ^ i) * ∑_{j < n} (a ^ m) ^ j`. -/
theorem geom_sum_range_mul_nat (a m n : ℕ) :
    ∑ i ∈ range (m * n), a ^ i = (∑ i ∈ range m, a ^ i) * ∑ j ∈ range n, (a ^ m) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add, ih]
    congr 1
    calc
      ∑ x ∈ range m, a ^ (m * n + x)
          = ∑ x ∈ range m, (a ^ x * (a ^ m) ^ n) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [pow_add, pow_mul, mul_comm]
      _ = (∑ x ∈ range m, a ^ x) * (a ^ m) ^ n := (Finset.sum_mul ..).symm

/-- Si `ℓ ∣ a - 1` (`1 ≤ a`), alors `ℓ ∣ ∑_{i < ℓ} a ^ i`. -/
theorem dvd_geom_sum_of_dvd_sub_one {ℓ a : ℕ} (ha : 1 ≤ a) (hmod : ℓ ∣ a - 1) :
    ℓ ∣ ∑ i ∈ range ℓ, a ^ i := by
  have h1 : ∀ i : ℕ, a ^ i ≡ 1 [MOD ℓ] := by
    intro i
    have hbase : a ≡ 1 [MOD ℓ] := (Nat.modEq_iff_dvd' ha).mpr hmod |>.symm
    simpa only [one_pow] using hbase.pow i
  have hsum : ∑ i ∈ range ℓ, a ^ i ≡ ∑ _i ∈ range ℓ, 1 [MOD ℓ] := by
    clear hmod ha
    induction (range ℓ) using Finset.induction with
    | empty => rfl
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (h1 x).add ih
  have hconst : ∑ _i ∈ range ℓ, 1 = ℓ := by simp
  rw [hconst] at hsum
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hsum)

/-- Version `ℕ` de `GaussValuation.le_ellVal_geom_sum` : si `ℓ ∣ a - 1` (`1 ≤ a`), alors pour tout
`k : ℕ`, `ℓ ^ k ∣ ∑_{i < ℓ ^ k} a ^ i`. -/
theorem pow_dvd_geom_sum_prime_pow_of_dvd_sub_one {ℓ a : ℕ} (ha : 1 ≤ a) (hmod : ℓ ∣ a - 1)
    (k : ℕ) : ℓ ^ k ∣ ∑ i ∈ range (ℓ ^ k), a ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, geom_sum_range_mul_nat]
    have hpow_ge1 : 1 ≤ a ^ (ℓ ^ k) := one_le_pow₀ ha
    have hpow_mod : ℓ ∣ a ^ (ℓ ^ k) - 1 := by
      have hbase : a ≡ 1 [MOD ℓ] := (Nat.modEq_iff_dvd' ha).mpr hmod |>.symm
      have hpow : a ^ (ℓ ^ k) ≡ 1 [MOD ℓ] := by
        simpa only [one_pow] using hbase.pow (ℓ ^ k)
      exact (Nat.modEq_iff_dvd' hpow_ge1).mp hpow.symm
    exact mul_dvd_mul ih (dvd_geom_sum_of_dvd_sub_one hpow_ge1 hpow_mod)

/-- Application directe à `σ 1 (p ^ α)` : si `ℓ ∣ p - 1` et `ℓ ^ k ∣ α + 1`, alors
`ℓ ^ k ∣ σ 1 (p ^ α)`. -/
theorem sigma_one_prime_pow_dvd_of_prime_pow_dvd {p ℓ k α : ℕ} (hp : p.Prime)
    (hmod : ℓ ∣ p - 1) (hdvd : ℓ ^ k ∣ α + 1) :
    ℓ ^ k ∣ σ 1 (p ^ α) := by
  obtain ⟨m, hm⟩ := hdvd
  rw [sigma_one_prime_pow hp, hm, geom_sum_range_mul_nat]
  exact dvd_mul_of_dvd_left (pow_dvd_geom_sum_prime_pow_of_dvd_sub_one hp.one_le hmod k) _

/-! ### Bloc 2 — Pont `Padic.log` ↔ LTE exact pour tout premier impair `ℓ ≥ 3` -/

/-- Pour tout premier impair `ℓ ≥ 3`, tout entier `a > 1` tel que `ℓ ∣ a - 1`, et tout `k > 0`,
le logarithme `ℓ`-adique `Padic.log` fournit l'isométrie exacte :
`‖(a : ℚ_[ℓ]) ^ k - 1‖ = ‖Padic.log ((a : ℚ_[ℓ]) ^ k)‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) - 1‖`. -/
theorem padicNorm_log_pow_eq_sub_one {ℓ a k : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : 2 < ℓ) (ha : 1 < a) (hmod : ℓ ∣ a - 1) :
    ‖(a : ℚ_[ℓ]) ^ k - 1‖ = ‖Padic.log ((a : ℚ_[ℓ]) ^ k)‖ ∧
    ‖Padic.log ((a : ℚ_[ℓ]) ^ k)‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) - 1‖ := by
  have ha1_pos : 0 < a - 1 := by omega
  have hcast_sub : (a : ℚ_[ℓ]) - 1 = ((a - 1 : ℕ) : ℚ_[ℓ]) := by
    rw [Nat.cast_sub (le_of_lt ha), Nat.cast_one]
  have hval_ge1 : 1 ≤ multiplicity ℓ (a - 1) := by
    have hfin : FiniteMultiplicity ℓ (a - 1) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, ha1_pos⟩
    exact (hfin.pow_dvd_iff_le_multiplicity).mp (by simpa using hmod)
  have hnorm_sub_le : ‖(a : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ)⁻¹ := by
    rw [hcast_sub, PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] ha1_pos]
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.out.one_le
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.out.pos
    have hpow_ge : (ℓ : ℝ) ^ 1 ≤ (ℓ : ℝ) ^ multiplicity ℓ (a - 1) :=
      pow_le_pow_right₀ hℓ_ge1 hval_ge1
    rw [pow_one] at hpow_ge
    exact inv_anti₀ hℓ_pos hpow_ge
  have hrad : ‖(a : ℚ_[ℓ]) - 1‖ < expRadius ℓ :=
    hnorm_sub_le.trans_lt (inv_p_lt_expRadius_of_two_lt ℓ hℓ2)
  have hrad_pow : ‖(a : ℚ_[ℓ]) ^ k - 1‖ < expRadius ℓ :=
    PadicComplex.LogTheory.close_pow (expRadius_lt_one ℓ).le hrad k
  have hnorm_log_a : ‖Padic.log (a : ℚ_[ℓ])‖ = ‖(a : ℚ_[ℓ]) - 1‖ := Padic.norm_log hrad
  have hnorm_log_ak : ‖Padic.log ((a : ℚ_[ℓ]) ^ k)‖ = ‖(a : ℚ_[ℓ]) ^ k - 1‖ :=
    Padic.norm_log hrad_pow
  refine ⟨hnorm_log_ak.symm, ?_⟩
  rw [Padic.log_pow, norm_mul, hnorm_log_a]

/-- **Théorème LTE exact via `Padic.log`** : pour tout premier impair `ℓ ≥ 3`, tout entier `a > 1`
tel que `ℓ ∣ a - 1` et tout `k > 0`,
`multiplicity ℓ (a ^ k - 1) = multiplicity ℓ (a - 1) + multiplicity ℓ k`. -/
theorem lte_multiplicity_pow_sub_one_via_padic_log {ℓ a k : ℕ} (hℓ : ℓ.Prime)
    (hℓ2 : 2 < ℓ) (ha : 1 < a) (hmod : ℓ ∣ a - 1) (hk : 0 < k) :
    multiplicity ℓ (a ^ k - 1) = multiplicity ℓ (a - 1) + multiplicity ℓ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hpair := padicNorm_log_pow_eq_sub_one (ℓ := ℓ) (a := a) (k := k) hℓ2 ha hmod
  have heq : ‖(a : ℚ_[ℓ]) ^ k - 1‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) - 1‖ := hpair.1.trans hpair.2
  have ha1_pos : 0 < a - 1 := by omega
  have hak1_pos : 0 < a ^ k - 1 := by
    have : 1 < a ^ k := one_lt_pow₀ ha hk.ne'
    omega
  have hcast1 : (a : ℚ_[ℓ]) - 1 = ((a - 1 : ℕ) : ℚ_[ℓ]) := by
    rw [Nat.cast_sub (le_of_lt ha), Nat.cast_one]
  have hcastk : (a : ℚ_[ℓ]) ^ k - 1 = ((a ^ k - 1 : ℕ) : ℚ_[ℓ]) := by
    rw [Nat.cast_sub (one_le_pow₀ (le_of_lt ha)), Nat.cast_pow, Nat.cast_one]
  rw [hcastk, hcast1,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] hak1_pos,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] hk,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] ha1_pos,
    ← mul_inv, ← pow_add] at heq
  have hpow_eq : (ℓ : ℝ) ^ multiplicity ℓ (a ^ k - 1) =
      (ℓ : ℝ) ^ (multiplicity ℓ k + multiplicity ℓ (a - 1)) := inv_injective heq
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
  have hfinal := (pow_right_strictMono₀ hℓ_gt1).injective hpow_eq
  omega

/-- **LTE exact sur `σ 1 (p ^ α)` via `Padic.log`** : pour tout premier `p`, tout premier impair
`ℓ ≥ 3` divisant `p - 1` et tout `α : ℕ`,
`multiplicity ℓ (σ 1 (p ^ α)) = multiplicity ℓ (α + 1)`. -/
theorem lte_multiplicity_sigma_prime_pow_via_padic_log {p ℓ α : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hmod : ℓ ∣ p - 1) :
    multiplicity ℓ (σ 1 (p ^ α)) = multiplicity ℓ (α + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hp α
  have hprod : (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) - 1 := by omega
  have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hσ_pos : 0 < σ 1 (p ^ α) := by
    rw [sigma_one_prime_pow hp]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos α)⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hmul : multiplicity ℓ ((p - 1) * σ 1 (p ^ α)) =
      multiplicity ℓ (p - 1) + multiplicity ℓ (σ 1 (p ^ α)) :=
    Nat.multiplicity_mul hp1_pos.ne' hσ_pos.ne'
  have hlte := lte_multiplicity_pow_sub_one_via_padic_log hℓ hℓ2 hp.one_lt hmod (by omega : 0 < α + 1)
  rw [← hprod, hmul] at hlte
  omega

/-! ### Bloc 3 — Application directe au Verrou B (`OddPerfectParams n`) -/

/-- **Identité `Padic.log` & valuation exacte sur le Verrou B** :
pour tout nombre parfait impair `P : OddPerfectParams n` et tout premier impair `ℓ ∣ P.p - 1` :
1. `‖Padic.log ((P.p : ℚ_[ℓ]) ^ (P.α + 1))‖ = ‖((P.α + 1 : ℕ) : ℚ_[ℓ])‖ * ‖(P.p : ℚ_[ℓ]) - 1‖` ;
2. `multiplicity ℓ (σ 1 (P.p ^ P.α)) = multiplicity ℓ (P.α + 1)` ;
3. `multiplicity ℓ (P.α + 1) = multiplicity ℓ P.s + 2 * multiplicity ℓ P.v`. -/
theorem lock_b_padic_log_sigma_identity {n ℓ : ℕ} (P : OddPerfectParams n)
    [hℓ : Fact ℓ.Prime] (hℓ2 : 2 < ℓ) (hmod : ℓ ∣ P.p - 1) :
    ‖Padic.log ((P.p : ℚ_[ℓ]) ^ (P.α + 1))‖ =
      ‖((P.α + 1 : ℕ) : ℚ_[ℓ])‖ * ‖(P.p : ℚ_[ℓ]) - 1‖ ∧
    multiplicity ℓ (σ 1 (P.p ^ P.α)) = multiplicity ℓ (P.α + 1) ∧
    multiplicity ℓ (P.α + 1) = multiplicity ℓ P.s + 2 * multiplicity ℓ P.v := by
  have hpadic := (padicNorm_log_pow_eq_sub_one (ℓ := ℓ) (a := P.p) (k := P.α + 1)
    hℓ2 P.hp_prime.one_lt hmod).2
  have hlte := lte_multiplicity_sigma_prime_pow_via_padic_log (α := P.α) P.hp_prime hℓ.out hℓ2 hmod
  have h2s_ne : 2 * P.s ≠ 0 := (Nat.mul_pos (by decide) P.hs_pos).ne'
  have hv2_ne : P.v ^ 2 ≠ 0 := (pow_pos P.hv_pos 2).ne'
  have hmul_sv : multiplicity ℓ (2 * P.s * P.v ^ 2) =
      multiplicity ℓ 2 + multiplicity ℓ P.s + 2 * multiplicity ℓ P.v := by
    rw [Nat.multiplicity_mul h2s_ne hv2_ne,
      Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) P.hs_pos.ne',
      sq, Nat.multiplicity_mul P.hv_pos.ne' P.hv_pos.ne', two_mul]
  have hℓ_not_dvd_2 : ¬ ℓ ∣ 2 := fun hd ↦ by
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hval2 : multiplicity ℓ 2 = 0 := by
    by_contra hne
    have hfin2 : FiniteMultiplicity ℓ 2 := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, by decide⟩
    have hge1 : 1 ≤ multiplicity ℓ 2 := by omega
    exact hℓ_not_dvd_2 (by simpa using hfin2.pow_dvd_iff_le_multiplicity.mpr hge1)
  rw [P.hsigma_p, hmul_sv, hval2, zero_add] at hlte
  exact ⟨hpadic, by rw [P.hsigma_p, hmul_sv, hval2, zero_add]; exact hlte, hlte.symm⟩

/-- **Critère exact de divisibilité dans `P.s` sur le Verrou B** :
pour tout premier impair `ℓ ∣ P.p - 1`, `ℓ` divise la partie sans facteur carré `P.s` si et
seulement si `multiplicity ℓ (P.α + 1)` est impair. En particulier, si `ℓ ∤ P.α + 1`, alors
`¬ ℓ ∣ P.s` et `¬ ℓ ∣ P.v`. -/
theorem lock_b_odd_prime_dvd_s_iff_odd_val {n ℓ : ℕ} (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ) (hmod : ℓ ∣ P.p - 1) :
    (ℓ ∣ P.s ↔ Odd (multiplicity ℓ (P.α + 1))) ∧
    (¬ ℓ ∣ P.α + 1 → ¬ ℓ ∣ P.s ∧ ¬ ℓ ∣ P.v) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hval := (lock_b_padic_log_sigma_identity P hℓ2 hmod).2.2
  have hs_le1 : multiplicity ℓ P.s ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ multiplicity ℓ P.s := by omega
    have hfin : FiniteMultiplicity ℓ P.s := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, P.hs_pos⟩
    have hsq : ℓ ^ 2 ∣ P.s := hfin.pow_dvd_iff_le_multiplicity.mpr h2
    rw [sq] at hsq
    exact hℓ.not_isUnit (P.hs_squarefree ℓ hsq)
  have hs_dvd_iff : ℓ ∣ P.s ↔ multiplicity ℓ P.s = 1 := by
    have hfin : FiniteMultiplicity ℓ P.s := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, P.hs_pos⟩
    constructor
    · intro hd
      have hge1 : 1 ≤ multiplicity ℓ P.s := hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hd)
      omega
    · intro h1
      simpa using hfin.pow_dvd_iff_le_multiplicity.mpr (le_of_eq h1.symm)
  refine ⟨?_, ?_⟩
  · rw [hs_dvd_iff, hval]
    constructor
    · intro h1
      rw [h1]
      exact ⟨multiplicity ℓ P.v, by ring⟩
    · rintro ⟨t, ht⟩
      omega
  · intro hndvd
    have h0 : multiplicity ℓ (P.α + 1) = 0 := by
      by_contra hne
      have hfinα : FiniteMultiplicity ℓ (P.α + 1) :=
        Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, Nat.succ_pos P.α⟩
      have hge1 : 1 ≤ multiplicity ℓ (P.α + 1) := by omega
      exact hndvd (by simpa using hfinα.pow_dvd_iff_le_multiplicity.mpr hge1)
    rw [h0] at hval
    have hs0 : multiplicity ℓ P.s = 0 := by omega
    have hv0 : multiplicity ℓ P.v = 0 := by omega
    have hfin_v : FiniteMultiplicity ℓ P.v := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, P.hv_pos⟩
    refine ⟨fun hd ↦ by rw [hs_dvd_iff] at hd; omega, fun hd ↦ ?_⟩
    have hge1 : 1 ≤ multiplicity ℓ P.v := hfin_v.pow_dvd_iff_le_multiplicity.mp (by simpa using hd)
    omega

/-- Spécialisation à `hResB_alpha5` (`P.α = 5`) : si `3 ∣ P.p - 1` (i.e. `p ≡ 1 [MOD 3]`), alors
`3 ∣ P.s` et `¬ 3 ∣ P.v` (car `multiplicity 3 6 = 1`). -/
theorem lock_b_alpha_five_three_dvd_s_of_mod_three {n : ℕ} (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hmod3 : 3 ∣ P.p - 1) :
    3 ∣ P.s ∧ ¬ 3 ∣ P.v := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval := (lock_b_padic_log_sigma_identity (ℓ := 3) P (by decide) hmod3).2.2
  have hm36 : multiplicity 3 (5 + 1) = 1 := by
    change multiplicity 3 6 = 1
    have hfin : FiniteMultiplicity 3 6 := Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
    have hge : 1 ≤ multiplicity 3 6 := hfin.pow_dvd_iff_le_multiplicity.mp (by decide)
    have hlt : ¬ 2 ≤ multiplicity 3 6 := fun h2 ↦ by
      have h96 : 3 ^ 2 ∣ 6 := hfin.pow_dvd_iff_le_multiplicity.mpr h2
      have hle : 3 ^ 2 ≤ 6 := Nat.le_of_dvd (by decide) h96
      omega
    omega
  rw [hα5, hm36] at hval
  have hcrit := (lock_b_odd_prime_dvd_s_iff_odd_val P (by decide) (by decide) hmod3).1
  have h3s : 3 ∣ P.s := hcrit.mpr (by rw [hα5, hm36]; exact ⟨0, rfl⟩)
  have hfin_s : FiniteMultiplicity 3 P.s := Nat.finiteMultiplicity_iff.mpr ⟨by decide, P.hs_pos⟩
  have hs1 : 1 ≤ multiplicity 3 P.s := hfin_s.pow_dvd_iff_le_multiplicity.mp (by simpa using h3s)
  have hv0 : multiplicity 3 P.v = 0 := by omega
  have hfin_v : FiniteMultiplicity 3 P.v := Nat.finiteMultiplicity_iff.mpr ⟨by decide, P.hv_pos⟩
  refine ⟨h3s, fun hd ↦ ?_⟩
  have hge1 : 1 ≤ multiplicity 3 P.v := hfin_v.pow_dvd_iff_le_multiplicity.mp (by simpa using hd)
  omega

/-! ### Bloc 4 — Extension `Padic.log` LTE duale sur `a ^ k + 1` (`k` impair) & demi-équations Verrou B -/

/-- **Isométrie `Padic.log` duale sur `a ^ k + 1`** : pour tout premier impair `ℓ ≥ 3`,
tout entier `a : ℕ` tel que `ℓ ∣ a + 1`, et tout `k : ℕ` impair, en posant `x = -(a : ℚ_[ℓ])`,
on a `‖x - 1‖ = ‖(a : ℚ_[ℓ]) + 1‖ < expRadius ℓ` et `x ^ k - 1 = -((a : ℚ_[ℓ]) ^ k + 1)`, d'où :
`‖(a : ℚ_[ℓ]) ^ k + 1‖ = ‖Padic.log ((-(a : ℚ_[ℓ])) ^ k)‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) + 1‖`. -/
theorem padicNorm_log_pow_add_one_eq_add_one {ℓ a k : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : 2 < ℓ) (hmod : ℓ ∣ a + 1) (hk : Odd k) :
    ‖(a : ℚ_[ℓ]) ^ k + 1‖ = ‖Padic.log ((-(a : ℚ_[ℓ])) ^ k)‖ ∧
    ‖Padic.log ((-(a : ℚ_[ℓ])) ^ k)‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) + 1‖ := by
  have ha1_pos : 0 < a + 1 := Nat.succ_pos a
  have hcast_add : (a : ℚ_[ℓ]) + 1 = ((a + 1 : ℕ) : ℚ_[ℓ]) := by push_cast; rfl
  have hx_sub : -(a : ℚ_[ℓ]) - 1 = -((a + 1 : ℕ) : ℚ_[ℓ]) := by push_cast; ring
  have hval_ge1 : 1 ≤ multiplicity ℓ (a + 1) := by
    have hfin : FiniteMultiplicity ℓ (a + 1) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, ha1_pos⟩
    exact hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hmod)
  have hnorm_sub_le : ‖-(a : ℚ_[ℓ]) - 1‖ ≤ (ℓ : ℝ)⁻¹ := by
    rw [hx_sub, norm_neg, PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] ha1_pos]
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.out.one_le
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.out.pos
    have hpow_ge : (ℓ : ℝ) ^ 1 ≤ (ℓ : ℝ) ^ multiplicity ℓ (a + 1) :=
      pow_le_pow_right₀ hℓ_ge1 hval_ge1
    rw [pow_one] at hpow_ge
    exact inv_anti₀ hℓ_pos hpow_ge
  have hrad : ‖-(a : ℚ_[ℓ]) - 1‖ < expRadius ℓ :=
    hnorm_sub_le.trans_lt (inv_p_lt_expRadius_of_two_lt ℓ hℓ2)
  have hrad_pow : ‖(-(a : ℚ_[ℓ])) ^ k - 1‖ < expRadius ℓ :=
    PadicComplex.LogTheory.close_pow (expRadius_lt_one ℓ).le hrad k
  have hneg_pow : (-(a : ℚ_[ℓ])) ^ k - 1 = -((a : ℚ_[ℓ]) ^ k + 1) := by
    rw [hk.neg_pow]
    ring
  have hnorm_x : ‖-(a : ℚ_[ℓ]) - 1‖ = ‖(a : ℚ_[ℓ]) + 1‖ := by
    rw [hx_sub, norm_neg, hcast_add]
  have hnorm_log_x : ‖Padic.log (-(a : ℚ_[ℓ]))‖ = ‖(a : ℚ_[ℓ]) + 1‖ := by
    rw [Padic.norm_log hrad, hnorm_x]
  have hnorm_log_xk : ‖Padic.log ((-(a : ℚ_[ℓ])) ^ k)‖ = ‖(a : ℚ_[ℓ]) ^ k + 1‖ := by
    rw [Padic.norm_log hrad_pow, hneg_pow, norm_neg]
  refine ⟨hnorm_log_xk.symm, ?_⟩
  rw [Padic.log_pow, norm_mul, hnorm_log_x]

/-- **Théorème LTE dual exact via `Padic.log`** : pour tout premier impair `ℓ ≥ 3`,
tout entier `a : ℕ` tel que `ℓ ∣ a + 1`, et tout `k : ℕ` impair (`0 < k`),
`multiplicity ℓ (a ^ k + 1) = multiplicity ℓ (a + 1) + multiplicity ℓ k`. -/
theorem lte_multiplicity_pow_add_one_via_padic_log {ℓ a k : ℕ} (hℓ : ℓ.Prime)
    (hℓ2 : 2 < ℓ) (hmod : ℓ ∣ a + 1) (hk : Odd k) :
    multiplicity ℓ (a ^ k + 1) = multiplicity ℓ (a + 1) + multiplicity ℓ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hk_pos : 0 < k := by rcases hk with ⟨m, rfl⟩; omega
  have hpair := padicNorm_log_pow_add_one_eq_add_one (ℓ := ℓ) (a := a) (k := k) hℓ2 hmod hk
  have heq : ‖(a : ℚ_[ℓ]) ^ k + 1‖ = ‖(k : ℚ_[ℓ])‖ * ‖(a : ℚ_[ℓ]) + 1‖ := hpair.1.trans hpair.2
  have ha1_pos : 0 < a + 1 := Nat.succ_pos a
  have hak1_pos : 0 < a ^ k + 1 := Nat.succ_pos _
  have hcast1 : (a : ℚ_[ℓ]) + 1 = ((a + 1 : ℕ) : ℚ_[ℓ]) := by push_cast; rfl
  have hcastk : (a : ℚ_[ℓ]) ^ k + 1 = ((a ^ k + 1 : ℕ) : ℚ_[ℓ]) := by push_cast; rfl
  rw [hcastk, hcast1,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] hak1_pos,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] hk_pos,
    PadicComplex.LogTheory.norm_natCast ℓ ℚ_[ℓ] ha1_pos,
    ← mul_inv, ← pow_add] at heq
  have hpow_eq : (ℓ : ℝ) ^ multiplicity ℓ (a ^ k + 1) =
      (ℓ : ℝ) ^ (multiplicity ℓ k + multiplicity ℓ (a + 1)) := inv_injective heq
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
  have hfinal := (pow_right_strictMono₀ hℓ_gt1).injective hpow_eq
  omega

/-- **Critères `Padic.log` LTE duaux sur les demi-équations du Verrou B** (`hResB_not3`, `hResB_alpha5`,
`hResB_alpha_ge17`) : pour `P : OddPerfectParams n`, `5 ≤ P.α`, `k := (P.α + 1) / 2` (impair),
`σ 1 (P.p ^ (k - 1)) = sA * x ^ 2` et `P.p ^ k + 1 = 2 * sB * y ^ 2` (`sA, sB` sans facteur carré) :
1. Pour tout premier impair `ℓ ∣ P.p - 1` : `¬ ℓ ∣ sB`, `¬ ℓ ∣ y`,
   `multiplicity ℓ k = multiplicity ℓ sA + 2 * multiplicity ℓ x`,
   `ℓ ∣ sA ↔ Odd (multiplicity ℓ k)` et `¬ ℓ ∣ k → ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x` ;
2. Pour tout premier impair `ℓ ∣ P.p + 1` : `¬ ℓ ∣ sA`, `¬ ℓ ∣ x`,
   `multiplicity ℓ (P.p + 1) + multiplicity ℓ k = multiplicity ℓ sB + 2 * multiplicity ℓ y`,
   et `ℓ ∣ sB ↔ Odd (multiplicity ℓ (P.p + 1) + multiplicity ℓ k)`. -/
theorem lock_b_half_equations_padic_log_criteria {n : ℕ} (P : OddPerfectParams n)
    (hα5 : 5 ≤ P.α) {sA sB x y : ℕ}
    (hsA_pos : 0 < sA) (hsB_pos : 0 < sB) (hx_pos : 0 < x) (hy_pos : 0 < y)
    (hsA_sf : Squarefree sA) (hsB_sf : Squarefree sB)
    (hA_fac : σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2)
    (hB_fac : P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2) :
    let k := (P.α + 1) / 2
    (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p - 1 →
      ¬ ℓ ∣ sB ∧ ¬ ℓ ∣ y ∧
      multiplicity ℓ k = multiplicity ℓ sA + 2 * multiplicity ℓ x ∧
      (ℓ ∣ sA ↔ Odd (multiplicity ℓ k)) ∧
      (¬ ℓ ∣ k → ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x)) ∧
    (∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ → ℓ ∣ P.p + 1 →
      ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x ∧
      multiplicity ℓ (P.p + 1) + multiplicity ℓ k = multiplicity ℓ sB + 2 * multiplicity ℓ y ∧
      (ℓ ∣ sB ↔ Odd (multiplicity ℓ (P.p + 1) + multiplicity ℓ k))) := by
  intro k
  have hk_odd : Odd k := by
    have hα4 := P.hα4
    exact ⟨P.α / 4, by omega⟩
  have hk_pos : 0 < k := by omega
  have hkm1_succ : k - 1 + 1 = k := by omega
  -- Helper : `ℓ ∣ s ↔ multiplicity ℓ s = 1` pour `Squarefree s`.
  have hsf_iff : ∀ {ℓ s : ℕ}, ℓ.Prime → 0 < s → Squarefree s →
      (ℓ ∣ s ↔ multiplicity ℓ s = 1) ∧ multiplicity ℓ s ≤ 1 := by
    intro ℓ s hℓ hs_pos hs_sf
    have hfin : FiniteMultiplicity ℓ s := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, hs_pos⟩
    have hle1 : multiplicity ℓ s ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ multiplicity ℓ s := by omega
      have hsq : ℓ ^ 2 ∣ s := hfin.pow_dvd_iff_le_multiplicity.mpr h2
      rw [sq] at hsq
      exact hℓ.not_isUnit (hs_sf ℓ hsq)
    refine ⟨⟨fun hd ↦ ?_, fun h1 ↦ ?_⟩, hle1⟩
    · have hge1 : 1 ≤ multiplicity ℓ s := hfin.pow_dvd_iff_le_multiplicity.mp (by simpa using hd)
      omega
    · simpa using hfin.pow_dvd_iff_le_multiplicity.mpr (le_of_eq h1.symm)
  refine ⟨?_, ?_⟩
  · -- Branche 1 : `ℓ ∣ P.p - 1`
    intro ℓ hℓ hℓ2 hmod
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hℓ_not_dvd_2 : ¬ ℓ ∣ 2 := fun hd ↦ by
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hℓ_not_dvd_pk1 : ¬ ℓ ∣ P.p ^ k + 1 := by
      intro hd
      have hp1 : P.p ≡ 1 [MOD ℓ] := (Nat.modEq_iff_dvd' P.hp_prime.one_le).mpr hmod |>.symm
      have hpk : P.p ^ k ≡ 1 [MOD ℓ] := by simpa only [one_pow] using hp1.pow k
      have hsum : P.p ^ k + 1 ≡ 2 [MOD ℓ] := hpk.add_right 1
      have h0 : P.p ^ k + 1 ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr hd
      have h20 : 2 ≡ 0 [MOD ℓ] := hsum.symm.trans h0
      exact hℓ_not_dvd_2 (Nat.modEq_zero_iff_dvd.mp h20)
    have hndvd_sB : ¬ ℓ ∣ sB := fun hd ↦ hℓ_not_dvd_pk1 (by
      rw [hB_fac]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) (y ^ 2))
    have hndvd_y : ¬ ℓ ∣ y := fun hd ↦ hℓ_not_dvd_pk1 (by
      rw [hB_fac]
      exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) (2 * sB))
    have hlte := lte_multiplicity_sigma_prime_pow_via_padic_log (α := k - 1) P.hp_prime hℓ hℓ2 hmod
    rw [hkm1_succ, hA_fac,
      Nat.multiplicity_mul hsA_pos.ne' (pow_ne_zero 2 hx_pos.ne'),
      sq, Nat.multiplicity_mul hx_pos.ne' hx_pos.ne', ← two_mul] at hlte
    obtain ⟨hsA_iff, hsA_le1⟩ := hsf_iff hℓ hsA_pos hsA_sf
    have hodd_iff : ℓ ∣ sA ↔ Odd (multiplicity ℓ k) := by
      rw [hsA_iff, ← hlte]
      constructor
      · intro h1; rw [h1]; exact ⟨multiplicity ℓ x, by ring⟩
      · rintro ⟨t, ht⟩; omega
    have hndvd_k : ¬ ℓ ∣ k → ¬ ℓ ∣ sA ∧ ¬ ℓ ∣ x := by
      intro hnk
      have h0 : multiplicity ℓ k = 0 := by
        by_contra hne
        have hfin : FiniteMultiplicity ℓ k := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, hk_pos⟩
        exact hnk (by simpa using hfin.pow_dvd_iff_le_multiplicity.mpr (by omega : 1 ≤ multiplicity ℓ k))
      rw [h0] at hlte
      have hsA0 : multiplicity ℓ sA = 0 := by omega
      have hx0 : multiplicity ℓ x = 0 := by omega
      have hfinx : FiniteMultiplicity ℓ x := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, hx_pos⟩
      refine ⟨fun hd ↦ by rw [hsA_iff] at hd; omega, fun hd ↦ ?_⟩
      have hge1 : 1 ≤ multiplicity ℓ x := hfinx.pow_dvd_iff_le_multiplicity.mp (by simpa using hd)
      omega
    exact ⟨hndvd_sB, hndvd_y, hlte.symm, hodd_iff, hndvd_k⟩
  · -- Branche 2 : `ℓ ∣ P.p + 1`
    intro ℓ hℓ hℓ2 hmod
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hℓ_not_dvd_2 : ¬ ℓ ∣ 2 := fun hd ↦ by
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hℓ_not_dvd_sig : ¬ ℓ ∣ σ 1 (P.p ^ (k - 1)) := by
      intro hd
      have h1 : 1 + (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k := by
        have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
        rwa [hkm1_succ] at h
      have hℓ_dvd_pk_sub1 : ℓ ∣ P.p ^ k - 1 := by
        have hsub : (P.p - 1) * σ 1 (P.p ^ (k - 1)) = P.p ^ k - 1 := by omega
        rw [← hsub]
        exact dvd_mul_of_dvd_right hd (P.p - 1)
      have hℓ_dvd_pk_add1 : ℓ ∣ P.p ^ k + 1 := by
        have hval := lte_multiplicity_pow_add_one_via_padic_log hℓ hℓ2 hmod hk_odd
        have hfin1 : FiniteMultiplicity ℓ (P.p + 1) :=
          Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, Nat.succ_pos P.p⟩
        have hge1 : 1 ≤ multiplicity ℓ (P.p + 1) :=
          hfin1.pow_dvd_iff_le_multiplicity.mp (by simpa using hmod)
        have hfink : FiniteMultiplicity ℓ (P.p ^ k + 1) :=
          Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, Nat.succ_pos _⟩
        have hge1' : 1 ≤ multiplicity ℓ (P.p ^ k + 1) := by omega
        simpa using hfink.pow_dvd_iff_le_multiplicity.mpr hge1'
      have hdiff : (P.p ^ k + 1) - (P.p ^ k - 1) = 2 := by
        have : 1 ≤ P.p ^ k := one_le_pow₀ P.hp_prime.one_le
        omega
      have h2 : ℓ ∣ 2 := by
        rw [← hdiff]
        exact Nat.dvd_sub hℓ_dvd_pk_add1 hℓ_dvd_pk_sub1
      exact hℓ_not_dvd_2 h2
    have hndvd_sA : ¬ ℓ ∣ sA := fun hd ↦ hℓ_not_dvd_sig (by
      rw [hA_fac]
      exact dvd_mul_of_dvd_left hd (x ^ 2))
    have hndvd_x : ¬ ℓ ∣ x := fun hd ↦ hℓ_not_dvd_sig (by
      rw [hA_fac]
      exact dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) sA)
    have hlte := lte_multiplicity_pow_add_one_via_padic_log hℓ hℓ2 hmod hk_odd
    have hval2 : multiplicity ℓ 2 = 0 := by
      by_contra hne
      have hfin2 : FiniteMultiplicity ℓ 2 := Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, by decide⟩
      exact hℓ_not_dvd_2 (by simpa using hfin2.pow_dvd_iff_le_multiplicity.mpr (by omega : 1 ≤ multiplicity ℓ 2))
    rw [hB_fac,
      Nat.multiplicity_mul (Nat.mul_pos (by decide) hsB_pos).ne' (pow_ne_zero 2 hy_pos.ne'),
      Nat.multiplicity_mul (by decide : (2 : ℕ) ≠ 0) hsB_pos.ne',
      hval2, zero_add, sq, Nat.multiplicity_mul hy_pos.ne' hy_pos.ne', ← two_mul] at hlte
    obtain ⟨hsB_iff, hsB_le1⟩ := hsf_iff hℓ hsB_pos hsB_sf
    have hodd_iff : ℓ ∣ sB ↔ Odd (multiplicity ℓ (P.p + 1) + multiplicity ℓ k) := by
      rw [hsB_iff, ← hlte]
      constructor
      · intro h1; rw [h1]; exact ⟨multiplicity ℓ y, by ring⟩
      · rintro ⟨t, ht⟩; omega
    exact ⟨hndvd_sA, hndvd_x, hlte.symm, hodd_iff⟩

end Strategy.Proofs
