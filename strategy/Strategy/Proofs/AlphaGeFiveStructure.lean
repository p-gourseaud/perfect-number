module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.IndexABC
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.NagellLjunggren
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Structure cyclotomique, bornes *abc* et finitude dans le régime `α ≥ 5` (Front D1 — Verrou B)

Démontre intégralement en Lean 4 (zéro `sorry`, zéro `axiom`) la structure arithmétique et
cyclotomique inconditionnelle de `P.s` lorsque `5 ≤ P.α`, puis les bornes effectives et théorèmes
de finitude sous `EffectiveABCConjectureStmt`, `ABCConjectureStmt` et `BakerExplicitABCStmt`, le
couplage avec `IndexABC`, et un filtre anti-*spoof* :

## Bloc 0 — Auxiliaires privés (`_ag5`)
- Auxiliaires arithmétiques/factorisation 100 % sur `ℕ`/`ℤ` (`m_pos_ag5`, `index_pos_ag5`,
  `hp5_ag5`, `prime_dvd_finset_prod_int_ag5`, `sigma_one_prime_pow_factor_half_ag5`,
  `add_one_dvd_pow_add_one_of_odd_ag5`, `radical_eq_self_of_squarefree_ag5`,
  `coprime_sq_mul_squarefree_factor_ag5`) et auxiliaires *abc* / Baker (`euler_triplet_refined_radical_ag5`,
  `baker_optimize_eps_mul_ag5`, `alpha_ge_five_abc_one_sixth_core_ag5`).

## Bloc 1 — Structure arithmétique et cyclotomique inconditionnelle (`ℕ`/`ℤ`, zéro `ℝ`)
1. `alpha_ge_five_s_arith_structure` ;
2. `s_primeFactors_cyclotomic_dichotomy` ;
3. `alpha_ge_five_s_half_factorization` ;
4. `alpha_ge_five_exists_odd_cyclotomic_factor_of_s`.

## Bloc 2 — Bornes *abc* affinées et finitude effective sous `EffectiveABC` / `ABC`
5. `alpha_ge_five_euler_abc_param_bound` ;
6. `alpha_ge_five_effective_abc_explicit_bounds` ;
7. `alpha_ge_five_effective_abc_log_alpha_bound` ;
8. `alpha_ge_five_bounded_s_euler_tuple_effective_finite` ;
9. `bounded_index_odd_perfect_effective_finite` & `bounded_index_odd_perfect_finite_of_abc`
   (tous `α`, par dichotomie `P.α = 1 ∨ 5 ≤ P.α`).

## Bloc 3 — `BakerExplicitABCStmt`, couplage `IndexABC` & filtre anti-*spoof*
- `@[expose] def eulerBakerOmega` ;
10. `pow_omega_le_pow_self_mul_radical` ;
11. `eulerBakerOmega_bounds` ;
12. `alpha_ge_five_baker_euler_abc_bounds` ;
13. `bounded_s_and_index_finite_of_baker_abc` ;
14. `alpha_ge_five_index_abc_excess_coupling` ;
15. `descartesSpoof_and_p_eq_three_alpha_ge_five_filter`.

> **Remarque de fidélité** : `EffectiveLinnikERHStmt` (qui fournit seulement l'existence d'un
> *petit* premier dans une progression arithmétique) ne borne pas *a priori* les facteurs
> cyclotomiques de `σ 1 (p ^ α)` et n'est donc pas injecté artificiellement dans ce module.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_ag5`, 100 % `ℕ`/`ℤ`) -/

private theorem m_pos_ag5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ag5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem hp5_ag5 {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have h2 := P.hp_prime.two_le
  have h4 := P.hp4
  omega

private theorem odd_of_dvd_odd_ag5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem factorization_le_one_of_squarefree_ag5 {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem factorization_eq_one_of_mem_primeFactors_squarefree_ag5 {s q : ℕ}
    (hs : Squarefree s) (hq : q ∈ s.primeFactors) : s.factorization q = 1 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hle1 : s.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs hq_prime
  have hne0 : s.factorization q ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hq
  omega

private theorem prime_dvd_finset_prod_int_ag5 {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    {q : ℕ} (hq : q.Prime) (hdvd : (q : ℤ) ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, (q : ℤ) ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Int.natCast_dvd_natCast.mp hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have hnat : q ∣ (f a * ∏ i ∈ s, f i).natAbs := Int.natCast_dvd.mp hdvd
    rw [Int.natAbs_mul] at hnat
    rcases hq.dvd_mul.mp hnat with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, Int.natCast_dvd.mpr h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih (Int.natCast_dvd.mpr h2)
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem sigma_one_prime_pow_factor_half_ag5 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
    rwa [hsub] at h
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
    rwa [hsub] at h
  have hpow : p ^ (2 * k) = p ^ k * p ^ k := by
    rw [two_mul, pow_add]
  have hsum : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k = p ^ (2 * k) + p ^ k := by
    calc
      1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k
        = (1 + (p - 1) * σ 1 (p ^ (k - 1))) * (p ^ k + 1) := by ring
      _ = p ^ k * (p ^ k + 1) := by rw [h2]
      _ = p ^ k * p ^ k + p ^ k := by ring
      _ = p ^ (2 * k) + p ^ k := by rw [← hpow]
  have hprod : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) = p ^ (2 * k) :=
    Nat.add_right_cancel hsum
  have hmul : (p - 1) * σ 1 (p ^ (2 * k - 1)) =
      (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) :=
    Nat.add_left_cancel (h1.trans hprod.symm)
  exact Nat.mul_left_cancel (by have := hp.two_le; omega) hmul

private theorem add_one_dvd_pow_add_one_of_odd_ag5 {p k : ℕ} (hk : Odd k) :
    p + 1 ∣ p ^ k + 1 := by
  by_cases hp0 : p = 0
  · subst hp0
    exact one_dvd _
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hsq : (p + 1) * (p - 1) + 1 = p ^ 2 := by
      have h1 : (p + 1) * (p - 1) + (p + 1) = p ^ 2 + p := by
        calc
          (p + 1) * (p - 1) + (p + 1) = (p + 1) * (p - 1 + 1) := by ring
          _ = (p + 1) * p := by rw [Nat.sub_add_cancel hp1]
          _ = p ^ 2 + p := by ring
      omega
    rcases hk with ⟨t, rfl⟩
    induction t with
    | zero =>
      rw [mul_zero, zero_add, pow_one]
    | succ t ih =>
      have hexp : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      have hdecomp :
          p ^ (2 * (t + 1) + 1) + 1 =
            (p + 1) * ((p - 1) * p ^ (2 * t + 1)) + (p ^ (2 * t + 1) + 1) := by
        calc
          p ^ (2 * (t + 1) + 1) + 1 = p ^ 2 * p ^ (2 * t + 1) + 1 := by rw [hexp, pow_add]
          _ = ((p + 1) * (p - 1) + 1) * p ^ (2 * t + 1) + 1 := by rw [← hsq]
          _ = (p + 1) * ((p - 1) * p ^ (2 * t + 1)) + (p ^ (2 * t + 1) + 1) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_right _ _) ih

private theorem radical_eq_self_of_squarefree_ag5 {s : ℕ} (hs : Squarefree s) :
    radical s = s := by
  unfold radical
  exact Nat.prod_primeFactors_of_squarefree hs

private theorem eq_of_squarefree_mul_sq_eq_ag5 {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs₂ hq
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

private theorem coprime_sq_mul_squarefree_factor_ag5 {A B s v : ℕ}
    (hcop : Nat.Coprime A B) (hA : 0 < A) (hB : 0 < B)
    (hs : Squarefree s) (hs_pos : 0 < s) (hv_pos : 0 < v)
    (hAB : A * B = s * v ^ 2) :
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      A = sA * x ^ 2 ∧ B = sB * y ^ 2 ∧
      s = sA * sB ∧ v = x * y := by
  obtain ⟨sA, x, hsA_pos, hx_pos, hx2sA_eq, hsA_sf⟩ := Nat.sq_mul_squarefree_of_pos hA
  obtain ⟨sB, y, hsB_pos, hy_pos, hy2sB_eq, hsB_sf⟩ := Nat.sq_mul_squarefree_of_pos hB
  have hA_eq : A = sA * x ^ 2 := by rw [← hx2sA_eq, mul_comm]
  have hB_eq : B = sB * y ^ 2 := by rw [← hy2sB_eq, mul_comm]
  have hsA_dvd_A : sA ∣ A := ⟨x ^ 2, hA_eq⟩
  have hsB_dvd_B : sB ∣ B := ⟨y ^ 2, hB_eq⟩
  have hx_dvd_A : x ∣ A := ⟨sA * x, by rw [hA_eq]; ring⟩
  have hy_dvd_B : y ∣ B := ⟨sB * y, by rw [hB_eq]; ring⟩
  have hcop_s : Nat.Coprime sA sB := (hcop.coprime_dvd_left hsA_dvd_A).coprime_dvd_right hsB_dvd_B
  have hcop_xy : Nat.Coprime x y := (hcop.coprime_dvd_left hx_dvd_A).coprime_dvd_right hy_dvd_B
  have hsAB_sf : Squarefree (sA * sB) := (Nat.squarefree_mul hcop_s).mpr ⟨hsA_sf, hsB_sf⟩
  have hprod_eq : (sA * sB) * (x * y) ^ 2 = s * v ^ 2 := by
    calc
      (sA * sB) * (x * y) ^ 2 = (sA * x ^ 2) * (sB * y ^ 2) := by ring
      _ = A * B := by rw [← hA_eq, ← hB_eq]
      _ = s * v ^ 2 := hAB
  have hs_eq : s = sA * sB :=
    (eq_of_squarefree_mul_sq_eq_ag5 hsAB_sf hs (Nat.mul_pos hx_pos hy_pos) hv_pos hprod_eq).symm
  have hv_sq : (x * y) ^ 2 = v ^ 2 := by
    rw [← hs_eq] at hprod_eq
    exact Nat.mul_left_cancel hs_pos hprod_eq
  have hv_eq : v = x * y := (Nat.pow_left_injective (by decide : 2 ≠ 0) hv_sq).symm
  exact ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, hcop_s, hcop_xy,
    hA_eq, hB_eq, hs_eq, hv_eq⟩

private theorem five_pow_odd_mod_eight_ag5 (t : ℕ) : 5 ^ (2 * t + 1) % 8 = 5 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hexp : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hexp, pow_add, Nat.mul_mod, ih]
    decide

/-! ### Bloc 1 — Structure arithmétique et cyclotomique inconditionnelle (`ℕ`/`ℤ`) -/

/-- **[Bloc 1 — Théorème 1]** Structure arithmétique complète de la partie sans facteur carré `P.s`
lorsque `5 ≤ P.α` : non-trivialité `3 ≤ P.s` (via Nagell–Ljunggren), divisibilités dans `P.m`,
`P.index` et leurs radicaux, `7 * P.s ≤ P.m` (via Brauer), majorations `8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α`,
`n < P.index * (P.p ^ P.α) ^ 2`, et parité impaire des valuations de tout `q ∈ P.s.primeFactors`
dans `σ 1 (P.p ^ P.α)` et `P.index`. -/
theorem alpha_ge_five_s_arith_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    P.s ≠ 1 ∧ Odd P.s ∧ Squarefree P.s ∧ 3 ≤ P.s ∧ 1 ≤ omega P.s ∧
    Nat.Coprime P.p P.s ∧ P.p ∉ P.s.primeFactors ∧
    P.s ∣ P.m ∧ P.s ∣ P.index ∧ P.s ∣ radical P.m ∧ P.s ∣ radical P.index ∧
    7 * P.s ≤ P.m ∧
    8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α ∧ P.s * P.v ^ 2 < P.p ^ P.α ∧ P.s < P.p ^ P.α ∧
    n < P.index * (P.p ^ P.α) ^ 2 ∧
    ∀ q ∈ P.s.primeFactors,
      q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ≠ P.p ∧ q ∈ P.m.primeFactors ∧ q ∈ P.index.primeFactors ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization q) ∧ Odd (P.index.factorization q) := by
  have hm_pos : 0 < P.m := m_pos_ag5 P
  have hd_pos : 0 < P.index := index_pos_ag5 P
  have hs_ne1 : P.s ≠ 1 := fun hs1 ↦ no_odd_perfect_alpha_ge_five_squarefree_one n P hα5 hs1
  have hs_dvd_m : P.s ∣ P.m := ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hs_dvd_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
  have hs_dvd_n : P.s ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hs_dvd_m (by decide)) _
  have hs_odd : Odd P.s := odd_of_dvd_odd_ag5 hodd hs_dvd_n
  have hs_ge3 : 3 ≤ P.s := by
    have := P.hs_pos
    have := Nat.odd_iff.mp hs_odd
    omega
  have hs_ω1 : 1 ≤ omega P.s := by
    unfold omega
    have hne : P.s.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  have hcop_ps : Nat.Coprime P.p P.s := P.hcop.coprime_dvd_right hs_dvd_m
  have hp_not_mem_s : P.p ∉ P.s.primeFactors := fun hmem ↦
    P.hp_prime.not_dvd_one
      (by rw [← hcop_ps.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hs_rad_eq : radical P.s = P.s := radical_eq_self_of_squarefree_ag5 P.hs_squarefree
  have hs_pf_sub_m : P.s.primeFactors ⊆ P.m.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_m, hm_pos.ne'⟩
  have hs_pf_sub_d : P.s.primeFactors ⊆ P.index.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_d, hd_pos.ne'⟩
  have hs_dvd_rad_m : P.s ∣ radical P.m := by
    rw [← hs_rad_eq]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs_pf_sub_m
  have hs_dvd_rad_d : P.s ∣ radical P.index := by
    rw [← hs_rad_eq]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs_pf_sub_d
  have h7s_le_m : 7 * P.s ≤ P.m := by
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    have hs_le_rad : P.s ≤ radical P.m := Nat.le_of_dvd hrad_m_pos hs_dvd_rad_m
    exact le_trans (Nat.mul_le_mul_left 7 hs_le_rad) (seven_mul_radical_m_le n hodd hperf P).1
  have h8sv2_lt : 8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α := by
    have hIp := (dris_abundancy_inequality n P).1
    rw [P.hsigma_p] at hIp
    calc
      8 * P.s * P.v ^ 2 = 4 * (2 * P.s * P.v ^ 2) := by ring
      _ < 5 * P.p ^ P.α := hIp
  have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by
    have h8' : 8 * (P.s * P.v ^ 2) < 5 * P.p ^ P.α := by
      rw [← mul_assoc]
      exact h8sv2_lt
    omega
  have hs_lt : P.s < P.p ^ P.α := by
    have hv2_ge1 : 1 ≤ P.v ^ 2 := pow_pos P.hv_pos 2
    have hle : P.s ≤ P.s * P.v ^ 2 := Nat.le_mul_of_pos_right P.s hv2_ge1
    exact lt_of_le_of_lt hle hsv2_lt
  have hn_lt : n < P.index * (P.p ^ P.α) ^ 2 := by
    have hn_factor : n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := by
      conv_lhs => rw [P.hn_eq]
      dsimp only [OddPerfectParams.index]
      ring
    have hdp_pos : 0 < P.index * P.p ^ P.α := Nat.mul_pos hd_pos (pow_pos P.hp_prime.pos P.α)
    calc
      n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := hn_factor
      _ < (P.index * P.p ^ P.α) * P.p ^ P.α := Nat.mul_lt_mul_of_pos_left hsv2_lt hdp_pos
      _ = P.index * (P.p ^ P.α) ^ 2 := by ring
  have hq_spec : ∀ q ∈ P.s.primeFactors,
      q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ≠ P.p ∧ q ∈ P.m.primeFactors ∧ q ∈ P.index.primeFactors ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization q) ∧ Odd (P.index.factorization q) := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_s : q ∣ P.s := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_dvd_odd_ag5 hs_odd hq_dvd_s
    have hq3 : 3 ≤ q := by
      have := hq_prime.two_le
      have := Nat.odd_iff.mp hq_odd
      omega
    have hq_ne_p : q ≠ P.p := fun heq ↦ hp_not_mem_s (heq ▸ hq)
    have hq_mem_m : q ∈ P.m.primeFactors := hs_pf_sub_m hq
    have hq_mem_d : q ∈ P.index.primeFactors := hs_pf_sub_d hq
    have hs_fact_q : P.s.factorization q = 1 :=
      factorization_eq_one_of_mem_primeFactors_squarefree_ag5 P.hs_squarefree hq
    have h2_fact_q : (2 : ℕ).factorization q = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hq2 ↦ ?_
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    have hσ_fact_q : (σ 1 (P.p ^ P.α)).factorization q = 2 * P.v.factorization q + 1 := by
      rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide) P.hs_pos.ne')
          (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_mul (by decide) P.hs_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul, h2_fact_q, hs_fact_q, zero_add]
      omega
    have hd_fact_q : P.index.factorization q = 2 * P.u.factorization q + 1 := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul, hs_fact_q]
      omega
    exact ⟨hq_prime, hq_odd, hq3, hq_ne_p, hq_mem_m, hq_mem_d,
      ⟨P.v.factorization q, hσ_fact_q⟩, ⟨P.u.factorization q, hd_fact_q⟩⟩
  exact ⟨hs_ne1, hs_odd, P.hs_squarefree, hs_ge3, hs_ω1, hcop_ps, hp_not_mem_s,
    hs_dvd_m, hs_dvd_d, hs_dvd_rad_m, hs_dvd_rad_d, h7s_le_m,
    h8sv2_lt, hsv2_lt, hs_lt, hn_lt, hq_spec⟩

/-- **[Bloc 1 — Théorème 2]** Dichotomie cyclotomique générale (valable pour tous `P.α`) sur les
facteurs premiers `q ∈ P.s.primeFactors` : soit `q ∣ P.p + 1` (branche `c = 2`), soit `q` divise
`Φ_c(P.p)` pour un diviseur `c ∣ P.α + 1` avec `3 ≤ c`, auquel cas `q` est soit primitif
(`q % c = 1`), soit l'unique premier intrinsèque maximal de `c` sans carré dans `Φ_c(P.p)`. -/
theorem s_primeFactors_cyclotomic_dichotomy
    (n : ℕ) (P : OddPerfectParams n) (q : ℕ) (hq : q ∈ P.s.primeFactors) :
    q ∣ P.p + 1 ∨
    ∃ c ∈ (P.α + 1).divisors, 3 ≤ c ∧
      (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
      (q % c = 1 ∨
        (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
          ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)))) := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_σ : q ∣ σ 1 (P.p ^ P.α) :=
    dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨2 * P.v ^ 2, by rw [P.hsigma_p]; ring⟩
  have hq_dvd_prod :
      (q : ℤ) ∣ ∏ c ∈ (P.α + 1).divisors.erase 1, (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) := by
    rw [← cyclotomic_sigma_factorization P.p P.α P.hp_prime]
    exact Int.natCast_dvd_natCast.mpr hq_dvd_σ
  obtain ⟨c, hc_mem, hq_dvd_phi⟩ :=
    prime_dvd_finset_prod_int_ag5 ((P.α + 1).divisors.erase 1)
      (fun c ↦ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)) hq_prime hq_dvd_prod
  rcases Finset.mem_erase.mp hc_mem with ⟨hc_ne1, hc_div⟩
  have hc_pos : 0 < c := Nat.pos_of_mem_divisors hc_div
  have hc_cases : c = 2 ∨ 3 ≤ c := by omega
  rcases hc_cases with rfl | hc3
  · left
    have hphi2 : (Polynomial.cyclotomic 2 ℤ).eval (P.p : ℤ) = ((P.p + 1 : ℕ) : ℤ) := by
      rw [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one]
    rw [hphi2] at hq_dvd_phi
    exact Int.natCast_dvd_natCast.mp hq_dvd_phi
  · right
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    exact ⟨c, hc_div, hc3, hq_dvd_phi,
      cyclotomic_prime_dvd_intrinsic_or_mod_eq_one P.hp_prime hp_odd hc3 hq_prime hq_dvd_phi⟩

/-- **[Bloc 1 — Théorème 3]** Factorisation coprime en deux moitiés de `P.s` et `P.v` lorsque
`5 ≤ P.α` : en posant `k = (P.α + 1) / 2` (impair `≥ 3`), `σ 1 (P.p ^ (k - 1)) = sA * x ^ 2`
et `P.p ^ k + 1 = 2 * sB * y ^ 2` avec `P.s = sA * sB`, `P.v = x * y`, `3 ≤ sA` (par le théorème
de Nagell–Ljunggren `no_sq_sigma_prime_pow_even_of_prime_ge_five`), `Nat.Coprime sA (P.p + 1)`,
`¬ (P.s ∣ P.p + 1)`, dichotomie cyclotomique impaire sur tout `q ∈ sA.primeFactors`, et
obstruction `P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s`. -/
theorem alpha_ge_five_s_half_factorization
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    Odd k ∧ 3 ≤ k ∧ 2 * k = P.α + 1 ∧
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧ Odd sA ∧ Odd sB ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧
      P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      3 ≤ sA ∧ 1 ≤ omega sA ∧ Nat.Coprime sA (P.p + 1) ∧ ¬ (P.s ∣ P.p + 1) ∧
      (∀ q ∈ sA.primeFactors,
        q ∈ P.s.primeFactors ∧ ¬ (q ∣ P.p + 1) ∧
        ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
          (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
          (q % c = 1 ∨
            (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
              ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ))))) ∧
      (P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s) := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk3 : 3 ≤ k := by omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hpk_mod4 : P.p ^ k % 4 = 1 := by
    rw [Nat.pow_mod, P.hp4, one_pow]
    decide
  set A : ℕ := σ 1 (P.p ^ (k - 1))
  set B : ℕ := (P.p ^ k + 1) / 2
  have h2B : 2 * B = P.p ^ k + 1 := by omega
  have hB_odd : Odd B := Nat.odd_iff.mpr (by omega)
  have hA_odd : Odd A := by
    have hkm1_not_odd : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hk_odd
      omega
    have hA_not_even : ¬ Even A := by
      dsimp only [A]
      rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd (k - 1)]
      exact hkm1_not_odd
    exact Nat.not_even_iff_odd.mp hA_not_even
  have hfac : σ 1 (P.p ^ P.α) = A * (P.p ^ k + 1) := by
    have hα_eq : P.α = 2 * k - 1 := by omega
    rw [hα_eq]
    exact sigma_one_prime_pow_factor_half_ag5 P.hp_prime (by omega)
  have hAB_eq : A * B = P.s * P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * (P.s * P.v ^ 2) := by
      calc
        2 * (A * B) = A * (2 * B) := by ring
        _ = A * (P.p ^ k + 1) := by rw [h2B]
        _ = σ 1 (P.p ^ P.α) := hfac.symm
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = 2 * (P.s * P.v ^ 2) := by ring
    omega
  have hAB_pos : 0 < A * B := by
    rw [hAB_eq]
    exact Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun hA0 ↦ by rw [hA0, zero_mul] at hAB_pos; omega
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by rw [hB0, mul_zero] at hAB_pos; omega
  have hcop_AB : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [← h2B]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * A = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rwa [hsub] at h
    have hq_lhs : q ∣ (P.p - 1) * A := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * A + 2 = P.p ^ k + 1 := by omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  obtain ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, hcop_s, hcop_xy,
      hA_fac, hB_fac, hs_eq, hv_eq⟩ :=
    coprime_sq_mul_squarefree_factor_ag5 hcop_AB hA_pos hB_pos P.hs_squarefree P.hs_pos P.hv_pos
      hAB_eq
  have hsA_odd : Odd sA := odd_of_dvd_odd_ag5 hA_odd ⟨x ^ 2, hA_fac⟩
  have hsB_odd : Odd sB := odd_of_dvd_odd_ag5 hB_odd ⟨y ^ 2, hB_fac⟩
  have hpk1_fac : P.p ^ k + 1 = 2 * sB * y ^ 2 := by
    calc
      P.p ^ k + 1 = 2 * B := h2B.symm
      _ = 2 * (sB * y ^ 2) := by rw [hB_fac]
      _ = 2 * sB * y ^ 2 := by ring
  have hsA_ne1 : sA ≠ 1 := by
    intro hsA1
    have hx2 : σ 1 (P.p ^ (k - 1)) = x ^ 2 := by
      change A = x ^ 2
      rw [hA_fac, hsA1, one_mul]
    exact no_sq_sigma_prime_pow_even_of_prime_ge_five P.hp_prime (hp5_ag5 P) hk_odd hk3 hx2
  have hsA_ge3 : 3 ≤ sA := by
    have := Nat.odd_iff.mp hsA_odd
    omega
  have hsA_ω1 : 1 ≤ omega sA := by
    unfold omega
    exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hcop_sA_p1 : Nat.Coprime sA (P.p + 1) := by
    have hcop_A2 : Nat.Coprime A 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2A ↦
        (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr h2A)).symm
    have hcop_A_2B : Nat.Coprime A (2 * B) := hcop_A2.mul_right hcop_AB
    have hp1_dvd_2B : P.p + 1 ∣ 2 * B := by
      rw [h2B]
      exact add_one_dvd_pow_add_one_of_odd_ag5 hk_odd
    exact (hcop_A_2B.coprime_dvd_right hp1_dvd_2B).coprime_dvd_left ⟨x ^ 2, hA_fac⟩
  have hs_not_dvd_p1 : ¬ (P.s ∣ P.p + 1) := by
    intro hs_dvd
    have hsA_dvd_p1 : sA ∣ P.p + 1 := dvd_trans ⟨sB, hs_eq⟩ hs_dvd
    have hsA_dvd_one : sA ∣ 1 := by
      rw [← hcop_sA_p1.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hsA_dvd_p1
    have := Nat.le_of_dvd (by decide : 0 < 1) hsA_dvd_one
    omega
  have hsA_pf_spec : ∀ q ∈ sA.primeFactors,
      q ∈ P.s.primeFactors ∧ ¬ (q ∣ P.p + 1) ∧
      ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
        (q % c = 1 ∨
          (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
            ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)))) := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sA : q ∣ sA := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_s : q ∈ P.s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sA ⟨sB, hs_eq⟩, P.hs_pos.ne'⟩
    have hq_ndvd_p1 : ¬ (q ∣ P.p + 1) := fun hqp1 ↦
      hq_prime.not_dvd_one
        (by rw [← hcop_sA_p1.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_sA hqp1)
    have hq_dvd_A : q ∣ σ 1 (P.p ^ (k - 1)) := dvd_trans hq_dvd_sA ⟨x ^ 2, hA_fac⟩
    have hsub_k : k - 1 + 1 = k := by omega
    have hq_dvd_prod :
        (q : ℤ) ∣ ∏ c ∈ k.divisors.erase 1, (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) := by
      rw [← hsub_k, ← cyclotomic_sigma_factorization P.p (k - 1) P.hp_prime]
      exact Int.natCast_dvd_natCast.mpr hq_dvd_A
    obtain ⟨c, hc_mem, hq_dvd_phi⟩ :=
      prime_dvd_finset_prod_int_ag5 (k.divisors.erase 1)
        (fun c ↦ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)) hq_prime hq_dvd_prod
    rcases Finset.mem_erase.mp hc_mem with ⟨hc_ne1, hc_div⟩
    have hc_dvd_k : c ∣ k := Nat.dvd_of_mem_divisors hc_div
    have hc_odd : Odd c := odd_of_dvd_odd_ag5 hk_odd hc_dvd_k
    have hc3 : 3 ≤ c := by
      have := Nat.odd_iff.mp hc_odd
      omega
    exact ⟨hq_mem_s, hq_ndvd_p1, c, hc_dvd_k, hc_odd, hc3, hq_dvd_phi,
      cyclotomic_prime_dvd_intrinsic_or_mod_eq_one P.hp_prime hp_odd hc3 hq_prime hq_dvd_phi⟩
  have hmod8_branch : P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s := by
    intro hp8
    rcases hk_odd with ⟨t, ht⟩
    have hpk_mod8 : P.p ^ k % 8 = 5 := by
      rw [Nat.pow_mod, hp8, ht]
      exact five_pow_odd_mod_eight_ag5 t
    have hB_mod4 : B % 4 = 3 := by omega
    have hy_odd : Odd y := odd_of_dvd_odd_ag5 hB_odd ⟨sB * y, by rw [hB_fac]; ring⟩
    have hy2_mod4 : y ^ 2 % 4 = 1 := by
      have hym2 := Nat.odd_iff.mp hy_odd
      have hcases : y % 4 = 1 ∨ y % 4 = 3 := by omega
      rw [sq, Nat.mul_mod]
      rcases hcases with h1 | h3
      · rw [h1]
      · rw [h3]
    have hsB_mod4 : sB % 4 = 3 := by
      have hmul_mod : (sB * y ^ 2) % 4 = 3 := by rwa [← hB_fac]
      rw [Nat.mul_mod, hy2_mod4, mul_one, Nat.mod_mod] at hmul_mod
      exact hmul_mod
    have hsB_ge3 : 3 ≤ sB := by omega
    have hsB_ω1 : 1 ≤ omega sB := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hdisj : Disjoint sA.primeFactors sB.primeFactors := by
      refine Finset.disjoint_left.mpr fun q hqA hqB ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqA
      exact hq_prime.not_dvd_one
        (by
          rw [← hcop_s.gcd_eq_one]
          exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqA) (Nat.dvd_of_mem_primeFactors hqB))
    have hω_s : 2 ≤ omega P.s := by
      unfold omega at hsA_ω1 hsB_ω1 ⊢
      rw [hs_eq, Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint hdisj]
      omega
    have hs_ge15 : 15 ≤ P.s := by
      rw [hs_eq]
      by_cases hsA3 : sA = 3
      · have hsB_ne3 : sB ≠ 3 := fun hsB3 ↦ by
          rw [hsA3, hsB3] at hcop_s
          exact absurd hcop_s (by decide)
        have hsB_ge5 : 5 ≤ sB := by omega
        calc
          15 = 3 * 5 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul (by omega) hsB_ge5
      · have hsA_ge5 : 5 ≤ sA := by
          have := Nat.odd_iff.mp hsA_odd
          omega
        calc
          15 = 5 * 3 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul hsA_ge5 hsB_ge3
    exact ⟨hsB_ge3, hsB_mod4, hω_s, hs_ge15⟩
  exact ⟨hk_odd, hk3, hk_eq, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hsA_sf, hsB_sf, hsA_odd, hsB_odd, hcop_s, hcop_xy, hs_eq, hv_eq,
    hA_fac, hpk1_fac, hsA_ge3, hsA_ω1, hcop_sA_p1, hs_not_dvd_p1, hsA_pf_spec, hmod8_branch⟩

/-- **[Bloc 1 — Théorème 4]** Existence inconditionnelle, pour tout nombre parfait impair avec
`5 ≤ P.α`, d'un facteur premier `q ∈ P.s.primeFactors` étranger à `P.p + 1` divisant un facteur
cyclotomique impair `Φ_c(P.p)` (`c ∣ (P.α + 1) / 2`, `Odd c`, `3 ≤ c`, avec `q % c = 1 ∨ q ∣ c`). -/
theorem alpha_ge_five_exists_odd_cyclotomic_factor_of_s
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ∃ q ∈ P.s.primeFactors, ¬ (q ∣ P.p + 1) ∧
      ∃ c : ℕ, c ∣ (P.α + 1) / 2 ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
        (q % c = 1 ∨ q ∣ c) := by
  obtain ⟨_, _, _, sA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hsA_ge3, _, _, _, hsA_pf, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  obtain ⟨q, hq_sA⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < sA)
  obtain ⟨hq_s, hq_ndvd, c, hc_dvd, hc_odd, hc3, hq_phi, hmod⟩ := hsA_pf q hq_sA
  refine ⟨q, hq_s, hq_ndvd, c, hc_dvd, hc_odd, hc3, hq_phi, ?_⟩
  rcases hmod with h1 | ⟨hq_c, _, _⟩
  · exact Or.inl h1
  · exact Or.inr hq_c

/-! ### Auxiliaires privés complémentaires (`_ag5`, Blocs 2–3) -/

private theorem euler_triplet_refined_radical_ag5 {n : ℕ} (P : OddPerfectParams n) :
    radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) ≤ P.p * (P.p - 1) * P.s * P.v ∧
    2 * (P.p * (P.p - 1) * P.s * P.v) ^ 2 < P.p ^ (P.α + 4) * P.s := by
  have hp5 : 5 ≤ P.p := hp5_ag5 P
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
  have hsq_lt : 2 * (P.p * (P.p - 1) * P.s * P.v) ^ 2 < P.p ^ (P.α + 4) * P.s := by
    have heq := (euler_abc_equation n P).1
    have h2_lt : 2 * (P.p - 1) * P.s * P.v ^ 2 < P.p ^ (P.α + 1) := by omega
    have hfac_pos : 0 < P.p ^ 2 * (P.p - 1) * P.s :=
      Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos 2) hp1_pos) P.hs_pos
    have hp_sub_le : P.p - 1 ≤ P.p := Nat.sub_le P.p 1
    have hpow4 : P.p ^ 2 * P.p * P.p ^ (P.α + 1) = P.p ^ (P.α + 4) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    calc
      2 * (P.p * (P.p - 1) * P.s * P.v) ^ 2
        = (P.p ^ 2 * (P.p - 1) * P.s) * (2 * (P.p - 1) * P.s * P.v ^ 2) := by ring
      _ < (P.p ^ 2 * (P.p - 1) * P.s) * P.p ^ (P.α + 1) :=
          Nat.mul_lt_mul_of_pos_left h2_lt hfac_pos
      _ ≤ (P.p ^ 2 * P.p * P.s) * P.p ^ (P.α + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right P.s (Nat.mul_le_mul_left _ hp_sub_le))
      _ = (P.p ^ 2 * P.p * P.p ^ (P.α + 1)) * P.s := by ring
      _ = P.p ^ (P.α + 4) * P.s := by rw [hpow4]
  exact ⟨hrad_le, hsq_lt⟩

private theorem baker_optimize_eps_mul_ag5 {C A L B : ℝ} {w : ℕ} (hw : 1 ≤ w) (hB : 1 < B)
    (hbound : ∀ ε : ℝ, 0 < ε → L < C * ε ^ (-(w : ℤ)) * A * B ^ ε) :
    L < C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  set ε : ℝ := (w : ℝ) / Real.log B
  have hε_pos : 0 < ε := div_pos hw_pos hlog_pos
  have hstep : L < C * ε ^ (-(w : ℤ)) * A * B ^ ε := hbound ε hε_pos
  have hB_pow : B ^ ε = (Real.exp 1) ^ w := by
    rw [Real.rpow_def_of_pos hB_pos]
    have hmul : Real.log B * ε = (w : ℝ) * 1 := by
      dsimp only [ε]
      rw [mul_div_cancel₀ _ hlog_pos.ne', mul_one]
    rw [hmul, ← Real.exp_natCast_mul]
  have hε_pow : ε ^ (-(w : ℤ)) = (Real.log B / (w : ℝ)) ^ w := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    dsimp only [ε]
    exact inv_div (w : ℝ) (Real.log B)
  have hrhs : C * (Real.log B / (w : ℝ)) ^ w * A * (Real.exp 1) ^ w =
      C * (Real.exp 1 * Real.log B / (w : ℝ)) ^ w * A := by
    have hmp : (Real.exp 1 * Real.log B / (w : ℝ)) ^ w =
        (Real.exp 1) ^ w * (Real.log B / (w : ℝ)) ^ w := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hmp]
    ring
  rw [hB_pow, hε_pow, hrhs] at hstep
  exact hstep

private theorem sv2_lt_euler_pow_ag5 {n : ℕ} (P : OddPerfectParams n) :
    P.s * P.v ^ 2 < P.p ^ P.α ∧ n < P.index * (P.p ^ P.α) ^ 2 := by
  have h8sv2 : 8 * (P.s * P.v ^ 2) < 5 * P.p ^ P.α := by
    have hIp := (dris_abundancy_inequality n P).1
    rw [P.hsigma_p] at hIp
    calc
      8 * (P.s * P.v ^ 2) = 4 * (2 * P.s * P.v ^ 2) := by ring
      _ < 5 * P.p ^ P.α := hIp
  have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by omega
  have hn_lt : n < P.index * (P.p ^ P.α) ^ 2 := by
    have hn_factor : n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := by
      conv_lhs => rw [P.hn_eq]
      dsimp only [OddPerfectParams.index]
      ring
    have hdp_pos : 0 < P.index * P.p ^ P.α :=
      Nat.mul_pos (index_pos_ag5 P) (pow_pos P.hp_prime.pos P.α)
    calc
      n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := hn_factor
      _ < (P.index * P.p ^ P.α) * P.p ^ P.α := Nat.mul_lt_mul_of_pos_left hsv2_lt hdp_pos
      _ = P.index * (P.p ^ P.α) ^ 2 := by ring
  exact ⟨hsv2_lt, hn_lt⟩

private theorem alpha_ge_five_abc_one_sixth_core_ag5 (K₀ : ℝ) (hK₀ : 0 < K₀)
    (hABC16 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K₀ * (radical (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ)))
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    128 * (P.p : ℝ) ^ (5 * P.α - 16) < K₀ ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 * (P.p : ℝ) ^ 9 < K₀ ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 * (5 : ℝ) ^ (5 * P.α - 16) < K₀ ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < K₀ ^ 60 * (P.s : ℝ) ^ 35 ∧
    128 ^ 5 * (P.v : ℝ) ^ 18 < K₀ ^ 60 * (P.s : ℝ) ^ 26 ∧
    128 ^ 10 * (n : ℝ) ^ 9 < K₀ ^ 120 * (P.index : ℝ) ^ 9 * (P.s : ℝ) ^ 70 ∧
    128 ^ 10 * (n : ℝ) ^ 9 < K₀ ^ 120 * (P.index : ℝ) ^ 79 := by
  have hp5 : 5 ≤ P.p := hp5_ag5 P
  have hb_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos) (pow_pos P.hv_pos 2)
  obtain ⟨heq, hcop⟩ := euler_abc_equation n P
  have habc := hABC16 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq hcop
  set R : ℕ := P.p * (P.p - 1) * P.s * P.v
  obtain ⟨hrad_le, hsq_lt_nat⟩ := euler_triplet_refined_radical_ag5 P
  have h1 : (P.p : ℝ) ^ (P.α + 1) < K₀ * (R : ℝ) ^ ((7 : ℝ) / 6) := by
    have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
    rw [h76, Nat.cast_pow] at habc
    have hrpow : (radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) : ℝ) ^ ((7 : ℝ) / 6) ≤
        (R : ℝ) ^ ((7 : ℝ) / 6) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by norm_num)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK₀.le)
  have hpow12 : (P.p : ℝ) ^ (12 * P.α + 12) < K₀ ^ 12 * ((R : ℝ) ^ 2) ^ 7 := by
    have h12 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 12 ≠ 0)
    have hL : ((P.p : ℝ) ^ (P.α + 1)) ^ 12 = (P.p : ℝ) ^ (12 * P.α + 12) := by
      rw [← pow_mul]
      congr 1
      omega
    have hR : ((R : ℝ) ^ ((7 : ℝ) / 6)) ^ (12 : ℕ) = ((R : ℝ) ^ 2) ^ 7 := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ ((7 : ℝ) / 6)) 12, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have h14 : (7 : ℝ) / 6 * (12 : ℕ) = (14 : ℕ) := by norm_num
      rw [h14, Real.rpow_natCast, ← pow_mul]
    rw [hL, mul_pow, hR] at h12
    exact h12
  have h2R2_lt : (2 : ℝ) * (R : ℝ) ^ 2 < (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ) := by
    have hcast : ((2 * R ^ 2 : ℕ) : ℝ) < ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) := by
      exact_mod_cast hsq_lt_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have h128R14_lt : 128 * ((R : ℝ) ^ 2) ^ 7 < (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7 := by
    have h7 := pow_lt_pow_left₀ h2R2_lt (by positivity) (by decide : 7 ≠ 0)
    have hL : ((2 : ℝ) * (R : ℝ) ^ 2) ^ 7 = 128 * ((R : ℝ) ^ 2) ^ 7 := by
      rw [mul_pow]
      norm_num
    have hR : ((P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ)) ^ 7 =
        (P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7 := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    rwa [hL, hR] at h7
  have hmain : 128 * (P.p : ℝ) ^ (5 * P.α - 16) < K₀ ^ 12 * (P.s : ℝ) ^ 7 := by
    have hcomb :
        (128 * (P.p : ℝ) ^ (5 * P.α - 16)) * (P.p : ℝ) ^ (7 * P.α + 28) <
          (K₀ ^ 12 * (P.s : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * P.α + 28) := by
      have hsplit : (P.p : ℝ) ^ (12 * P.α + 12) =
          (P.p : ℝ) ^ (5 * P.α - 16) * (P.p : ℝ) ^ (7 * P.α + 28) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (128 * (P.p : ℝ) ^ (5 * P.α - 16)) * (P.p : ℝ) ^ (7 * P.α + 28)
          = 128 * (P.p : ℝ) ^ (12 * P.α + 12) := by rw [hsplit]; ring
        _ < 128 * (K₀ ^ 12 * ((R : ℝ) ^ 2) ^ 7) :=
            mul_lt_mul_of_pos_left hpow12 (by norm_num)
        _ = K₀ ^ 12 * (128 * ((R : ℝ) ^ 2) ^ 7) := by ring
        _ < K₀ ^ 12 * ((P.p : ℝ) ^ (7 * P.α + 28) * (P.s : ℝ) ^ 7) :=
            mul_lt_mul_of_pos_left h128R14_lt (pow_pos hK₀ 12)
        _ = (K₀ ^ 12 * (P.s : ℝ) ^ 7) * (P.p : ℝ) ^ (7 * P.α + 28) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have hp9 : 128 * (P.p : ℝ) ^ 9 < K₀ ^ 12 * (P.s : ℝ) ^ 7 := by
    have hle : (P.p : ℝ) ^ 9 ≤ (P.p : ℝ) ^ (5 * P.α - 16) :=
      pow_le_pow_right₀ hp1 (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by norm_num)) hmain
  have h5_pow : 128 * (5 : ℝ) ^ (5 * P.α - 16) < K₀ ^ 12 * (P.s : ℝ) ^ 7 := by
    have h5le : (5 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast hp5
    have hle : (5 : ℝ) ^ (5 * P.α - 16) ≤ (P.p : ℝ) ^ (5 * P.α - 16) :=
      pow_le_pow_left₀ (by norm_num) h5le _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by norm_num)) hmain
  have hpα9 : 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < K₀ ^ 60 * (P.s : ℝ) ^ 35 := by
    have h5 := pow_lt_pow_left₀ hmain (by positivity) (by decide : 5 ≠ 0)
    have hL : (128 * (P.p : ℝ) ^ (5 * P.α - 16)) ^ 5 =
        128 ^ 5 * (P.p : ℝ) ^ (5 * (5 * P.α - 16)) := by
      rw [mul_pow, ← pow_mul, mul_comm (5 * P.α - 16) 5]
    have hR : (K₀ ^ 12 * (P.s : ℝ) ^ 7) ^ 5 = K₀ ^ 60 * (P.s : ℝ) ^ 35 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hL, hR] at h5
    have hpow_le : ((P.p ^ P.α : ℕ) : ℝ) ^ 9 ≤ (P.p : ℝ) ^ (5 * (5 * P.α - 16)) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hp1 (by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow_le (by positivity)) h5
  obtain ⟨hsv2_lt, hn_lt⟩ := sv2_lt_euler_pow_ag5 P
  have hv18 : 128 ^ 5 * (P.v : ℝ) ^ 18 < K₀ ^ 60 * (P.s : ℝ) ^ 26 := by
    have hsv2_r : (P.s : ℝ) * (P.v : ℝ) ^ 2 < ((P.p ^ P.α : ℕ) : ℝ) := by
      have hcast : ((P.s * P.v ^ 2 : ℕ) : ℝ) < ((P.p ^ P.α : ℕ) : ℝ) := by
        exact_mod_cast hsv2_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have h9 := pow_lt_pow_left₀ hsv2_r (by positivity) (by decide : 9 ≠ 0)
    have hL9 : ((P.s : ℝ) * (P.v : ℝ) ^ 2) ^ 9 = (P.s : ℝ) ^ 9 * (P.v : ℝ) ^ 18 := by
      rw [mul_pow, ← pow_mul]
    rw [hL9] at h9
    have hcomb :
        (128 ^ 5 * (P.v : ℝ) ^ 18) * (P.s : ℝ) ^ 9 <
          (K₀ ^ 60 * (P.s : ℝ) ^ 26) * (P.s : ℝ) ^ 9 := by
      calc
        (128 ^ 5 * (P.v : ℝ) ^ 18) * (P.s : ℝ) ^ 9
          = 128 ^ 5 * ((P.s : ℝ) ^ 9 * (P.v : ℝ) ^ 18) := by ring
        _ < 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
            mul_lt_mul_of_pos_left h9 (by positivity)
        _ < K₀ ^ 60 * (P.s : ℝ) ^ 35 := hpα9
        _ = (K₀ ^ 60 * (P.s : ℝ) ^ 26) * (P.s : ℝ) ^ 9 := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hn9_s : 128 ^ 10 * (n : ℝ) ^ 9 < K₀ ^ 120 * (P.index : ℝ) ^ 9 * (P.s : ℝ) ^ 70 := by
    have hn_r : (n : ℝ) < (P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2 := by
      have hcast : (n : ℝ) < ((P.index * (P.p ^ P.α) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hn9 := pow_lt_pow_left₀ hn_r (Nat.cast_nonneg n) (by decide : 9 ≠ 0)
    have hsq := pow_lt_pow_left₀ hpα9 (by positivity) (by decide : 2 ≠ 0)
    have hd9_pos : (0 : ℝ) < (P.index : ℝ) ^ 9 :=
      pow_pos (Nat.cast_pos.mpr (index_pos_ag5 P)) 9
    calc
      128 ^ 10 * (n : ℝ) ^ 9
        < 128 ^ 10 * ((P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2) ^ 9 :=
          mul_lt_mul_of_pos_left hn9 (by positivity)
      _ = (P.index : ℝ) ^ 9 * (128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9) ^ 2 := by ring
      _ < (P.index : ℝ) ^ 9 * (K₀ ^ 60 * (P.s : ℝ) ^ 35) ^ 2 :=
          mul_lt_mul_of_pos_left hsq hd9_pos
      _ = K₀ ^ 120 * (P.index : ℝ) ^ 9 * (P.s : ℝ) ^ 70 := by ring
  have hn9_d : 128 ^ 10 * (n : ℝ) ^ 9 < K₀ ^ 120 * (P.index : ℝ) ^ 79 := by
    have hs_le_d : (P.s : ℝ) ≤ (P.index : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (index_pos_ag5 P) ⟨P.u ^ 2, rfl⟩
    have hs70_le : (P.s : ℝ) ^ 70 ≤ (P.index : ℝ) ^ 70 :=
      pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_d 70
    calc
      128 ^ 10 * (n : ℝ) ^ 9
        < K₀ ^ 120 * (P.index : ℝ) ^ 9 * (P.s : ℝ) ^ 70 := hn9_s
      _ ≤ K₀ ^ 120 * (P.index : ℝ) ^ 9 * (P.index : ℝ) ^ 70 :=
          mul_le_mul_of_nonneg_left hs70_le (by positivity)
      _ = K₀ ^ 120 * (P.index : ℝ) ^ 79 := by ring
  exact ⟨hmain, hp9, h5_pow, hpα9, hv18, hn9_s, hn9_d⟩

private theorem euler_tuple_finite_of_pow_bound_ag5 (S : ℕ) (B : ℕ)
    (hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.s ≤ S → P.p ^ P.α < B) :
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ (n : ℕ), Odd n ∧ Nat.Perfect n ∧
        ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ P.s ≤ S ∧ t = (P.p, P.α, P.s, P.v)}.Finite := by
  refine ((Finset.range B ×ˢ Finset.range B ×ˢ Finset.range (S + 1) ×ˢ Finset.range B :
      Finset (ℕ × ℕ × ℕ × ℕ)).finite_toSet).subset ?_
  rintro t ⟨n, hodd, hperf, P, hα5, hs_le, rfl⟩
  have hpα_lt : P.p ^ P.α < B := hbound n hodd hperf P hα5 hs_le
  have hp_lt : P.p < B := by
    have hp_le : P.p ≤ P.p ^ P.α := by
      calc
        P.p = P.p ^ 1 := (pow_one P.p).symm
        _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos (by omega)
    exact lt_of_le_of_lt hp_le hpα_lt
  have hα_lt : P.α < B := lt_trans (Nat.lt_pow_self P.hp_prime.one_lt) hpα_lt
  have hv_lt : P.v < B := by
    have hv_le_v2 : P.v ≤ P.v ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right P.v P.hv_pos
    have hv_le_sv2 : P.v ≤ P.s * P.v ^ 2 :=
      le_trans hv_le_v2 (Nat.le_mul_of_pos_left (P.v ^ 2) P.hs_pos)
    exact lt_trans (lt_of_le_of_lt hv_le_sv2 (sv2_lt_euler_pow_ag5 P).1) hpα_lt
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
  dsimp only
  exact ⟨hp_lt, hα_lt, by omega, hv_lt⟩

private theorem bounded_index_odd_perfect_finite_of_abc_core_ag5 (K₀ : ℝ) (hK₀ : 0 < K₀)
    (hABC16 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K₀ * (radical (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ)))
    (D : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index ≤ D}.Finite := by
  set M : ℝ := K₀ ^ 120 * ((max D 1 : ℕ) : ℝ) ^ 79 + ((2 * D ^ 3 : ℕ) : ℝ)
  obtain ⟨B, hB⟩ := exists_nat_gt M
  refine (Set.finite_lt_nat B).subset ?_
  rintro n ⟨hodd, hperf, P, hd_le⟩
  have hcases : P.α = 1 ∨ 5 ≤ P.α := by
    have := P.hα4
    omega
  rcases hcases with hα1 | hα5
  · have hn_lt_2d3 : n < 2 * P.index ^ 3 :=
      (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).2
    have h2d3_le : 2 * P.index ^ 3 ≤ 2 * D ^ 3 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 3)
    have hn_lt_r : (n : ℝ) < ((2 * D ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hn_lt_2d3 h2d3_le
    have hM_ge : ((2 * D ^ 3 : ℕ) : ℝ) ≤ M := by
      dsimp only [M]
      have hnonneg : (0 : ℝ) ≤ K₀ ^ 120 * ((max D 1 : ℕ) : ℝ) ^ 79 := by positivity
      linarith
    exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hn_lt_r hM_ge) hB)
  · have hn9_d := (alpha_ge_five_abc_one_sixth_core_ag5 K₀ hK₀ hABC16 n P hα5).2.2.2.2.2.2
    have hn_le_pow : n ≤ n ^ 9 := by
      calc
        n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 9 := Nat.pow_le_pow_right hperf.2 (by decide)
    have hn_le_lhs : (n : ℝ) ≤ 128 ^ 10 * (n : ℝ) ^ 9 := by
      have hn_r : (n : ℝ) ≤ (n : ℝ) ^ 9 := by exact_mod_cast hn_le_pow
      have h128 : (1 : ℝ) ≤ 128 ^ 10 := by norm_num
      calc
        (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
        _ ≤ 128 ^ 10 * (n : ℝ) ^ 9 := mul_le_mul h128 hn_r (Nat.cast_nonneg n) (by positivity)
    have hd_le_max : (P.index : ℝ) ≤ ((max D 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hd_le (le_max_left D 1)
    have hrhs_le : K₀ ^ 120 * (P.index : ℝ) ^ 79 ≤ M := by
      dsimp only [M]
      have hpow : (P.index : ℝ) ^ 79 ≤ ((max D 1 : ℕ) : ℝ) ^ 79 :=
        pow_le_pow_left₀ (Nat.cast_nonneg P.index) hd_le_max 79
      have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hK₀.le 120)
      have h2D : (0 : ℝ) ≤ ((2 * D ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hn_le_lhs (lt_of_lt_of_le hn9_d hrhs_le)) hB)

/-! ### Bloc 2 — Bornes *abc* affinées & finitude effective sous `EffectiveABC` / `ABC` -/

/-- **[Bloc 2 — Théorème 5]** Borne *abc* paramétrée en `ε > 0` sur l'équation d'Euler affinée
(exploitant `2 ∣ P.p - 1` pour gagner un facteur `2 ^ (1 + ε)` dans `radical`) et élimination de
`P.v` pour `0 < ε < 1 / 3`. -/
theorem alpha_ge_five_euler_abc_param_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α)
    (ε : ℝ) (hε : 0 < ε) :
    (2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 * P.α + 2) <
      (K ε) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) ∧
    (ε < 1 / 3 →
      (P.p : ℝ) ^ ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) < (K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε) ∧
      (P.p : ℝ) ^ (((3 - 9 * ε) / 5) * (P.α : ℝ)) < (K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε)) := by
  obtain ⟨hK_pos, hABC_ineq⟩ := hABC ε hε
  have hp5 : 5 ≤ P.p := hp5_ag5 P
  have hb_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos) (pow_pos P.hv_pos 2)
  obtain ⟨heq, hcop⟩ := euler_abc_equation n P
  have habc := hABC_ineq 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq hcop
  set R : ℕ := P.p * (P.p - 1) * P.s * P.v
  obtain ⟨hrad_le, hsq_lt_nat⟩ := euler_triplet_refined_radical_ag5 P
  have h1 : (P.p : ℝ) ^ (P.α + 1) < K ε * (R : ℝ) ^ (1 + ε) := by
    rw [Nat.cast_pow] at habc
    have hrpow :
        (radical (1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1)) : ℝ) ^ (1 + ε) ≤
          (R : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) (by linarith)
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_left hrpow hK_pos.le)
  have hsq : (P.p : ℝ) ^ (2 * P.α + 2) < (K ε) ^ 2 * ((R : ℝ) ^ 2) ^ (1 + ε) := by
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 2 ≠ 0)
    have hL : ((P.p : ℝ) ^ (P.α + 1)) ^ 2 = (P.p : ℝ) ^ (2 * P.α + 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hR : ((R : ℝ) ^ (1 + ε)) ^ (2 : ℕ) = ((R : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (Nat.cast_nonneg R),
        ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg R), mul_comm (1 + ε)]
    rw [hL, mul_pow, hR] at h2
    exact h2
  have h2R2_lt : (2 : ℝ) * (R : ℝ) ^ 2 < (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ) := by
    have hcast : ((2 * R ^ 2 : ℕ) : ℝ) < ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) := by
      exact_mod_cast hsq_lt_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hparam :
      (2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 * P.α + 2) <
        (K ε) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) := by
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_lt_mul_of_pos_left hsq h2_pos
    have hR_split :
        (2 : ℝ) ^ (1 + ε) * ((K ε) ^ 2 * ((R : ℝ) ^ 2) ^ (1 + ε)) =
          (K ε) ^ 2 * ((2 : ℝ) * (R : ℝ) ^ 2) ^ (1 + ε) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _)]
      ring
    have hrpow_lt :
        ((2 : ℝ) * (R : ℝ) ^ 2) ^ (1 + ε) <
          (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) := by
      have hlt := Real.rpow_lt_rpow (by positivity) h2R2_lt (by linarith : (0 : ℝ) < 1 + ε)
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg P.s),
        ← Real.rpow_natCast (P.p : ℝ) (P.α + 4), ← Real.rpow_mul (Nat.cast_nonneg P.p)] at hlt
      exact hlt
    calc
      (2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 * P.α + 2)
        < (2 : ℝ) ^ (1 + ε) * ((K ε) ^ 2 * ((R : ℝ) ^ 2) ^ (1 + ε)) := hmul
      _ = (K ε) ^ 2 * ((2 : ℝ) * (R : ℝ) ^ 2) ^ (1 + ε) := hR_split
      _ < (K ε) ^ 2 * ((P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε)) :=
          mul_lt_mul_of_pos_left hrpow_lt (pow_pos hK_pos 2)
      _ = (K ε) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) := by
          ring
  refine ⟨hparam, fun _ ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
  have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hdrop2 :
      (P.p : ℝ) ^ (2 * P.α + 2) <
        (K ε) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) := by
    have hle : (P.p : ℝ) ^ (2 * P.α + 2) ≤ (2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 * P.α + 2) := by
      calc
        (P.p : ℝ) ^ (2 * P.α + 2) = 1 * (P.p : ℝ) ^ (2 * P.α + 2) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 * P.α + 2) :=
            mul_le_mul_of_nonneg_right h1_le_2 (by positivity)
    exact lt_of_le_of_lt hle hparam
  have hexp_eq :
      ((2 * P.α + 2 : ℕ) : ℝ) =
        ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) + ((P.α + 4 : ℕ) : ℝ) * (1 + ε) := by
    push_cast
    ring
  have hsplit :
      (P.p : ℝ) ^ (2 * P.α + 2) =
        (P.p : ℝ) ^ ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) *
          (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) := by
    rw [← Real.rpow_natCast (P.p : ℝ) (2 * P.α + 2), hexp_eq, Real.rpow_add hp_pos]
  have hbound1 :
      (P.p : ℝ) ^ ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) < (K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε) := by
    have hmul :
        (P.p : ℝ) ^ ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) *
            (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) <
          ((K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε)) *
            (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) := by
      calc
        (P.p : ℝ) ^ ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) *
            (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε))
          = (P.p : ℝ) ^ (2 * P.α + 2) := hsplit.symm
        _ < (K ε) ^ 2 * (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) * (P.s : ℝ) ^ (1 + ε) :=
            hdrop2
        _ = ((K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε)) *
            (P.p : ℝ) ^ (((P.α + 4 : ℕ) : ℝ) * (1 + ε)) := by ring
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_nonneg hp_pos.le _)
  have hα5_r : (5 : ℝ) ≤ (P.α : ℝ) := by exact_mod_cast hα5
  have hexp_le : ((3 - 9 * ε) / 5) * (P.α : ℝ) ≤ (1 - ε) * (P.α : ℝ) - (2 + 4 * ε) := by
    have hdiff :
        ((1 - ε) * (P.α : ℝ) - (2 + 4 * ε)) - ((3 - 9 * ε) / 5) * (P.α : ℝ) =
          (2 + 4 * ε) * ((P.α : ℝ) - 5) / 5 := by ring
    have hnonneg : 0 ≤ (2 + 4 * ε) * ((P.α : ℝ) - 5) / 5 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hbound2 :
      (P.p : ℝ) ^ (((3 - 9 * ε) / 5) * (P.α : ℝ)) < (K ε) ^ 2 * (P.s : ℝ) ^ (1 + ε) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hp1 hexp_le) hbound1
  exact ⟨hbound1, hbound2⟩

/-- **[Bloc 2 — Théorème 6]** Bornes *abc* explicites à `ε = 1 / 6` pour `5 ≤ P.α` : raffinement
de facteur `2^21` par rapport à `abc_lower_bound_on_s_pow_seven`, et majorations explicites sur
`P.p`, `5 ^ (5 * P.α - 16)`, `P.p ^ P.α`, `P.v`, `radical P.index`, `radical P.m`, `P.m` et `n`. -/
theorem alpha_ge_five_effective_abc_explicit_bounds (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 * (P.p : ℝ) ^ 9 < (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 * (5 : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7 ∧
    128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < (K (1 / 6)) ^ 60 * (P.s : ℝ) ^ 35 ∧
    128 ^ 5 * (P.v : ℝ) ^ 18 < (K (1 / 6)) ^ 60 * (P.s : ℝ) ^ 26 ∧
    128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (radical P.index : ℝ) ^ 7 ∧
    128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (radical P.m : ℝ) ^ 7 ∧
    128 * 7 ^ 7 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (P.m : ℝ) ^ 7 ∧
    128 ^ 10 * (n : ℝ) ^ 9 < (K (1 / 6)) ^ 120 * (P.index : ℝ) ^ 9 * (P.s : ℝ) ^ 70 ∧
    128 ^ 10 * (n : ℝ) ^ 9 < (K (1 / 6)) ^ 120 * (P.index : ℝ) ^ 79 := by
  obtain ⟨hK_pos, hABC16⟩ := hABC (1 / 6) (by norm_num)
  obtain ⟨hmain, hp9, h5_pow, hpα9, hv18, hn9_s, hn9_d⟩ :=
    alpha_ge_five_abc_one_sixth_core_ag5 (K (1 / 6)) hK_pos hABC16 n P hα5
  obtain ⟨_, _, _, _, _, _, _, _, _, hs_dvd_rad_m, hs_dvd_rad_d, h7s_le_m, _⟩ :=
    alpha_ge_five_s_arith_structure n hodd hperf P hα5
  have hrad_d_pos : 0 < radical P.index := (radical_dvd_self (index_pos_ag5 P).ne').2
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self (m_pos_ag5 P).ne').2
  have hs_le_rad_d : (P.s : ℝ) ≤ (radical P.index : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hrad_d_pos hs_dvd_rad_d
  have hs_le_rad_m : (P.s : ℝ) ≤ (radical P.m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hrad_m_pos hs_dvd_rad_m
  have hrad_d_bound :
      128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (radical P.index : ℝ) ^ 7 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_rad_d 7
    exact lt_of_lt_of_le hmain (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 12))
  have hrad_m_bound :
      128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (radical P.m : ℝ) ^ 7 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_rad_m 7
    exact lt_of_lt_of_le hmain (mul_le_mul_of_nonneg_left hpow (pow_nonneg hK_pos.le 12))
  have hm_bound :
      128 * 7 ^ 7 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (P.m : ℝ) ^ 7 := by
    have h7s_r : (7 : ℝ) * (P.s : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast h7s_le_m
    have h7pow : (7 : ℝ) ^ 7 * (P.s : ℝ) ^ 7 ≤ (P.m : ℝ) ^ 7 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h7s_r 7
    calc
      128 * 7 ^ 7 * (P.p : ℝ) ^ (5 * P.α - 16)
        = 7 ^ 7 * (128 * (P.p : ℝ) ^ (5 * P.α - 16)) := by ring
      _ < 7 ^ 7 * ((K (1 / 6)) ^ 12 * (P.s : ℝ) ^ 7) :=
          mul_lt_mul_of_pos_left hmain (by positivity)
      _ = (K (1 / 6)) ^ 12 * ((7 : ℝ) ^ 7 * (P.s : ℝ) ^ 7) := by ring
      _ ≤ (K (1 / 6)) ^ 12 * (P.m : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_left h7pow (pow_nonneg hK_pos.le 12)
  exact ⟨hmain, hp9, h5_pow, hpα9, hv18, hrad_d_bound, hrad_m_bound, hm_bound, hn9_s, hn9_d⟩

/-- **[Bloc 2 — Théorème 7]** Borne logarithmique explicite sur l'exposant d'Euler `P.α` en
fonction de `Real.log (K (1 / 6))` et `Real.log (P.s : ℝ)`. -/
theorem alpha_ge_five_effective_abc_log_alpha_bound (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ((5 * P.α - 16 : ℕ) : ℝ) * Real.log 5 + Real.log 128 <
      12 * Real.log (K (1 / 6)) + 7 * Real.log (P.s : ℝ) := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  have hs_pos : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
  have h5 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.1
  have hlog := Real.log_lt_log (by positivity) h5
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (pow_ne_zero 12 hK_pos.ne') (pow_ne_zero 7 hs_pos.ne'),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **[Bloc 2 — Théorème 8]** Finitude effective des quadruplets `(P.p, P.α, P.s, P.v)` vérifiant
`5 ≤ P.α` et `P.s ≤ S` sous `EffectiveABCConjectureStmt K`. -/
theorem alpha_ge_five_bounded_s_euler_tuple_effective_finite (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (S : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ (n : ℕ), Odd n ∧ Nat.Perfect n ∧
        ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ P.s ≤ S ∧ t = (P.p, P.α, P.s, P.v)}.Finite := by
  have hK_pos : 0 < K (1 / 6) := (hABC (1 / 6) (by norm_num)).1
  set M : ℝ := (K (1 / 6)) ^ 60 * ((max S 1 : ℕ) : ℝ) ^ 35
  obtain ⟨B, hB⟩ := exists_nat_gt M
  refine euler_tuple_finite_of_pow_bound_ag5 S B fun n hodd hperf P hα5 hs_le ↦ ?_
  have hpα9 := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.1
  have hpα_le_pow : P.p ^ P.α ≤ (P.p ^ P.α) ^ 9 := by
    calc
      P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
      _ ≤ (P.p ^ P.α) ^ 9 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
  have hpα_le_lhs : ((P.p ^ P.α : ℕ) : ℝ) ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by
    have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 9 := by exact_mod_cast hpα_le_pow
    have h128 : (1 : ℝ) ≤ 128 ^ 5 := by norm_num
    calc
      ((P.p ^ P.α : ℕ) : ℝ) = 1 * ((P.p ^ P.α : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ 128 ^ 5 * ((P.p ^ P.α : ℕ) : ℝ) ^ 9 :=
          mul_le_mul h128 h1 (Nat.cast_nonneg _) (by positivity)
  have hs_le_max : (P.s : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
    exact_mod_cast le_trans hs_le (le_max_left S 1)
  have hrhs_le : (K (1 / 6)) ^ 60 * (P.s : ℝ) ^ 35 ≤ M := by
    dsimp only [M]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_max 35) (pow_nonneg hK_pos.le 60)
  exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hpα_le_lhs (lt_of_lt_of_le hpα9 hrhs_le)) hB)

/-- **[Bloc 2 — Théorème 9a]** Finitude effective, sous `EffectiveABCConjectureStmt K`, de
l'ensemble des nombres parfaits impairs d'indice `P.index ≤ D` (tous `α`, combinant la borne
cubique inconditionnelle `n < 2 * d ^ 3` pour `α = 1` et la borne *abc* pour `5 ≤ α`). -/
theorem bounded_index_odd_perfect_effective_finite (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (D : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index ≤ D}.Finite := by
  obtain ⟨hK_pos, hABC16⟩ := hABC (1 / 6) (by norm_num)
  exact bounded_index_odd_perfect_finite_of_abc_core_ag5 (K (1 / 6)) hK_pos hABC16 D

/-- **[Bloc 2 — Théorème 9b]** Finitude non effective, sous `ABCConjectureStmt` standard, de
l'ensemble des nombres parfaits impairs d'indice `P.index ≤ D` (tous `α`). -/
theorem bounded_index_odd_perfect_finite_of_abc
    (hABC : ABCConjectureStmt) (D : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index ≤ D}.Finite := by
  obtain ⟨K₀, hK₀, hABC16⟩ := hABC (1 / 6) (by norm_num)
  exact bounded_index_odd_perfect_finite_of_abc_core_ag5 K₀ hK₀ hABC16 D

/-! ### Bloc 3 — `BakerExplicitABCStmt`, couplage `IndexABC` & filtre anti-*spoof* -/

/-- Nombre de facteurs premiers distincts du produit du triplet *abc* d'Euler :
`ω(2 * (P.p - 1) * P.s * P.v ^ 2 * P.p ^ (P.α + 1))`. -/
@[expose] def eulerBakerOmega {n : ℕ} (P : OddPerfectParams n) : ℕ :=
  omega (2 * (P.p - 1) * P.s * P.v ^ 2 * P.p ^ (P.α + 1))

/-- **[Bloc 3 — Théorème 10]** Majoration universelle de `B ^ omega M` par `B ^ B * radical M`
pour tout `1 ≤ B` et tout `M : ℕ` (partition `q < B` vs `B ≤ q`). -/
theorem pow_omega_le_pow_self_mul_radical (B M : ℕ) (hB : 1 ≤ B) :
    B ^ omega M ≤ B ^ B * radical M := by
  set S₁ : Finset ℕ := M.primeFactors.filter (fun q ↦ q < B)
  set S₂ : Finset ℕ := M.primeFactors.filter (fun q ↦ ¬ (q < B))
  have hcard : omega M = S₁.card + S₂.card := by
    unfold omega
    exact (Finset.card_filter_add_card_filter_not (s := M.primeFactors) (fun q ↦ q < B)).symm
  have hS1_le : S₁.card ≤ B := by
    have hsub : S₁ ⊆ Finset.range B := fun q hq ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
    calc
      S₁.card ≤ (Finset.range B).card := Finset.card_le_card hsub
      _ = B := Finset.card_range B
  have hB1 : B ^ S₁.card ≤ B ^ B := Nat.pow_le_pow_right hB hS1_le
  have hB2 : B ^ S₂.card ≤ radical M := by
    have hconst : B ^ S₂.card = ∏ _q ∈ S₂, B := (Finset.prod_const B).symm
    have hprod_le : ∏ _q ∈ S₂, B ≤ ∏ q ∈ S₂, q := by
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hnot_lt := (Finset.mem_filter.mp hq).2
      omega
    have hsub : S₂ ⊆ M.primeFactors := Finset.filter_subset _ _
    have hsub_le : ∏ q ∈ S₂, q ≤ radical M := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦
        (Nat.prime_of_mem_primeFactors hq).one_le
    rw [hconst]
    exact le_trans hprod_le hsub_le
  rw [hcard, pow_add]
  exact Nat.mul_le_mul hB1 hB2

/-- **[Bloc 3 — Théorème 11]** Encadrement inconditionnel de `eulerBakerOmega P` pour `5 ≤ P.α` :
`3 ≤ eulerBakerOmega P ≤ 1 + omega (P.p - 1) + omega P.s + omega P.v`. -/
theorem eulerBakerOmega_bounds (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    3 ≤ eulerBakerOmega P ∧
    eulerBakerOmega P ≤ 1 + omega (P.p - 1) + omega P.s + omega P.v := by
  have hp5 : 5 ≤ P.p := hp5_ag5 P
  have hp1_pos : 0 < P.p - 1 := by omega
  set M : ℕ := 2 * (P.p - 1) * P.s * P.v ^ 2 * P.p ^ (P.α + 1)
  have hM_pos : 0 < M :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp1_pos) P.hs_pos) (pow_pos P.hv_pos 2))
      (pow_pos P.hp_prime.pos (P.α + 1))
  have h2_mem : 2 ∈ M.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hM_pos.ne'⟩
    exact ⟨(P.p - 1) * P.s * P.v ^ 2 * P.p ^ (P.α + 1), by dsimp only [M]; ring⟩
  have hp_mem : P.p ∈ M.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hM_pos.ne'⟩
    exact dvd_mul_of_dvd_right (dvd_pow_self P.p (Nat.succ_ne_zero P.α)) _
  obtain ⟨_, _, _, sA, _, _, _, _, _, _, _, _, _, hsA_odd, _, _, _, hs_eq, _, _, _,
      hsA_ge3, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  obtain ⟨q, hq_sA⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < sA)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_sA
  have hq_dvd_sA : q ∣ sA := Nat.dvd_of_mem_primeFactors hq_sA
  have hq_dvd_s : q ∣ P.s := dvd_trans hq_dvd_sA ⟨_, hs_eq⟩
  have hq_odd : Odd q := odd_of_dvd_odd_ag5 hsA_odd hq_dvd_sA
  have hq_ne2 : q ≠ 2 := by
    have := Nat.odd_iff.mp hq_odd
    omega
  have hq_ne_p : q ≠ P.p := by
    intro hqp
    have hcop_ps : Nat.Coprime P.p P.s :=
      P.hcop.coprime_dvd_right ⟨P.u * P.v, by ring⟩
    rw [hqp] at hq_dvd_s
    exact P.hp_prime.not_dvd_one
      (by rw [← hcop_ps.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hq_dvd_s)
  have hq_mem : q ∈ M.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq_prime, ?_, hM_pos.ne'⟩
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_dvd_s _) (P.v ^ 2)) (P.p ^ (P.α + 1))
  have hlb : 3 ≤ eulerBakerOmega P := by
    unfold eulerBakerOmega omega
    have hsub : ({2, P.p, q} : Finset ℕ) ⊆ M.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h2_mem
      · exact hp_mem
      · exact hq_mem
    have hcard3 : ({2, P.p, q} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_pair (fun h ↦ hq_ne_p h.symm)]
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hub : eulerBakerOmega P ≤ 1 + omega (P.p - 1) + omega P.s + omega P.v := by
    have h2_dvd_p1 : 2 ∣ P.p - 1 := ⟨(P.p - 1) / 2, by have := P.hp4; omega⟩
    have hsub :
        M.primeFactors ⊆
          insert P.p ((P.p - 1).primeFactors ∪ P.s.primeFactors ∪ P.v.primeFactors) := by
      intro r hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ M := Nat.dvd_of_mem_primeFactors hr
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union]
      rcases hr_prime.dvd_mul.mp hr_dvd with hleft | hp_pow
      · right
        rcases hr_prime.dvd_mul.mp hleft with hleft | hv2
        · left
          rcases hr_prime.dvd_mul.mp hleft with hleft | hs
          · left
            rcases hr_prime.dvd_mul.mp hleft with h2 | hp1
            · exact Nat.mem_primeFactors.mpr ⟨hr_prime, dvd_trans h2 h2_dvd_p1, hp1_pos.ne'⟩
            · exact Nat.mem_primeFactors.mpr ⟨hr_prime, hp1, hp1_pos.ne'⟩
          · right
            exact Nat.mem_primeFactors.mpr ⟨hr_prime, hs, P.hs_pos.ne'⟩
        · right
          exact Nat.mem_primeFactors.mpr ⟨hr_prime, hr_prime.dvd_of_dvd_pow hv2, P.hv_pos.ne'⟩
      · left
        exact (Nat.prime_dvd_prime_iff_eq hr_prime P.hp_prime).mp (hr_prime.dvd_of_dvd_pow hp_pow)
    unfold eulerBakerOmega omega
    change M.primeFactors.card ≤ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le P.p ((P.p - 1).primeFactors ∪ P.s.primeFactors ∪ P.v.primeFactors)
    have h3 := Finset.card_union_le ((P.p - 1).primeFactors ∪ P.s.primeFactors) P.v.primeFactors
    have h4 := Finset.card_union_le (P.p - 1).primeFactors P.s.primeFactors
    omega
  exact ⟨hlb, hub⟩

/-- **[Bloc 3 — Théorème 12]** Bornes sous `BakerExplicitABCStmt` pour `5 ≤ P.α` : forme
paramétrée en `ε > 0`, forme optimisée sans `ε`, puis élimination complète de `eulerBakerOmega P`
à `ε = 1 / 10` via `pow_omega_le_pow_self_mul_radical` (constante `C₀` 100 % symbolique). -/
theorem alpha_ge_five_baker_euler_abc_bounds (hBaker : BakerExplicitABCStmt) :
    ∃ C C₀ : ℝ, 0 < C ∧ 0 < C₀ ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), 5 ≤ P.α →
        (∀ ε : ℝ, 0 < ε →
          (P.p : ℝ) ^ (P.α + 1) <
            C * ε ^ (-(eulerBakerOmega P : ℤ)) *
              ((P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ^ (1 + ε)) ∧
        (P.p : ℝ) ^ (P.α + 1) <
          C * (Real.exp 1 * Real.log ((P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) /
            (eulerBakerOmega P : ℝ)) ^ eulerBakerOmega P *
            ((P.p * (P.p - 1) * P.s * P.v : ℕ) : ℝ) ∧
        (P.p : ℝ) ^ (7 * P.α - 32) < C₀ * (P.s : ℝ) ^ 13 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < C₀ ^ 5 * (P.s : ℝ) ^ 65 ∧
        (n : ℝ) ^ 3 < C₀ ^ 10 * (P.index : ℝ) ^ 133 := by
  obtain ⟨C, hC_pos, hBaker_ineq⟩ := hBaker
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 100000 := ⟨100000, rfl⟩
  have hB_pos : 1 ≤ B := by rw [hB_eq]; decide
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = C ^ 20 * ((B : ℝ) ^ B) ^ 4 := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀_eq]
    have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    positivity
  refine ⟨C, C₀, hC_pos, hC₀_pos, fun n _ _ P hα5 ↦ ?_⟩
  have hp5 : 5 ≤ P.p := hp5_ag5 P
  set M : ℕ := 2 * (P.p - 1) * P.s * P.v ^ 2 * P.p ^ (P.α + 1)
  set R : ℕ := P.p * (P.p - 1) * P.s * P.v
  obtain ⟨hrad_le, hsq_lt_nat⟩ := euler_triplet_refined_radical_ag5 P
  have hrad_le_M : radical M ≤ R := by
    have hM_eq : 1 * (2 * (P.p - 1) * P.s * P.v ^ 2) * P.p ^ (P.α + 1) = M := by
      dsimp only [M]
      rw [one_mul]
    rwa [hM_eq] at hrad_le
  have hR_gt1_nat : 1 < R := by
    have h1 : 5 * 4 * 1 * 1 ≤ R :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5 (by omega)) P.hs_pos) P.hv_pos
    omega
  have hR_gt1 : (1 : ℝ) < (R : ℝ) := by exact_mod_cast hR_gt1_nat
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_trans zero_lt_one hR_gt1
  have hparam : ∀ ε : ℝ, 0 < ε →
      (P.p : ℝ) ^ (P.α + 1) < C * ε ^ (-(eulerBakerOmega P : ℤ)) * (R : ℝ) ^ (1 + ε) := by
    intro ε hε
    have hb_pos : 0 < 2 * (P.p - 1) * P.s * P.v ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) P.hs_pos) (pow_pos P.hv_pos 2)
    obtain ⟨heq, hcop⟩ := euler_abc_equation n P
    have hb := hBaker_ineq ε hε 1 (2 * (P.p - 1) * P.s * P.v ^ 2) (P.p ^ (P.α + 1))
      Nat.zero_lt_one hb_pos heq hcop
    rw [one_mul, Nat.cast_pow] at hb
    have hrpow : (radical M : ℝ) ^ (1 + ε) ≤ (R : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le_M) (by linarith)
    exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hopt :
      (P.p : ℝ) ^ (P.α + 1) <
        C * (Real.exp 1 * Real.log (R : ℝ) / (eulerBakerOmega P : ℝ)) ^ eulerBakerOmega P *
          (R : ℝ) := by
    have hW1 : 1 ≤ eulerBakerOmega P := by
      have := (eulerBakerOmega_bounds n P hα5).1
      omega
    refine baker_optimize_eps_mul_ag5 hW1 hR_gt1 fun ε hε ↦ ?_
    have h1 := hparam ε hε
    rw [Real.rpow_add hR_pos, Real.rpow_one, ← mul_assoc] at h1
    exact h1
  have h10 : (P.p : ℝ) ^ (10 * P.α + 10) < C ^ 10 * ((B : ℝ) ^ B) ^ 2 * (R : ℝ) ^ 13 := by
    have h1 := hparam (1 / 10) (by norm_num)
    have h11 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
    have hinv : ((1 : ℝ) / 10) ^ (-(eulerBakerOmega P : ℤ)) = (10 : ℝ) ^ eulerBakerOmega P := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div, inv_inv]
    rw [h11, hinv] at h1
    have hp10 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 10 ≠ 0)
    have hL : ((P.p : ℝ) ^ (P.α + 1)) ^ 10 = (P.p : ℝ) ^ (10 * P.α + 10) := by
      rw [← pow_mul]
      congr 1
      omega
    have hR11 : ((R : ℝ) ^ ((11 : ℝ) / 10)) ^ (10 : ℕ) = (R : ℝ) ^ 11 := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ ((11 : ℝ) / 10)) 10, ← Real.rpow_mul (Nat.cast_nonneg R)]
      have h11' : (11 : ℝ) / 10 * (10 : ℕ) = (11 : ℕ) := by norm_num
      rw [h11', Real.rpow_natCast]
    have h10W : ((10 : ℝ) ^ eulerBakerOmega P) ^ 10 = ((B : ℝ) ^ eulerBakerOmega P) ^ 2 := by
      have h105 : (10 : ℝ) ^ 5 = (B : ℝ) := by rw [hB_eq]; norm_num
      calc
        ((10 : ℝ) ^ eulerBakerOmega P) ^ 10 = (10 : ℝ) ^ (5 * eulerBakerOmega P * 2) := by
          rw [← pow_mul]
          congr 1
          omega
        _ = (((10 : ℝ) ^ 5) ^ eulerBakerOmega P) ^ 2 := by rw [pow_mul, pow_mul]
        _ = ((B : ℝ) ^ eulerBakerOmega P) ^ 2 := by rw [h105]
    have hBW_le_nat : B ^ eulerBakerOmega P ≤ B ^ B * R :=
      le_trans (pow_omega_le_pow_self_mul_radical B M hB_pos) (Nat.mul_le_mul_left _ hrad_le_M)
    have hBW_le : (B : ℝ) ^ eulerBakerOmega P ≤ (B : ℝ) ^ B * (R : ℝ) := by
      have hcast : ((B ^ eulerBakerOmega P : ℕ) : ℝ) ≤ ((B ^ B * R : ℕ) : ℝ) := by
        exact_mod_cast hBW_le_nat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hBW2_le : ((B : ℝ) ^ eulerBakerOmega P) ^ 2 ≤ ((B : ℝ) ^ B) ^ 2 * (R : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hBW_le 2
      rwa [mul_pow] at hsq
    calc
      (P.p : ℝ) ^ (10 * P.α + 10)
        = ((P.p : ℝ) ^ (P.α + 1)) ^ 10 := hL.symm
      _ < (C * (10 : ℝ) ^ eulerBakerOmega P * (R : ℝ) ^ ((11 : ℝ) / 10)) ^ 10 := hp10
      _ = C ^ 10 * ((10 : ℝ) ^ eulerBakerOmega P) ^ 10 * ((R : ℝ) ^ ((11 : ℝ) / 10)) ^ 10 := by
          rw [mul_pow, mul_pow]
      _ = C ^ 10 * ((B : ℝ) ^ eulerBakerOmega P) ^ 2 * (R : ℝ) ^ 11 := by rw [h10W, hR11]
      _ ≤ C ^ 10 * (((B : ℝ) ^ B) ^ 2 * (R : ℝ) ^ 2) * (R : ℝ) ^ 11 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBW2_le (pow_nonneg hC_pos.le 10)) (by positivity)
      _ = C ^ 10 * ((B : ℝ) ^ B) ^ 2 * (R : ℝ) ^ 13 := by
          rw [← mul_assoc (C ^ 10), mul_assoc (C ^ 10 * ((B : ℝ) ^ B) ^ 2), ← pow_add]
  have h7α : (P.p : ℝ) ^ (7 * P.α - 32) < C₀ * (P.s : ℝ) ^ 13 := by
    have hsq10 := pow_lt_pow_left₀ h10 (by positivity) (by decide : 2 ≠ 0)
    have hL20 : ((P.p : ℝ) ^ (10 * P.α + 10)) ^ 2 = (P.p : ℝ) ^ (20 * P.α + 20) := by
      rw [← pow_mul]
      congr 1
      omega
    have hR20 : (C ^ 10 * ((B : ℝ) ^ B) ^ 2 * (R : ℝ) ^ 13) ^ 2 = C₀ * ((R : ℝ) ^ 2) ^ 13 := by
      rw [hC₀_eq, mul_pow, mul_pow, ← pow_mul C, ← pow_mul ((B : ℝ) ^ B), ← pow_mul (R : ℝ),
        ← pow_mul (R : ℝ), mul_comm 13 2]
    rw [hL20, hR20] at hsq10
    have hR2_lt_nat : R ^ 2 < P.p ^ (P.α + 4) * P.s := by
      change 2 * R ^ 2 < P.p ^ (P.α + 4) * P.s at hsq_lt_nat
      omega
    have hR2_lt : (R : ℝ) ^ 2 < (P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ) := by
      have hcast : ((R ^ 2 : ℕ) : ℝ) < ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) := by
        exact_mod_cast hR2_lt_nat
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hR26_lt : ((R : ℝ) ^ 2) ^ 13 < (P.p : ℝ) ^ (13 * P.α + 52) * (P.s : ℝ) ^ 13 := by
      have h13 := pow_lt_pow_left₀ hR2_lt (sq_nonneg _) (by decide : 13 ≠ 0)
      have hR13 : ((P.p : ℝ) ^ (P.α + 4) * (P.s : ℝ)) ^ 13 =
          (P.p : ℝ) ^ (13 * P.α + 52) * (P.s : ℝ) ^ 13 := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega
      rwa [hR13] at h13
    have hsplit : (P.p : ℝ) ^ (20 * P.α + 20) =
        (P.p : ℝ) ^ (7 * P.α - 32) * (P.p : ℝ) ^ (13 * P.α + 52) := by
      rw [← pow_add]
      congr 1
      omega
    have hcomb :
        (P.p : ℝ) ^ (7 * P.α - 32) * (P.p : ℝ) ^ (13 * P.α + 52) <
          (C₀ * (P.s : ℝ) ^ 13) * (P.p : ℝ) ^ (13 * P.α + 52) := by
      calc
        (P.p : ℝ) ^ (7 * P.α - 32) * (P.p : ℝ) ^ (13 * P.α + 52)
          = (P.p : ℝ) ^ (20 * P.α + 20) := hsplit.symm
        _ < C₀ * ((R : ℝ) ^ 2) ^ 13 := hsq10
        _ < C₀ * ((P.p : ℝ) ^ (13 * P.α + 52) * (P.s : ℝ) ^ 13) :=
            mul_lt_mul_of_pos_left hR26_lt hC₀_pos
        _ = (C₀ * (P.s : ℝ) ^ 13) * (P.p : ℝ) ^ (13 * P.α + 52) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hpα3 : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < C₀ ^ 5 * (P.s : ℝ) ^ 65 := by
    have h5 := pow_lt_pow_left₀ h7α (by positivity) (by decide : 5 ≠ 0)
    have hL5 : ((P.p : ℝ) ^ (7 * P.α - 32)) ^ 5 = (P.p : ℝ) ^ (5 * (7 * P.α - 32)) := by
      rw [← pow_mul, mul_comm (7 * P.α - 32) 5]
    have hR5 : (C₀ * (P.s : ℝ) ^ 13) ^ 5 = C₀ ^ 5 * (P.s : ℝ) ^ 65 := by
      rw [mul_pow, ← pow_mul]
    rw [hL5, hR5] at h5
    have hp1 : (1 : ℝ) ≤ (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_le
    have hpow_le : ((P.p ^ P.α : ℕ) : ℝ) ^ 3 ≤ (P.p : ℝ) ^ (5 * (7 * P.α - 32)) := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ hp1 (by omega)
    exact lt_of_le_of_lt hpow_le h5
  have hn3 : (n : ℝ) ^ 3 < C₀ ^ 10 * (P.index : ℝ) ^ 133 := by
    have hn_lt := (sv2_lt_euler_pow_ag5 P).2
    have hn_r : (n : ℝ) < (P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2 := by
      have hcast : (n : ℝ) < ((P.index * (P.p ^ P.α) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hn_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hcube := pow_lt_pow_left₀ hn_r (Nat.cast_nonneg n) (by decide : 3 ≠ 0)
    have hsq := pow_lt_pow_left₀ hpα3 (by positivity) (by decide : 2 ≠ 0)
    have hd3_pos : (0 : ℝ) < (P.index : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr (index_pos_ag5 P)) 3
    have hs_le_d : (P.s : ℝ) ≤ (P.index : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (index_pos_ag5 P) ⟨P.u ^ 2, rfl⟩
    have hs130_le : (P.s : ℝ) ^ 130 ≤ (P.index : ℝ) ^ 130 :=
      pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_d 130
    calc
      (n : ℝ) ^ 3
        < ((P.index : ℝ) * ((P.p ^ P.α : ℕ) : ℝ) ^ 2) ^ 3 := hcube
      _ = (P.index : ℝ) ^ 3 * (((P.p ^ P.α : ℕ) : ℝ) ^ 3) ^ 2 := by ring
      _ < (P.index : ℝ) ^ 3 * (C₀ ^ 5 * (P.s : ℝ) ^ 65) ^ 2 :=
          mul_lt_mul_of_pos_left hsq hd3_pos
      _ = C₀ ^ 10 * (P.index : ℝ) ^ 3 * (P.s : ℝ) ^ 130 := by ring
      _ ≤ C₀ ^ 10 * (P.index : ℝ) ^ 3 * (P.index : ℝ) ^ 130 :=
          mul_le_mul_of_nonneg_left hs130_le (by positivity)
      _ = C₀ ^ 10 * (P.index : ℝ) ^ 133 := by ring
  exact ⟨hparam, hopt, h7α, hpα3, hn3⟩

/-- **[Bloc 3 — Théorème 13]** Finitude sous `BakerExplicitABCStmt` seul : quadruplets
`(P.p, P.α, P.s, P.v)` avec `5 ≤ P.α` et `P.s ≤ S`, et nombres parfaits impairs avec
`P.index ≤ D` (tous `α`). -/
theorem bounded_s_and_index_finite_of_baker_abc (hBaker : BakerExplicitABCStmt) (S D : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ |
      ∃ (n : ℕ), Odd n ∧ Nat.Perfect n ∧
        ∃ P : OddPerfectParams n,
          5 ≤ P.α ∧ P.s ≤ S ∧ t = (P.p, P.α, P.s, P.v)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.index ≤ D}.Finite := by
  obtain ⟨_, C₀, _, hC₀_pos, hbound⟩ := alpha_ge_five_baker_euler_abc_bounds hBaker
  constructor
  · set M₁ : ℝ := C₀ ^ 5 * ((max S 1 : ℕ) : ℝ) ^ 65
    obtain ⟨B₁, hB₁⟩ := exists_nat_gt M₁
    refine euler_tuple_finite_of_pow_bound_ag5 S B₁ fun n hodd hperf P hα5 hs_le ↦ ?_
    have hpα3 := (hbound n hodd hperf P hα5).2.2.2.1
    have hpα_le_pow : P.p ^ P.α ≤ (P.p ^ P.α) ^ 3 := by
      calc
        P.p ^ P.α = (P.p ^ P.α) ^ 1 := (pow_one _).symm
        _ ≤ (P.p ^ P.α) ^ 3 := Nat.pow_le_pow_right (pow_pos P.hp_prime.pos P.α) (by decide)
    have hpα_r : ((P.p ^ P.α : ℕ) : ℝ) ≤ ((P.p ^ P.α : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hpα_le_pow
    have hs_le_max : (P.s : ℝ) ≤ ((max S 1 : ℕ) : ℝ) := by
      exact_mod_cast le_trans hs_le (le_max_left S 1)
    have hrhs_le : C₀ ^ 5 * (P.s : ℝ) ^ 65 ≤ M₁ := by
      dsimp only [M₁]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg P.s) hs_le_max 65) (pow_nonneg hC₀_pos.le 5)
    exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hpα_r (lt_of_lt_of_le hpα3 hrhs_le)) hB₁)
  · set M₂ : ℝ := C₀ ^ 10 * ((max D 1 : ℕ) : ℝ) ^ 133 + ((2 * D ^ 3 : ℕ) : ℝ)
    obtain ⟨B₂, hB₂⟩ := exists_nat_gt M₂
    refine (Set.finite_lt_nat B₂).subset ?_
    rintro n ⟨hodd, hperf, P, hd_le⟩
    have hcases : P.α = 1 ∨ 5 ≤ P.α := by
      have := P.hα4
      omega
    rcases hcases with hα1 | hα5
    · have hn_lt_2d3 : n < 2 * P.index ^ 3 :=
        (alpha_one_n_lt_two_mul_index_cube n hodd hperf P hα1).2
      have h2d3_le : 2 * P.index ^ 3 ≤ 2 * D ^ 3 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_le 3)
      have hn_lt_r : (n : ℝ) < ((2 * D ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hn_lt_2d3 h2d3_le
      have hM₂_ge : ((2 * D ^ 3 : ℕ) : ℝ) ≤ M₂ := by
        dsimp only [M₂]
        have hnonneg : (0 : ℝ) ≤ C₀ ^ 10 * ((max D 1 : ℕ) : ℝ) ^ 133 := by positivity
        linarith
      exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hn_lt_r hM₂_ge) hB₂)
    · have hn3 := (hbound n hodd hperf P hα5).2.2.2.2
      have hn_le_pow : n ≤ n ^ 3 := by
        calc
          n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right hperf.2 (by decide)
      have hn_r : (n : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast hn_le_pow
      have hd_le_max : (P.index : ℝ) ≤ ((max D 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans hd_le (le_max_left D 1)
      have hrhs_le : C₀ ^ 10 * (P.index : ℝ) ^ 133 ≤ M₂ := by
        dsimp only [M₂]
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg P.index) hd_le_max 133
        have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg hC₀_pos.le 10)
        have h2D : (0 : ℝ) ≤ ((2 * D ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hn_r (lt_of_lt_of_le hn3 hrhs_le)) hB₂)

/-- **[Bloc 3 — Théorème 14]** Couplage direct avec l'excès puissant `sigmaPowerfulExcess P`
d'`IndexABC` lorsque `5 ≤ P.α` : divisibilité de `sigmaPowerfulExcess P` par `P.p ^ (P.α - ω(m))`
(et par `P.p` dès que `ω(m) < P.α`), couplée aux deux bornes *abc* à `ε = 1 / 6` (globale sur
`sigmaPowerfulExcess P` et d'Euler sur `radical P.m`). -/
theorem alpha_ge_five_index_abc_excess_coupling (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    P.p ^ (P.α - omega P.m) ∣ sigmaPowerfulExcess P ∧
    (omega P.m < P.α → P.p ∣ sigmaPowerfulExcess P ∧ P.p ≤ sigmaPowerfulExcess P) ∧
    ((P.p ^ (P.α - omega P.m) : ℕ) : ℝ) ^ ((7 : ℝ) / 6) <
      K (1 / 6) ^ omega P.m * (2 : ℝ) ^ ((7 : ℝ) / 6) *
        ((P.m ^ 2 * radical P.m : ℕ) : ℝ) ^ ((1 : ℝ) / 6) *
        ((radical P.m).totient : ℝ) ^ ((7 : ℝ) / 6) ∧
    128 * (P.p : ℝ) ^ (5 * P.α - 16) < (K (1 / 6)) ^ 12 * (radical P.m : ℝ) ^ 7 := by
  have ⟨hE_pos, _, _, _, hp_dvd_E⟩ := sigmaPowerfulExcess_spec n hodd hperf P
  have hgt_imp : omega P.m < P.α → P.p ∣ sigmaPowerfulExcess P ∧ P.p ≤ sigmaPowerfulExcess P := by
    intro hlt
    have hp1 : P.p ^ 1 ∣ P.p ^ (P.α - omega P.m) := pow_dvd_pow P.p (by omega)
    rw [pow_one] at hp1
    have hp_dvd : P.p ∣ sigmaPowerfulExcess P := dvd_trans hp1 hp_dvd_E
    exact ⟨hp_dvd, Nat.le_of_dvd hE_pos hp_dvd⟩
  have hglob := (global_sigma_excess_abc_bound K hABC n hodd hperf P (1 / 6) (by norm_num)).2.2
  have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
  rw [h76] at hglob
  have hrad_m := (alpha_ge_five_effective_abc_explicit_bounds K hABC n hodd hperf P hα5).2.2.2.2.2.2.1
  exact ⟨hp_dvd_E, hgt_imp, hglob, hrad_m⟩

/-- **[Bloc 3 — Théorème 15 (Filtre anti-*spoof* et cas frontière `p = 3`)]** :
Vérifie symboliquement que :
- sur le *spoof* de Descartes (`p_formel = 22021`, `α = 1`, `s_formel = 91`, `d_formel = 819`),
  la base est composée (`¬ Nat.Prime 22021`), `s_formel = 91 ∣ 22021 + 1` (à la différence de
  `¬ (P.s ∣ P.p + 1)` pour `5 ≤ P.α`), `3 < 11` (violant `v < u` ou l'absence de facteur
  cyclotomique impair), et la borne `n < 2 * d ^ 3` échoue (`2 * 819 ^ 3 < 22021 * 3003 ^ 2`) ;
- la condition `5 ≤ P.p` dans `no_sq_sigma_prime_pow_even_of_prime_ge_five` est optimale car
  pour `p = 3` et `k = 5` (`α = 9`), `σ 1 (3 ^ 4) = 11 ^ 2` (`sA = 1`) et
  `σ 1 (3 ^ 9) = 61 * 22 ^ 2` (`11 ^ 2 * (3 ^ 5 + 1) = 11 ^ 2 * 244 = 61 * 22 ^ 2`, avec
  `4 ∣ σ 1 (3 ^ 9)` car `3 ≡ 3 [MOD 4]`). -/
theorem descartesSpoof_and_p_eq_three_alpha_ge_five_filter :
    ¬ Nat.Prime 22021 ∧
    22021 + 1 = 2 * 91 * 11 ^ 2 ∧
    91 ∣ 22021 + 1 ∧
    3 < 11 ∧
    2 * 819 ^ 3 < 22021 * 3003 ^ 2 ∧
    σ 1 (3 ^ 4) = 11 ^ 2 ∧
    σ 1 (3 ^ 9) = 61 * 22 ^ 2 := by
  have hσ34 : σ 1 (3 ^ 4) = 11 ^ 2 := sq_sigma_three_pow_even_iff.mpr (Or.inr ⟨rfl, rfl⟩)
  have hσ39 : σ 1 (3 ^ 9) = 61 * 22 ^ 2 := by
    have hfac := sigma_one_prime_pow_factor_half_ag5 Nat.prime_three (by decide : 1 ≤ 5)
    change σ 1 (3 ^ 9) = σ 1 (3 ^ 4) * (3 ^ 5 + 1) at hfac
    rw [hfac, hσ34]
    norm_num
  exact ⟨by norm_num, by norm_num, ⟨242, by norm_num⟩, by decide, by norm_num, hσ34, hσ39⟩

end Strategy.Proofs
