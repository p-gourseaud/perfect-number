module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent

import Assumptions.Proofs.Nielsen
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.LockCOmegaThreeTotalZeroPolyClosure
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.UniformMordellAndGRHLittlewoodOPNClosure

/-!
# Uniform Mordell + Effective *abc* (+ GRH Littlewood) Synergy for Odd Perfect Numbers

Pure-Mathlib (`v4.37.0`) formalization (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance`, zero `Poly`, zero `JRB`) establishing:

1. **Block 1 (`UniformMordellHyperellipticTwistStmt` ALONE — Divisor-Chain Exponent-Bounding Miracle)**:
   - `opn_div_exp_tau_and_smooth_exp_cap_of_uniform_mordell`:
     1. Divisor-count cap `τ((2 * v_q(m) + 1) / (2f + 1)) ≤ M(f, K)` for every `f ≥ 3` and
        `q ∈ P.m.primeFactors` with `(2f + 1) ∣ (2 * v_q(m) + 1)`;
     2. Uniform exponent cap `P.m.factorization q ≤ E_um(K, B)` for every `q ∈ P.m.primeFactors`
        with `B`-smooth `2 * v_q(m) + 1` (assuming ONLY `omega P.index ≤ K`).
   - `opn_euler_alpha_cap_of_uniform_mordell`:
     uniform Euler exponent cap `P.α ≤ A_max(K_s, B_k)` assuming ONLY `omega P.s ≤ K_s` and
     `B_k`-smooth `(P.α + 1) / 2` (completely removing `B_s`-smoothness of `P.s`).

2. **Block 2 (All-`α`, All-`K`, Zero-`M`, Zero-`Poly` Effective Finiteness)**:
   - `opn_all_alpha_bounded_non_star_index_sum_closed_of_abc` (`EffectiveABC` ALONE):
     generalizes `lock_c_general_k_bounded_non_star_index_sum_closed_of_abc` from `P.α = 1`
     to ALL `P.α ≤ A_max` (allowing an arbitrary exceptional `q_star : ℕ`).
   - `opn_all_alpha_smooth_index_zero_M_closed_of_abc_uniform_mordell`
     (`EffectiveABC + UniformMordell`): completely removes the `#{q ∣ m : v_q ≤ 2} ≤ M` hypothesis
     and all constraints outside `P.index`, across ALL `P.α ≥ 1` and ALL `K`, allowing one
     arbitrary exceptional prime `q_star ∈ P.index.primeFactors`.
   - `opn_all_alpha_littlewood_or_smooth_index_zero_M_closed`
     (`EffectiveABC + UniformMordell + GRH-Littlewood`): hybrid closure where `(P.α + 1) / 2`
     is either `B_k`-smooth or has bounded squarefree imaginary-quadratic discriminant `d_A ≤ D_A`,
     and every non-star `r ∈ P.index.primeFactors` is either `B`-smooth or has `d_r ≤ D`.
   - `lock_c_omega_four_dual_nonsmooth_forcing_of_abc_uniform_mordell` &
     `lock_c_omega_four_dual_nonsmooth_and_large_disc_forcing_of_grh`:
     dual forcing of TWO distinct primes `a, b ∈ P.index.primeFactors` (`a ≠ b`) at `P.α = 1`,
     `omega P.index = 4` whose `2 * v_a(m) + 1` and `2 * v_b(m) + 1` both have prime factors `> B`
     (and under `+ GRH-Littlewood`, also both have `d_a, d_b > D`).

3. **Block 3 (Dual Anti-Spoof & Concrete Divisor-Chain Witness Certificate)**:
   - `descartes_voight_uniform_mordell_abc_synergy_filter`: certifies `descartesSpoof`
     (`198585576189`, `¬ Nat.Prime 22021`), Voight's `-127` spoof, and the concrete divisor-chain
     witness at `q = 3, L = 27 = 9 * 3` (`t = 1` and `t = 3`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Structural, Divisor-Chain, Squarefree-Splitting & *abc* Helpers (`_umea`) -/

private theorem m_pos_umea {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_umea {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem prod_primes_pos_umea {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    0 < ∏ r ∈ T, r :=
  Finset.prod_pos fun r hr ↦ (hT r hr).pos

private theorem primeFactors_prod_primes_umea {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    (∏ r ∈ T, r).primeFactors = T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    rw [Nat.primeFactors_mul hap.ne_zero (prod_primes_pos_umea hs).ne', hap.primeFactors, ih hs]
    rfl

private theorem squarefree_prod_primes_umea {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime) :
    Squarefree (∏ r ∈ T, r) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr ↦
        (Nat.coprime_primes hap (hs r hr)).mpr (fun heq ↦ ha (heq ▸ hr))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, hap.squarefree, ih hs⟩

private theorem coprime_euler_prime_index_umea {n : ℕ} (P : OddPerfectParams n) :
    Nat.Coprime P.p P.index := by
  have h1 : Nat.Coprime P.p (P.s * P.u) := (Nat.coprime_mul_iff_right.mp P.hcop).1
  have hs : Nat.Coprime P.p P.s := (Nat.coprime_mul_iff_right.mp h1).1
  have hu : Nat.Coprime P.p P.u := (Nat.coprime_mul_iff_right.mp h1).2
  exact hs.mul_right (hu.pow_right 2)

private theorem euler_prime_not_mem_index_primeFactors_umea {n : ℕ} (P : OddPerfectParams n) :
    P.p ∉ P.index.primeFactors := by
  intro hp_mem
  have hdvd : P.p ∣ P.index := Nat.dvd_of_mem_primeFactors hp_mem
  have h1 : P.p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl P.p) hdvd
    rwa [(coprime_euler_prime_index_umea P).gcd_eq_one] at this
  exact P.hp_prime.not_dvd_one h1

private theorem omega_s_le_omega_index_umea {n : ℕ} (P : OddPerfectParams n) :
    omega P.s ≤ omega P.index := by
  unfold omega
  refine Finset.card_le_card fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ P.index := dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨P.u ^ 2, rfl⟩
  exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd, (index_pos_umea P).ne'⟩

private theorem prime_mem_m_of_mem_index_umea {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.index.primeFactors) : q ∈ P.m.primeFactors ∧ 1 ≤ P.m.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have hqm : q ∣ P.m := hqp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hd_m2)
  exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqm, (m_pos_umea P).ne'⟩,
    (hqp.dvd_iff_one_le_factorization (m_pos_umea P).ne').mp hqm⟩

private theorem index_fac_le_two_mul_m_fac_umea {n : ℕ} (P : OddPerfectParams n) (r : ℕ) :
    P.index.factorization r ≤ 2 * P.m.factorization r := by
  have hd_m2 : P.index ∣ P.m ^ 2 :=
    ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
  have h := (Nat.factorization_le_iff_dvd (index_pos_umea P).ne'
    (pow_ne_zero 2 (m_pos_umea P).ne')).mpr hd_m2 r
  rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at h

private theorem omega_n_eq_card_m_add_one_umea {n : ℕ} (P : OddPerfectParams n) :
    omega n = P.m.primeFactors.card + 1 := by
  have hm_pos : 0 < P.m := m_pos_umea P
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20,
      Nat.primeFactors_prime_pow (by have := P.hα4; omega) P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_m : P.p ∉ P.m.primeFactors := fun h ↦ P.hp_prime.not_dvd_one
    (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
  unfold omega
  rw [hpf, Finset.card_insert_of_notMem hp_not_m]

private theorem sigma_factor_dvd_sigma_m_sq_umea {n : ℕ} (P : OddPerfectParams n)
    {q : ℕ} (hq : q ∈ P.m.primeFactors) :
    σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_umea P).ne'
  have hprod := sigma_one_eq_prod_primeFactors hm2_ne
  have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
  have hfac : (P.m ^ 2).factorization q = 2 * P.m.factorization q := by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd_m : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod, ← hfac]
    exact Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (P.m ^ 2).factorization r)) (hpf ▸ hq)
  have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    rw [P.hsigma_m]; dsimp only [OddPerfectParams.index]; ring
  rwa [hσm] at hdvd_m

private theorem prod_sigma_subset_dvd_p_pow_mul_index_umea {n : ℕ} (P : OddPerfectParams n)
    {T : Finset ℕ} (hT : T ⊆ P.m.primeFactors) :
    (∏ w ∈ T, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.p ^ P.α * P.index := by
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_umea P).ne'
  have hpf : (P.m ^ 2).primeFactors = P.m.primeFactors := Nat.primeFactors_pow P.m (by decide)
  have hcongr : ∏ w ∈ T, σ 1 (w ^ (2 * P.m.factorization w)) =
      ∏ w ∈ T, σ 1 (w ^ (P.m ^ 2).factorization w) :=
    Finset.prod_congr rfl fun w _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hdvd : (∏ w ∈ T, σ 1 (w ^ (2 * P.m.factorization w))) ∣ σ 1 (P.m ^ 2) := by
    rw [hcongr, sigma_one_eq_prod_primeFactors hm2_ne]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (hpf.symm ▸ hT)
  have hσm : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
    rw [P.hsigma_m]; dsimp only [OddPerfectParams.index]; ring
  rwa [hσm] at hdvd

private theorem eq_of_squarefree_mul_sq_eq_umea {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have hle : ∀ {s : ℕ}, Squarefree s → s.factorization q ≤ 1 := fun {s} hs ↦ by
        by_contra h
        have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr (by omega)
        rw [sq] at hq2
        exact hq.not_isUnit (hs q hq2)
      have h1 := hle hs₁
      have h2 := hle hs₂
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁.ne_zero (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂.ne_zero (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq, Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁.ne_zero,
    ← Nat.prod_factorization_pow_eq_self hs₂.ne_zero, hfact]

private theorem squarefree_mul_split_of_gcd_dvd_umea {A B s_B y ℓ : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hs_sf : Squarefree s_B) (hy_pos : 0 < y)
    (hgcd : Nat.gcd A B ∣ ℓ) (hAB : A * B = s_B * y ^ 2) :
    ∃ s₁ z₁ : ℕ, 0 < s₁ ∧ 0 < z₁ ∧ Squarefree s₁ ∧ B = s₁ * z₁ ^ 2 ∧ s₁ ∣ ℓ * s_B := by
  obtain ⟨s₀, y₀, hs₀_pos, hy₀_pos, hA_raw, hs₀_sf⟩ := Nat.sq_mul_squarefree_of_pos hA
  obtain ⟨s₁, z₁, hs₁_pos, hz₁_pos, hB_raw, hs₁_sf⟩ := Nat.sq_mul_squarefree_of_pos hB
  have hA_eq : A = s₀ * y₀ ^ 2 := by rw [← hA_raw, mul_comm]
  have hB_eq : B = s₁ * z₁ ^ 2 := by rw [← hB_raw, mul_comm]
  set g : ℕ := Nat.gcd s₀ s₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s₁ hs₀_pos
  have hg_dvd_ℓ : g ∣ ℓ :=
    dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left s₀ s₁) ⟨y₀ ^ 2, hA_eq⟩)
      (dvd_trans (Nat.gcd_dvd_right s₀ s₁) ⟨z₁ ^ 2, hB_eq⟩)) hgcd
  set s₀' : ℕ := s₀ / g
  set s₁' : ℕ := s₁ / g
  have hs₀_fac : s₀ = g * s₀' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left s₀ s₁)).symm
  have hs₁_fac : s₁ = g * s₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right s₀ s₁)).symm
  have hprod_sf : Squarefree (s₀' * s₁') :=
    (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hg_pos)).mpr
      ⟨hs₀_sf.squarefree_of_dvd ⟨g, hs₀_fac.trans (mul_comm g s₀')⟩,
       hs₁_sf.squarefree_of_dvd ⟨g, hs₁_fac.trans (mul_comm g s₁')⟩⟩
  have hmul_eq : (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = s_B * y ^ 2 := by
    calc (s₀' * s₁') * (g * y₀ * z₁) ^ 2 = ((g * s₀') * y₀ ^ 2) * ((g * s₁') * z₁ ^ 2) := by ring
      _ = A * B := by rw [← hs₀_fac, ← hs₁_fac, ← hA_eq, ← hB_eq]
      _ = s_B * y ^ 2 := hAB
  have hsB_eq : s_B = s₀' * s₁' :=
    (eq_of_squarefree_mul_sq_eq_umea hprod_sf hs_sf
      (Nat.mul_pos (Nat.mul_pos hg_pos hy₀_pos) hz₁_pos) hy_pos hmul_eq).symm
  exact ⟨s₁, z₁, hs₁_pos, hz₁_pos, hs₁_sf, hB_eq,
    by rw [hs₁_fac, hsB_eq]; exact mul_dvd_mul hg_dvd_ℓ ⟨s₀', mul_comm s₀' s₁'⟩⟩

private theorem gcd_geom_sum_mul_dvd_umea {p t m : ℕ} (hp : 1 ≤ p) (ht : 1 ≤ t) :
    Nat.gcd (∑ i ∈ Finset.range t, p ^ i) (∑ j ∈ Finset.range m, (p ^ t) ^ j) ∣ m := by
  set A := ∑ i ∈ Finset.range t, p ^ i
  set B := ∑ j ∈ Finset.range m, (p ^ t) ^ j
  set g := Nat.gcd A B
  have hpt : 1 + (p - 1) * A = p ^ t := by
    have h := one_add_pred_mul_geom_sum hp (t - 1)
    rwa [Nat.sub_add_cancel ht] at h
  have hmod_pt : p ^ t ≡ 1 [MOD g] := by
    rw [← hpt]
    have hdvd : g ∣ (p - 1) * A := dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) (p - 1)
    simpa only [add_zero] using (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr hdvd)
  have hmod_B : B ≡ m [MOD g] := by
    have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, (p ^ t) ^ j) ≡ k [MOD g] := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (by simpa only [one_pow] using hmod_pt.pow k)
    exact hsum m
  exact Nat.modEq_zero_iff_dvd.mp
    (hmod_B.symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right A B)))

private theorem gcd_mul_left_dvd_mul_gcd_umea (a b c : ℕ) :
    Nat.gcd (a * b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  by_cases hc : c = 0
  · subst hc; simp
  · set g : ℕ := Nat.gcd a c
    have hg1_pos : 0 < g := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hc)
    set a' : ℕ := a / g
    set c' : ℕ := c / g
    have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
    have hc_eq : g * c' = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
    have hcop : Nat.Coprime a' c' := Nat.coprime_div_gcd_div_gcd hg1_pos
    have h1 : Nat.gcd (a * b) c = g * Nat.gcd (a' * b) c' := by
      conv_lhs => rw [← ha_eq, ← hc_eq, mul_assoc]
      exact Nat.gcd_mul_left g (a' * b) c'
    have h2 : Nat.gcd (a' * b) c' = Nat.gcd b c' := hcop.gcd_mul_left_cancel b
    rw [h1, h2]
    exact mul_dvd_mul_left g
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) ⟨g, hc_eq.symm.trans (mul_comm g c')⟩))

private theorem geom_sum_mid_factor_eq_umea (q t m₀ u : ℕ) :
    ∑ i ∈ Finset.range ((t * m₀) * u), q ^ i =
      ((∑ i ∈ Finset.range t, q ^ i) * (∑ j ∈ Finset.range u, (q ^ (t * m₀)) ^ j)) *
        (∑ j ∈ Finset.range m₀, (q ^ t) ^ j) := by
  rw [geom_sum_range_mul_nat q (t * m₀) u, geom_sum_range_mul_nat q t m₀]
  ring

private theorem uniform_mordell_powerset_cover_umea {f c W : ℕ} (hc2 : 2 ≤ c)
    (hcurve : ∀ d : ℕ, 1 ≤ d → Squarefree d →
      ∃ S : Finset ℕ,
        (∀ x : ℕ, 1 ≤ x →
          (∃ y : ℕ, d * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j) → x ∈ S) ∧
        S.card ≤ c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega d)))
    {U : Finset ℕ} (hU_prime : ∀ r ∈ U, r.Prime) (hU_card : U.card ≤ W) :
    ∃ R : Finset ℕ,
      (∀ d x y : ℕ, 1 ≤ x → Squarefree d → d.primeFactors ⊆ U →
        d * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j → x ∈ R) ∧
      R.card ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := by
  classical
  let M : ℕ := c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W))
  have hexS : ∀ T : Finset ℕ, T ∈ U.powerset →
      ∃ S : Finset ℕ,
        (∀ x : ℕ, 1 ≤ x →
          (∃ y : ℕ, (∏ r ∈ T, r) * y ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), x ^ j) → x ∈ S) ∧
        S.card ≤ M := fun T hT ↦ by
    have hT_sub : T ⊆ U := Finset.mem_powerset.mp hT
    have hT_prime : ∀ r ∈ T, r.Prime := fun r hr ↦ hU_prime r (hT_sub hr)
    obtain ⟨S, hS_mem, hS_card⟩ :=
      hcurve (∏ r ∈ T, r) (prod_primes_pos_umea hT_prime) (squarefree_prod_primes_umea hT_prime)
    have hω_le : omega (∏ r ∈ T, r) ≤ W := by
      unfold omega
      rw [primeFactors_prod_primes_umea hT_prime]
      exact (Finset.card_le_card hT_sub).trans hU_card
    have hexp_le : 1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + omega (∏ r ∈ T, r)) ≤
        1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (2 * (f - 1)) (by omega)) 1
    exact ⟨S, hS_mem, hS_card.trans (Nat.pow_le_pow_right (by omega) hexp_le)⟩
  let Sfun : Finset ℕ → Finset ℕ := fun T ↦
    if h : T ∈ U.powerset then Classical.choose (hexS T h) else ∅
  refine ⟨U.powerset.biUnion Sfun, fun d x y hx hd_sf hd_sub hdw ↦ ?_, ?_⟩
  · have hT_mem : d.primeFactors ∈ U.powerset := Finset.mem_powerset.mpr hd_sub
    refine Finset.mem_biUnion.mpr ⟨d.primeFactors, hT_mem, ?_⟩
    have hspec := Classical.choose_spec (hexS d.primeFactors hT_mem)
    have hd_prod : ∏ r ∈ d.primeFactors, r = d := Nat.prod_primeFactors_of_squarefree hd_sf
    dsimp only [Sfun]
    rw [dite_eq_left hT_mem]
    exact hspec.1 x hx ⟨y, by rw [hd_prod]; exact hdw⟩
  · calc (U.powerset.biUnion Sfun).card
        ≤ ∑ T ∈ U.powerset, (Sfun T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ U.powerset, M := Finset.sum_le_sum fun T hT ↦ by
          dsimp only [Sfun]; rw [dite_eq_left hT]; exact (Classical.choose_spec (hexS T hT)).2
      _ = 2 ^ U.card * M := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powerset]
      _ ≤ 2 ^ W * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hU_card)

private theorem nat_le_of_smooth_and_divisors_card_le_umea {Q B M : ℕ}
    (hQ : 0 < Q) (hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → ℓ ≤ B)
    (hdiv : Q.divisors.card ≤ M) :
    Q ≤ (max 1 B) ^ (B * M) := by
  have hQ_prod : Q = ∏ r ∈ Q.primeFactors, r ^ Q.factorization r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hQ.ne']
    rw [Finsupp.prod, Nat.support_factorization]
  have hpf_sub : Q.primeFactors ⊆ Finset.Icc 1 B := fun r hr ↦ by
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    exact Finset.mem_Icc.mpr ⟨hr_pr.one_le, hsm r hr_pr (Nat.dvd_of_mem_primeFactors hr)⟩
  have hcard_le : Q.primeFactors.card ≤ B := by
    calc Q.primeFactors.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card hpf_sub
      _ = B := by rw [Nat.card_Icc]; omega
  have hfac_le : ∀ r ∈ Q.primeFactors, Q.factorization r ≤ M := fun r hr ↦ by
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have himg : (Finset.range (Q.factorization r + 1)).image (r ^ ·) ⊆ Q.divisors := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi_le : i ≤ Q.factorization r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hdvd : r ^ i ∣ Q :=
        dvd_trans (Nat.pow_dvd_pow r hi_le) (Nat.ordProj_dvd Q r)
      exact Nat.mem_divisors.mpr ⟨hdvd, hQ.ne'⟩
    have hinj : Function.Injective (r ^ ·) := Nat.pow_right_injective hr_pr.two_le
    have hlt : Q.factorization r + 1 ≤ Q.divisors.card := by
      calc Q.factorization r + 1
          = (Finset.range (Q.factorization r + 1)).card := (Finset.card_range _).symm
        _ = ((Finset.range (Q.factorization r + 1)).image (r ^ ·)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Q.divisors.card := Finset.card_le_card himg
    omega
  calc Q = ∏ r ∈ Q.primeFactors, r ^ Q.factorization r := hQ_prod
    _ ≤ ∏ _r ∈ Q.primeFactors, (max 1 B) ^ M := by
        refine Finset.prod_le_prod fun r hr ↦ ?_
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_le : r ≤ max 1 B :=
          le_trans (hsm r hr_pr (Nat.dvd_of_mem_primeFactors hr)) (le_max_right 1 B)
        exact le_trans (Nat.pow_le_pow_left hr_le _)
          (Nat.pow_le_pow_right (le_max_left 1 B) (hfac_le r hr))
    _ = ((max 1 B) ^ M) ^ Q.primeFactors.card := Finset.prod_const _
    _ = (max 1 B) ^ (M * Q.primeFactors.card) := (pow_mul _ _ _).symm
    _ ≤ (max 1 B) ^ (B * M) := by
        refine Nat.pow_le_pow_right (le_max_left 1 B) ?_
        rw [mul_comm B M]
        exact Nat.mul_le_mul_left M hcard_le

private theorem odd_of_dvd_odd_umea {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_ge3_of_mem_m_umea {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hm_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hqo : Odd q := odd_of_dvd_odd_umea hodd (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hm_n)
  have := hqp.two_le; have := Nat.odd_iff.mp hqo; omega

private theorem sigma_prime_pow_pos_umea {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_pow_lt_sigma_umea {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hpos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_even_strictMono_base_umea {x y e : ℕ} (he : 1 ≤ e)
    (hx : x.Prime) (hy : y.Prime) (hlt : x < y) :
    σ 1 (x ^ (2 * e)) < σ 1 (y ^ (2 * e)) := by
  rw [sigma_one_prime_pow hx, sigma_one_prime_pow hy]
  refine Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hlt.le i) ?_
  exact ⟨2 * e, Finset.mem_range.mpr (by omega), Nat.pow_lt_pow_left hlt (by omega)⟩

private theorem real_le_pow_umea {x : ℝ} {k : ℕ} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa only [pow_one] using pow_le_pow_right₀ hx hk

private theorem factorization_finset_prod_umea {ι : Type*} (S : Finset ι) (f : ι → ℕ) (p : ℕ)
    (hf : ∀ i ∈ S, 0 < f i) :
    (∏ i ∈ S, f i).factorization p = ∑ i ∈ S, (f i).factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.factorization_mul hfa.ne' hfs.ne', add_apply,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private theorem eq_prime_pow_of_only_prime_dvd_umea {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hsupp : ∀ r, r.Prime → r ∣ m → r = q) :
    m = q ^ m.factorization q := by
  refine Nat.eq_of_factorization_eq hm.ne' (pow_pos hq.pos _).ne' fun r ↦ ?_
  rw [hq.factorization_pow, Finsupp.single_apply]
  split_ifs with hrq
  · subst hrq; rfl
  · by_contra hne0
    have hr_mem : r ∈ m.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne0
    have hr_eq := hsupp r (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem)
    subst hr_eq; exact hrq rfl

private theorem card_W_star_le_umea
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {W₀ : Finset ℕ} {e_fn : ℕ → ℕ} {q₁ Q₀ : ℕ} (hq₁_p : q₁.Prime)
    (hQ₀ : max (2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1)
      ((4 * max 1 (K (1 / 12))) ^ 144) < (Q₀ : ℝ))
    (hspec : ∀ w ∈ W₀, w.Prime ∧ 3 ≤ w ∧ 1 ≤ e_fn w ∧
      ∃ β : ℕ, 1 ≤ β ∧ σ 1 (w ^ (2 * e_fn w)) = q₁ ^ β) :
    W₀.card ≤ max 2 Q₀ := by
  have hK12_pos : 0 < K (1 / 12) := (hABC (1 / 12) (by norm_num)).1
  have hK12_le : K (1 / 12) ≤ max 1 (K (1 / 12)) := le_max_right _ _
  by_cases hq1_ge : Q₀ ≤ q₁
  · have hσ_eq_q1 : ∀ w ∈ W₀, σ 1 (w ^ (2 * e_fn w)) = q₁ := fun w hw ↦ by
      obtain ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσw_eq⟩ := hspec w hw
      by_cases hβ2 : 2 ≤ β
      · exfalso
        have hq1_bd := (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hw_p hw_ge3 hq₁_p
          hew_pos hβ2 hσw_eq).2
        have hq1_lt : q₁ < Q₀ :=
          Nat.cast_lt.mp (lt_trans hq1_bd (lt_of_le_of_lt (le_max_left _ _) hQ₀))
        omega
      · have hβ_eq1 : β = 1 := by omega
        rwa [hβ_eq1, pow_one] at hσw_eq
    have hW₀_sub : W₀ ⊆ W₀.filter (fun w ↦ e_fn w = 1) ∪ W₀.filter (fun w ↦ 2 ≤ e_fn w) := by
      intro w hw
      have hew := (hspec w hw).2.2.1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : e_fn w = 1
      · exact Or.inl ⟨hw, h1⟩
      · exact Or.inr ⟨hw, by omega⟩
    have hcard1 : (W₀.filter (fun w ↦ e_fn w = 1)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hx0, hex1⟩
        rcases Finset.mem_filter.mp hy with ⟨hy0, hey1⟩
        have hxp := (hspec x hx0).1
        have hyp := (hspec y hy0).1
        have hσx : x ^ 2 + x + 1 = q₁ := by
          have h := hσ_eq_q1 x hx0
          rw [hex1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hxp] at h
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
          linarith
        have hσy : y ^ 2 + y + 1 = q₁ := by
          have h := hσ_eq_q1 y hy0
          rw [hey1, show 2 * 1 = 2 by decide, sigma_one_prime_pow hyp] at h
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
          linarith
        nlinarith
    have hcard2 : (W₀.filter (fun w ↦ 2 ≤ e_fn w)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hx0, hex2⟩
        rcases Finset.mem_filter.mp hy with ⟨hy0, hey2⟩
        obtain ⟨hxp, hx3, _, _⟩ := hspec x hx0
        obtain ⟨hyp, hy3, _, _⟩ := hspec y hy0
        have hσx := hσ_eq_q1 x hx0
        have hσy := hσ_eq_q1 y hy0
        by_contra hxy_ne
        rcases lt_trichotomy (e_fn x) (e_fn y) with hlt | heq | hgt
        · have hbd := (goormaghtigh_even_ge2_abc12 K hABC hxp hyp hx3 hy3 hex2 hlt hσx hσy).2
          have hq1_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 35 :=
            real_le_pow_umea (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
          have hM12_bd : (4 * K (1 / 12)) ^ 144 ≤ (4 * max 1 (K (1 / 12))) ^ 144 := by gcongr
          have : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hq1_le (lt_of_lt_of_le hbd hM12_bd))
            (lt_of_le_of_lt (le_max_right _ _) hQ₀))
          omega
        · rw [heq] at hσx
          rcases lt_or_gt_of_ne hxy_ne with h1 | h1
          · have := sigma_even_strictMono_base_umea (by omega) hxp hyp h1; omega
          · have := sigma_even_strictMono_base_umea (by omega) hyp hxp h1; omega
        · have hbd := (goormaghtigh_even_ge2_abc12 K hABC hyp hxp hy3 hx3 hey2 hgt hσy hσx).2
          have hq1_le : (q₁ : ℝ) ≤ (q₁ : ℝ) ^ 35 :=
            real_le_pow_umea (Nat.one_le_cast.mpr hq₁_p.one_le) (by decide)
          have hM12_bd : (4 * K (1 / 12)) ^ 144 ≤ (4 * max 1 (K (1 / 12))) ^ 144 := by gcongr
          have : q₁ < Q₀ := Nat.cast_lt.mp (lt_trans (lt_of_le_of_lt hq1_le (lt_of_lt_of_le hbd hM12_bd))
            (lt_of_le_of_lt (le_max_right _ _) hQ₀))
          omega
    have hle2 : W₀.card ≤ 2 := by
      calc W₀.card ≤ (W₀.filter (fun w ↦ e_fn w = 1) ∪ W₀.filter (fun w ↦ 2 ≤ e_fn w)).card :=
            Finset.card_le_card hW₀_sub
        _ ≤ (W₀.filter (fun w ↦ e_fn w = 1)).card + (W₀.filter (fun w ↦ 2 ≤ e_fn w)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hcard1 hcard2
    exact le_trans hle2 (le_max_left 2 Q₀)
  · have hq1_lt : q₁ < Q₀ := by omega
    have hsub_range : W₀ ⊆ Finset.range Q₀ := fun w hw ↦ by
      rw [Finset.mem_range]
      obtain ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσw_eq⟩ := hspec w hw
      by_cases hβ2 : 2 ≤ β
      · have hw_bd := (sigma_prime_pow_eq_prime_pow_ge2_abc48 K hABC hw_p hw_ge3 hq₁_p
          hew_pos hβ2 hσw_eq).1
        have hle_rhs : (max 1 (K (1 / 48))) ^ 144 * 2 ^ 49 + 1 ≤
            2 ^ 71 * (max 1 (K (1 / 48))) ^ 144 + 1 := by
          have h2le : (2 : ℝ) ^ 49 ≤ 2 ^ 71 := by norm_num
          have hM0 : (0 : ℝ) ≤ (max 1 (K (1 / 48))) ^ 144 := by positivity
          nlinarith
        exact Nat.cast_lt.mp (lt_trans (lt_of_lt_of_le hw_bd hle_rhs)
          (lt_of_le_of_lt (le_max_left _ _) hQ₀))
      · have hβ_eq1 : β = 1 := by omega
        rw [hβ_eq1, pow_one] at hσw_eq
        have hw_lt_σ : w < σ 1 (w ^ (2 * e_fn w)) :=
          lt_of_le_of_lt (by
            calc w = w ^ 1 := (pow_one w).symm
              _ ≤ w ^ (2 * e_fn w) := Nat.pow_le_pow_right hw_p.pos (by omega))
            (prime_pow_lt_sigma_umea hw_p (by omega))
        omega
    exact le_trans (le_trans (Finset.card_le_card hsub_range) (by rw [Finset.card_range]))
      (le_max_right 2 Q₀)

private def nielBound_umea (k : ℕ) : ℕ := 2 ^ (4 ^ k)

private theorem nielBound_mono_umea {a b : ℕ} (h : a ≤ b) :
    nielBound_umea a ≤ nielBound_umea b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

/-! ### Block 1 — Uniform Mordell Divisor-Chain Exponent-Bounding Miracle (`UniformMordell` ALONE) -/

/-- **Block 1.1 (Divisor-chain `τ`-bound and smooth exponent cap under Uniform Mordell ALONE)**:
assuming `UniformMordellHyperellipticTwistStmt` (ZERO `abc`, `GRH`, `JRB`, `Poly`):
1. For every `f ≥ 3` and `K : ℕ`, there exists `M : ℕ` such that for every OPN `P` with
   `omega P.index ≤ K` and every `q ∈ P.m.primeFactors` with `(2f + 1) ∣ (2 * v_q(m) + 1)`,
   `((2 * v_q(m) + 1) / (2f + 1)).divisors.card ≤ M`.
2. For every `K B : ℕ`, there exists `E_um : ℕ` such that for every OPN `P` with
   `omega P.index ≤ K` and every `q ∈ P.m.primeFactors` whose `2 * v_q(m) + 1` is `B`-smooth,
   `P.m.factorization q ≤ E_um`. -/
theorem opn_div_exp_tau_and_smooth_exp_cap_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) :
    (∀ f K : ℕ, 3 ≤ f → ∃ M : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        ∀ q ∈ P.m.primeFactors,
          (2 * f + 1) ∣ (2 * P.m.factorization q + 1) →
          ((2 * P.m.factorization q + 1) / (2 * f + 1)).divisors.card ≤ M) ∧
    (∀ K B : ℕ, ∃ E_um : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        ∀ q ∈ P.m.primeFactors,
          (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization q + 1) → ℓ ≤ B) →
          P.m.factorization q ≤ E_um) := by
  classical
  have htau : ∀ f K : ℕ, 3 ≤ f → ∃ M : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        ∀ q ∈ P.m.primeFactors,
          (2 * f + 1) ∣ (2 * P.m.factorization q + 1) →
          ((2 * P.m.factorization q + 1) / (2 * f + 1)).divisors.card ≤ M := by
    intro f K hf
    obtain ⟨c, hc2, hcurve⟩ := hUM f hf
    let W : ℕ := K + 1
    refine ⟨2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)),
      fun n _hodd _hperf P hωK q hq hdvd ↦ ?_⟩
    have hidx_pos : 0 < P.index := index_pos_umea P
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    let U : Finset ℕ := insert P.p P.index.primeFactors
    have hU_pr : ∀ r ∈ U, r.Prime := fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact P.hp_prime
      · exact Nat.prime_of_mem_primeFactors h
    have hU_card : U.card ≤ W := by
      rw [Finset.card_insert_of_notMem (euler_prime_not_mem_index_primeFactors_umea P)]
      exact Nat.add_le_add_right hωK 1
    obtain ⟨R, hR_mem, hR_card⟩ :=
      uniform_mordell_powerset_cover_umea hc2 hcurve hU_pr hU_card
    set L : ℕ := 2 * P.m.factorization q + 1
    set m₀ : ℕ := 2 * f + 1
    set Q : ℕ := L / m₀
    have hQm₀ : Q * m₀ = L := Nat.div_mul_cancel hdvd
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hQm₀; omega
    have himg_sub : Q.divisors.image (q ^ ·) ⊆ R := by
      intro x hx
      obtain ⟨t, ht_div, rfl⟩ := Finset.mem_image.mp hx
      have ht_dvd : t ∣ Q := (Nat.mem_divisors.mp ht_div).1
      set u : ℕ := Q / t
      have htu : t * u = Q := Nat.mul_div_cancel' ht_dvd
      have hL_eq : (t * m₀) * u = L := by
        calc (t * m₀) * u = (t * u) * m₀ := by ring
          _ = Q * m₀ := by rw [htu]
          _ = L := hQm₀
      set B_t : ℕ := ∑ j ∈ Finset.range m₀, (q ^ t) ^ j
      have hBt_dvd_σ : B_t ∣ σ 1 (q ^ (2 * P.m.factorization q)) := by
        rw [sigma_one_prime_pow hq_pr]
        change B_t ∣ ∑ i ∈ Finset.range L, q ^ i
        rw [← hL_eq, geom_sum_mid_factor_eq_umea]
        exact dvd_mul_left B_t _
      have hBt_pos : 0 < B_t :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos hq_pr.pos t) j) ⟨0, by simp [m₀]⟩
      obtain ⟨d, w, _, _, hdw_raw, hd_sf⟩ := Nat.sq_mul_squarefree_of_pos hBt_pos
      have hdw : d * w ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), (q ^ t) ^ j := by
        rw [mul_comm, hdw_raw]
      have hd_sub : d.primeFactors ⊆ U := fun r hr ↦ by
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hrd : r ∣ P.p ^ P.α * P.index :=
          dvd_trans (Nat.dvd_of_mem_primeFactors hr)
            (dvd_trans ⟨w ^ 2, hdw.symm⟩
              (dvd_trans hBt_dvd_σ (sigma_factor_dvd_sigma_m_sq_umea P hq)))
        rcases hr_pr.dvd_mul.mp hrd with hrpα | hridx
        · exact Finset.mem_insert.mpr
            (Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp (hr_pr.dvd_of_dvd_pow hrpα)))
        · exact Finset.mem_insert.mpr
            (Or.inr (Nat.mem_primeFactors.mpr ⟨hr_pr, hridx, hidx_pos.ne'⟩))
      exact hR_mem d (q ^ t) w (Nat.one_le_pow t q hq_pr.pos) hd_sf hd_sub hdw
    have hinj : Function.Injective (q ^ ·) := Nat.pow_right_injective hq_pr.two_le
    calc Q.divisors.card = (Q.divisors.image (q ^ ·)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ R.card := Finset.card_le_card himg_sub
      _ ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := hR_card
  refine ⟨htau, fun K B ↦ ?_⟩
  set Cset : Finset ℕ := oddSmoothCoverFinset B
  have hcov := odd_ge_seven_smooth_dvd_finite_cover B
  have hexM : ∀ m ∈ Cset, ∃ M_m : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        ∀ q ∈ P.m.primeFactors, m ∣ (2 * P.m.factorization q + 1) →
          ((2 * P.m.factorization q + 1) / m).divisors.card ≤ M_m := fun m hm ↦ by
    obtain ⟨hm_odd, hm7⟩ := hcov.1 m hm
    set f : ℕ := (m - 1) / 2
    have h2f1 : 2 * f + 1 = m := by rcases hm_odd with ⟨u, hu⟩; omega
    obtain ⟨M_m, hM_m⟩ := htau f K (by omega)
    exact ⟨M_m, fun n hodd hperf P hωK q hq hdvd ↦ h2f1 ▸ hM_m n hodd hperf P hωK q hq (h2f1.symm ▸ hdvd)⟩
  let Mfun : ℕ → ℕ := fun m ↦ if h : m ∈ Cset then Classical.choose (hexM m h) else 0
  set M_max : ℕ := Cset.sup Mfun
  set m_max : ℕ := Cset.sup id
  refine ⟨max 2 ((max 1 B) ^ (B * M_max) * m_max), fun n hodd hperf P hωK q hq hsm ↦ ?_⟩
  by_cases hlt7 : 2 * P.m.factorization q + 1 < 7
  · exact le_trans (by omega : P.m.factorization q ≤ 2) (le_max_left _ _)
  · obtain ⟨m, hm_C, hm_dvd⟩ :=
      hcov.2 (2 * P.m.factorization q + 1) ⟨P.m.factorization q, rfl⟩ (by omega) hsm
    set Q : ℕ := (2 * P.m.factorization q + 1) / m
    have hQm : Q * m = 2 * P.m.factorization q + 1 := Nat.div_mul_cancel hm_dvd
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hQm; omega
    have hQ_sm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → ℓ ≤ B := fun ℓ hℓ hℓQ ↦
      hsm ℓ hℓ (dvd_trans hℓQ ⟨m, hQm.symm⟩)
    have hQ_div : Q.divisors.card ≤ M_max := by
      have h1 : Q.divisors.card ≤ Mfun m := by
        dsimp only [Mfun]; rw [dite_eq_left hm_C]
        exact Classical.choose_spec (hexM m hm_C) n hodd hperf P hωK q hq hm_dvd
      exact h1.trans (Finset.le_sup (f := Mfun) hm_C)
    have hQ_le : Q ≤ (max 1 B) ^ (B * M_max) :=
      nat_le_of_smooth_and_divisors_card_le_umea hQ_pos hQ_sm hQ_div
    have hm_le : m ≤ m_max := Finset.le_sup (f := id) hm_C
    have h2e1_le : 2 * P.m.factorization q + 1 ≤ (max 1 B) ^ (B * M_max) * m_max := by
      rw [← hQm]; exact Nat.mul_le_mul hQ_le hm_le
    exact le_trans (by omega : P.m.factorization q ≤ (max 1 B) ^ (B * M_max) * m_max)
      (le_max_right _ _)

/-- **Block 1.2 (Uniform Euler exponent `P.α` cap under Uniform Mordell ALONE, ZERO `B_s`-smoothness)**:
assuming `UniformMordellHyperellipticTwistStmt` ALONE, for every `K_s B_k : ℕ`, there exists
`A_max : ℕ` such that every OPN `P` with `omega P.s ≤ K_s` and `B_k`-smooth `(P.α + 1) / 2`
satisfies `P.α ≤ A_max` (completely removing `B_s`-smoothness of `P.s`). -/
theorem opn_euler_alpha_cap_of_uniform_mordell
    (hUM : UniformMordellHyperellipticTwistStmt) :
    ∀ K_s B_k : ℕ, ∃ A_max : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.s ≤ K_s →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) →
        P.α ≤ A_max := by
  classical
  intro K_s B_k
  set Cset : Finset ℕ := oddSmoothCoverFinset B_k
  have hcov := odd_ge_seven_smooth_dvd_finite_cover B_k
  let W : ℕ := K_s + B_k
  have hexM : ∀ m₀ ∈ Cset, ∃ M_m : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.s ≤ K_s →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) →
        m₀ ∣ (P.α + 1) / 2 →
        (((P.α + 1) / 2) / m₀).divisors.card ≤ M_m := fun m₀ hm₀ ↦ by
    obtain ⟨hm₀_odd, hm₀7⟩ := hcov.1 m₀ hm₀
    set f : ℕ := (m₀ - 1) / 2
    have h2f1 : 2 * f + 1 = m₀ := by rcases hm₀_odd with ⟨u, hu⟩; omega
    obtain ⟨c, hc2, hcurve⟩ := hUM f (by omega)
    refine ⟨2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)),
      fun n _hodd _hperf P hωs hk_sm hm₀_dvd ↦ ?_⟩
    set k : ℕ := (P.α + 1) / 2
    have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
    have hk_pos : 0 < k := by have := P.hα4; omega
    have hk7 : 7 ≤ k := le_trans hm₀7 (Nat.le_of_dvd hk_pos hm₀_dvd)
    have hα5 : 5 ≤ P.α := by omega
    obtain ⟨_, _, _, sA, sB, x, _, _, _, hx_pos, _, hsA_sf, _, _, _, _, _,
        hs_eq, _, hσA, _, _, _, _, _, _, _⟩ := alpha_ge_five_s_half_factorization n P hα5
    have hsA_dvd_s : sA ∣ P.s := ⟨sB, hs_eq⟩
    let U : Finset ℕ := P.s.primeFactors ∪ (Finset.Icc 2 B_k).filter Nat.Prime
    have hU_pr : ∀ r ∈ U, r.Prime := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with h1 | h2
      · exact Nat.prime_of_mem_primeFactors h1
      · exact (Finset.mem_filter.mp h2).2
    have hU_card : U.card ≤ W := by
      have hfilt : ((Finset.Icc 2 B_k).filter Nat.Prime).card ≤ B_k := by
        calc ((Finset.Icc 2 B_k).filter Nat.Prime).card
            ≤ (Finset.Icc 2 B_k).card := Finset.card_filter_le _ _
          _ = B_k + 1 - 2 := Nat.card_Icc 2 B_k
          _ ≤ B_k := by omega
      calc U.card ≤ P.s.primeFactors.card + ((Finset.Icc 2 B_k).filter Nat.Prime).card :=
            Finset.card_union_le _ _
        _ ≤ K_s + B_k := Nat.add_le_add hωs hfilt
    obtain ⟨R, hR_mem, hR_card⟩ :=
      uniform_mordell_powerset_cover_umea hc2 hcurve hU_pr hU_card
    set Q : ℕ := k / m₀
    have hQm₀ : Q * m₀ = k := Nat.div_mul_cancel hm₀_dvd
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hQm₀; omega
    have himg_sub : Q.divisors.image (P.p ^ ·) ⊆ R := by
      intro z hz
      obtain ⟨t, ht_div, rfl⟩ := Finset.mem_image.mp hz
      have ht_dvd : t ∣ Q := (Nat.mem_divisors.mp ht_div).1
      have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd hQ_pos
      set u : ℕ := Q / t
      have htu : t * u = Q := Nat.mul_div_cancel' ht_dvd
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at htu; omega
      have hk_fac : (t * m₀) * u = k := by
        calc (t * m₀) * u = (t * u) * m₀ := by ring
          _ = Q * m₀ := by rw [htu]
          _ = k := hQm₀
      set A₁ : ℕ := ∑ i ∈ Finset.range t, P.p ^ i
      set B_t : ℕ := ∑ j ∈ Finset.range m₀, (P.p ^ t) ^ j
      set A₂ : ℕ := ∑ j ∈ Finset.range u, (P.p ^ (t * m₀)) ^ j
      have hAB : (A₁ * A₂) * B_t = sA * x ^ 2 := by
        rw [← hσA, sigma_one_prime_pow P.hp_prime, Nat.sub_add_cancel hk_pos, ← hk_fac,
          geom_sum_mid_factor_eq_umea]
      have hA₁_pos : 0 < A₁ :=
        Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, Finset.mem_range.mpr ht_pos⟩
      have hA₂_pos : 0 < A₂ :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos P.hp_prime.pos _) j)
          ⟨0, Finset.mem_range.mpr hu_pos⟩
      have hBt_pos : 0 < B_t :=
        Finset.sum_pos (fun j _ ↦ pow_pos (pow_pos P.hp_prime.pos t) j)
          ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hgcd1 : Nat.gcd A₁ B_t ∣ m₀ := gcd_geom_sum_mul_dvd_umea P.hp_prime.one_le ht_pos
      have hgcd2 : Nat.gcd A₂ B_t ∣ u := by
        have htm_pos : 1 ≤ t * m₀ := Nat.mul_pos ht_pos (by omega)
        have hraw : Nat.gcd (A₁ * B_t) A₂ ∣ u := by
          have h := gcd_geom_sum_mul_dvd_umea (p := P.p) (t := t * m₀) (m := u)
            P.hp_prime.one_le htm_pos
          rwa [geom_sum_range_mul_nat P.p t m₀] at h
        have hdvd_g : Nat.gcd A₂ B_t ∣ Nat.gcd (A₁ * B_t) A₂ :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right A₂ B_t) (dvd_mul_left B_t A₁))
            (Nat.gcd_dvd_left A₂ B_t)
        exact dvd_trans hdvd_g hraw
      have hgcd_k : Nat.gcd (A₁ * A₂) B_t ∣ k := by
        have hmul_g : Nat.gcd (A₁ * A₂) B_t ∣ m₀ * u :=
          dvd_trans (gcd_mul_left_dvd_mul_gcd_umea A₁ A₂ B_t) (mul_dvd_mul hgcd1 hgcd2)
        have hmu_k : m₀ * u ∣ k := ⟨t, by rw [← hk_fac]; ring⟩
        exact dvd_trans hmul_g hmu_k
      obtain ⟨s₁, z₁, _, _, hs₁_sf, hBt_eq, hs₁_dvd⟩ :=
        squarefree_mul_split_of_gcd_dvd_umea (Nat.mul_pos hA₁_pos hA₂_pos) hBt_pos hsA_sf hx_pos
          hgcd_k hAB
      have hs₁_sub : s₁.primeFactors ⊆ U := fun r hr ↦ by
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_mul : r ∣ k * P.s :=
          dvd_trans (Nat.dvd_of_mem_primeFactors hr) (dvd_trans hs₁_dvd (mul_dvd_mul_left k hsA_dvd_s))
        rcases hr_pr.dvd_mul.mp hr_mul with hrk | hrs
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pr.two_le, hk_sm r hr_pr hrk⟩, hr_pr⟩)
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hr_pr, hrs, P.hs_pos.ne'⟩)
      have hBt_eq' : s₁ * z₁ ^ 2 = ∑ j ∈ Finset.range (2 * f + 1), (P.p ^ t) ^ j := by
        rw [← hBt_eq]; dsimp only [B_t]; rw [h2f1]
      exact hR_mem s₁ (P.p ^ t) z₁ (Nat.one_le_pow t P.p P.hp_prime.pos) hs₁_sf hs₁_sub hBt_eq'
    have hinj : Function.Injective (P.p ^ ·) := Nat.pow_right_injective P.hp_prime.two_le
    calc Q.divisors.card = (Q.divisors.image (P.p ^ ·)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ R.card := Finset.card_le_card himg_sub
      _ ≤ 2 ^ W * c ^ (1 + 2 * (f - 1) * (3 + omega (2 * f + 1) + W)) := hR_card
  let Mfun : ℕ → ℕ := fun m ↦ if h : m ∈ Cset then Classical.choose (hexM m h) else 0
  set M_max : ℕ := Cset.sup Mfun
  set m_max : ℕ := Cset.sup id
  refine ⟨max 11 (2 * ((max 1 B_k) ^ (B_k * M_max) * m_max)), fun n hodd hperf P hωs hk_sm ↦ ?_⟩
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by have := P.hα4; omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  by_cases hlt7 : k < 7
  · exact le_trans (by omega : P.α ≤ 11) (le_max_left _ _)
  · obtain ⟨m₀, hm₀_C, hm₀_dvd⟩ := hcov.2 k hk_odd (by omega) hk_sm
    set Q : ℕ := k / m₀
    have hQm₀ : Q * m₀ = k := Nat.div_mul_cancel hm₀_dvd
    have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hQm₀; omega
    have hQ_sm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Q → ℓ ≤ B_k := fun ℓ hℓ hℓQ ↦
      hk_sm ℓ hℓ (dvd_trans hℓQ ⟨m₀, hQm₀.symm⟩)
    have hQ_div : Q.divisors.card ≤ M_max := by
      have h1 : Q.divisors.card ≤ Mfun m₀ := by
        dsimp only [Mfun]; rw [dite_eq_left hm₀_C]
        exact Classical.choose_spec (hexM m₀ hm₀_C) n hodd hperf P hωs hk_sm hm₀_dvd
      exact h1.trans (Finset.le_sup (f := Mfun) hm₀_C)
    have hQ_le : Q ≤ (max 1 B_k) ^ (B_k * M_max) :=
      nat_le_of_smooth_and_divisors_card_le_umea hQ_pos hQ_sm hQ_div
    have hm₀_le : m₀ ≤ m_max := Finset.le_sup (f := id) hm₀_C
    have hk_le : k ≤ (max 1 B_k) ^ (B_k * M_max) * m_max := by
      rw [← hQm₀]; exact Nat.mul_le_mul hQ_le hm₀_le
    exact le_trans (by omega : P.α ≤ 2 * ((max 1 B_k) ^ (B_k * M_max) * m_max))
      (le_max_right _ _)

/-! ### Block 2 — All-`α`, All-`K`, Zero-`M`, Zero-`Poly` Effective Finiteness -/

/-- **Block 2.1 (All-`α` Nuclear Bounded Non-Star Index-Sum Closure — `EffectiveABC` ALONE)**:
generalizes `lock_c_general_k_bounded_non_star_index_sum_closed_of_abc` from `P.α = 1` to ALL
`P.α ≤ A_max`, using `EffectiveABCConjectureStmt K_abc` ALONE (ZERO `UniformMordell`, ZERO `GRH`,
ZERO `Poly`, ZERO `JRB`). -/
theorem opn_all_alpha_bounded_non_star_index_sum_closed_of_abc
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    ∀ K A_max S_idx : ℕ, ∃ N_bd : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α ≤ A_max → omega P.index ≤ K →
        (∃ q_star : ℕ, ∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r ≤ S_idx) →
        n < N_bd := by
  classical
  intro K A_max S_idx
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt
    (max (2 ^ 71 * (max 1 (K_abc (1 / 48))) ^ 144 + 1) ((4 * max 1 (K_abc (1 / 12))) ^ 144))
  refine ⟨nielBound_umea (K + 1 + A_max + S_idx + max 2 Q₀),
    fun n hodd hperf P hα_le hωK ⟨q_star, hsum_le⟩ ↦ ?_⟩
  have hidx_pos : 0 < P.index := index_pos_umea P
  have hm_pos : 0 < P.m := m_pos_umea P
  have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  let W : Finset ℕ := P.m.primeFactors \ P.index.primeFactors
  let S_er : Finset ℕ := P.index.primeFactors.erase q_star
  let W_p : Finset ℕ := W.filter (fun w ↦ P.p ∣ σ 1 (w ^ (2 * P.m.factorization w)))
  let W_other : Finset ℕ :=
    W.filter (fun w ↦ ∃ r ∈ S_er, r ∣ σ 1 (w ^ (2 * P.m.factorization w)))
  let W_star : Finset ℕ :=
    W.filter (fun w ↦ ¬ (P.p ∣ σ 1 (w ^ (2 * P.m.factorization w))) ∧
      ∀ r ∈ S_er, ¬ (r ∣ σ 1 (w ^ (2 * P.m.factorization w))))
  have hW_sub : W ⊆ W_p ∪ (W_other ∪ W_star) := fun w hw ↦ by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases hp : P.p ∣ σ 1 (w ^ (2 * P.m.factorization w))
    · exact Or.inl ⟨hw, hp⟩
    · by_cases ho : ∃ r ∈ S_er, r ∣ σ 1 (w ^ (2 * P.m.factorization w))
      · exact Or.inr (Or.inl ⟨hw, ho⟩)
      · push Not at ho; exact Or.inr (Or.inr ⟨hw, hp, ho⟩)
  -- Step 1: `W_p.card ≤ P.α ≤ A_max`.
  have hW_p_le : W_p.card ≤ A_max := by
    have hWp_sub : W_p ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
    have hprod_dvd : (∏ w ∈ W_p, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.p ^ P.α * P.index :=
      prod_sigma_subset_dvd_p_pow_mul_index_umea P hWp_sub
    have hprod_pos : ∀ w ∈ W_p, 0 < σ 1 (w ^ (2 * P.m.factorization w)) := fun w hw ↦
      sigma_prime_pow_pos_umea (Nat.prime_of_mem_primeFactors (hWp_sub hw)) _
    have hfac_p : (P.p ^ P.α * P.index).factorization P.p = P.α := by
      rw [Nat.factorization_mul hpα_ne hidx_pos.ne', add_apply,
        P.hp_prime.factorization_pow, Finsupp.single_eq_same]
      have h0 : P.index.factorization P.p = 0 := by
        by_contra hne
        exact euler_prime_not_mem_index_primeFactors_umea P
          (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      omega
    have hle_α : W_p.card ≤ P.α := by
      calc W_p.card = ∑ _w ∈ W_p, 1 := Finset.card_eq_sum_ones W_p
        _ ≤ ∑ w ∈ W_p, (σ 1 (w ^ (2 * P.m.factorization w))).factorization P.p :=
            Finset.sum_le_sum fun w hw ↦
              (P.hp_prime.dvd_iff_one_le_factorization (hprod_pos w hw).ne').mp
                (Finset.mem_filter.mp hw).2
        _ = (∏ w ∈ W_p, σ 1 (w ^ (2 * P.m.factorization w))).factorization P.p :=
            (factorization_finset_prod_umea W_p _ P.p hprod_pos).symm
        _ ≤ (P.p ^ P.α * P.index).factorization P.p :=
            (Nat.factorization_le_iff_dvd (Finset.prod_pos hprod_pos).ne'
              (mul_ne_zero hpα_ne hidx_pos.ne')).mpr hprod_dvd P.p
        _ = P.α := hfac_p
    exact hle_α.trans hα_le
  -- Step 2: `W_other.card ≤ S_idx`.
  have hW_other_le : W_other.card ≤ S_idx := by
    have hWo_sub : W_other ⊆ P.m.primeFactors :=
      Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
    have hprod_dvd : (∏ w ∈ W_other, σ 1 (w ^ (2 * P.m.factorization w))) ∣ P.p ^ P.α * P.index :=
      prod_sigma_subset_dvd_p_pow_mul_index_umea P hWo_sub
    have hprod_pos : ∀ w ∈ W_other, 0 < σ 1 (w ^ (2 * P.m.factorization w)) := fun w hw ↦
      sigma_prime_pow_pos_umea (Nat.prime_of_mem_primeFactors (hWo_sub hw)) _
    have hfac_r : ∀ r ∈ S_er, (P.p ^ P.α * P.index).factorization r = P.index.factorization r := by
      intro r hr
      have hr_idx : r ∈ P.index.primeFactors := Finset.mem_of_mem_erase hr
      have hr_ne_p : r ≠ P.p := fun h ↦ euler_prime_not_mem_index_primeFactors_umea P (h ▸ hr_idx)
      rw [Nat.factorization_mul hpα_ne hidx_pos.ne', add_apply,
        P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hr_ne_p, zero_add]
    calc W_other.card = ∑ _w ∈ W_other, 1 := Finset.card_eq_sum_ones W_other
      _ ≤ ∑ w ∈ W_other, ∑ r ∈ S_er, (σ 1 (w ^ (2 * P.m.factorization w))).factorization r := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          obtain ⟨r, hr_Ser, hr_dvd⟩ := (Finset.mem_filter.mp hw).2
          have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_Ser)
          have h1 : 1 ≤ (σ 1 (w ^ (2 * P.m.factorization w))).factorization r :=
            (hr_p.dvd_iff_one_le_factorization (hprod_pos w hw).ne').mp hr_dvd
          exact le_trans h1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr_Ser)
      _ = ∑ r ∈ S_er, ∑ w ∈ W_other, (σ 1 (w ^ (2 * P.m.factorization w))).factorization r :=
          Finset.sum_comm
      _ ≤ ∑ r ∈ S_er, P.index.factorization r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [← factorization_finset_prod_umea W_other _ r hprod_pos, ← hfac_r r hr]
          exact (Nat.factorization_le_iff_dvd (Finset.prod_pos hprod_pos).ne'
            (mul_ne_zero hpα_ne hidx_pos.ne')).mpr hprod_dvd r
      _ ≤ S_idx := hsum_le
  -- Step 3: `W_star.card ≤ max 2 Q₀`.
  have hW_star_le : W_star.card ≤ max 2 Q₀ := by
    by_cases hqs_mem : q_star ∈ P.index.primeFactors
    · have hqs_p : q_star.Prime := Nat.prime_of_mem_primeFactors hqs_mem
      exact card_W_star_le_umea K_abc hABC (e_fn := fun w ↦ P.m.factorization w) hqs_p hQ₀ fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hw_W, hno_p, hno_other⟩
        rcases Finset.mem_sdiff.mp hw_W with ⟨hw_m, _⟩
        have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m
        have hw_ge3 : 3 ≤ w := prime_ge3_of_mem_m_umea hodd P hw_m
        have hew_pos : 1 ≤ P.m.factorization w :=
          (hw_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_m)
        have hσ_pos := sigma_prime_pow_pos_umea hw_p (2 * P.m.factorization w)
        have hσ_eq : σ 1 (w ^ (2 * P.m.factorization w)) =
            q_star ^ (σ 1 (w ^ (2 * P.m.factorization w))).factorization q_star :=
          eq_prime_pow_of_only_prime_dvd_umea hσ_pos hqs_p fun r hr hrσ ↦ by
            have hrd := dvd_trans hrσ (sigma_factor_dvd_sigma_m_sq_umea P hw_m)
            rcases hr.dvd_mul.mp hrd with hrpα | hridx
            · exfalso
              have hr_eq : r = P.p :=
                (Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrpα)
              exact hno_p (hr_eq ▸ hrσ)
            · by_contra hne
              have hr_d : r ∈ P.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hr, hridx, hidx_pos.ne'⟩
              exact hno_other r (Finset.mem_erase.mpr ⟨hne, hr_d⟩) hrσ
        set β : ℕ := (σ 1 (w ^ (2 * P.m.factorization w))).factorization q_star
        have hβ1 : 1 ≤ β := by
          by_contra h0
          have hβz : β = 0 := by omega
          change σ 1 (w ^ (2 * P.m.factorization w)) = q_star ^ β at hσ_eq
          rw [hβz, pow_zero] at hσ_eq
          have hlt := prime_pow_lt_sigma_umea hw_p (by omega : 1 ≤ 2 * P.m.factorization w)
          have h1 := Nat.one_le_pow (2 * P.m.factorization w) w hw_p.pos
          omega
        exact ⟨hw_p, hw_ge3, hew_pos, β, hβ1, hσ_eq⟩
    · have hW_star_empty : W_star = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
        rcases Finset.mem_filter.mp hw with ⟨hw_W, hno_p, hno_other⟩
        rcases Finset.mem_sdiff.mp hw_W with ⟨hw_m, _⟩
        have hw_p : w.Prime := Nat.prime_of_mem_primeFactors hw_m
        have hew_pos : 1 ≤ P.m.factorization w :=
          (hw_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hw_m)
        have hσ_gt1 : 1 < σ 1 (w ^ (2 * P.m.factorization w)) :=
          lt_of_le_of_lt (Nat.one_le_pow _ _ hw_p.pos)
            (prime_pow_lt_sigma_umea hw_p (by omega : 1 ≤ 2 * P.m.factorization w))
        set r : ℕ := (σ 1 (w ^ (2 * P.m.factorization w))).minFac
        have hr_p : r.Prime := Nat.minFac_prime (by omega)
        have hrσ : r ∣ σ 1 (w ^ (2 * P.m.factorization w)) := Nat.minFac_dvd _
        have hrd := dvd_trans hrσ (sigma_factor_dvd_sigma_m_sq_umea P hw_m)
        rcases hr_p.dvd_mul.mp hrd with hrpα | hridx
        · have hr_eq : r = P.p :=
            (Nat.prime_dvd_prime_iff_eq hr_p P.hp_prime).mp (hr_p.dvd_of_dvd_pow hrpα)
          exact hno_p (hr_eq ▸ hrσ)
        · have hr_d : r ∈ P.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr_p, hridx, hidx_pos.ne'⟩
          have hr_ne : r ≠ q_star := fun heq ↦ hqs_mem (heq ▸ hr_d)
          exact hno_other r (Finset.mem_erase.mpr ⟨hr_ne, hr_d⟩) hrσ
      rw [hW_star_empty, Finset.card_empty]
      exact Nat.zero_le _
  -- Step 4: `omega n ≤ K + 1 + A_max + S_idx + max 2 Q₀` ⇒ Nielsen upper bound.
  have hW_le : W.card ≤ A_max + S_idx + max 2 Q₀ := by
    calc W.card ≤ (W_p ∪ (W_other ∪ W_star)).card := Finset.card_le_card hW_sub
      _ ≤ W_p.card + (W_other ∪ W_star).card := Finset.card_union_le _ _
      _ ≤ W_p.card + (W_other.card + W_star.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ A_max + (S_idx + max 2 Q₀) :=
          Nat.add_le_add hW_p_le (Nat.add_le_add hW_other_le hW_star_le)
      _ = A_max + S_idx + max 2 Q₀ := by ring
  have hω_n_le : omega n ≤ K + 1 + A_max + S_idx + max 2 Q₀ := by
    have hm_sub : P.m.primeFactors ⊆ P.index.primeFactors ∪ W := fun w hw ↦ by
      by_cases hmem : w ∈ P.index.primeFactors
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
    have hm_le : P.m.primeFactors.card ≤ K + A_max + S_idx + max 2 Q₀ := by
      unfold omega at hωK
      calc P.m.primeFactors.card ≤ (P.index.primeFactors ∪ W).card := Finset.card_le_card hm_sub
        _ ≤ P.index.primeFactors.card + W.card := Finset.card_union_le _ _
        _ ≤ K + (A_max + S_idx + max 2 Q₀) := Nat.add_le_add hωK hW_le
        _ = K + A_max + S_idx + max 2 Q₀ := by ring
    rw [omega_n_eq_card_m_add_one_umea P]
    omega
  exact lt_of_lt_of_le (nielsen_upper_bound n hodd hperf) (nielBound_mono_umea hω_n_le)

/-- **Block 2.2 (All-`α`, All-`K`, Zero-`M`, One-Exception Smooth-Index Closure — `EffectiveABC + UniformMordell`)**:
completely eliminates the `#{q ∣ m : v_q ≤ 2} ≤ M` hypothesis and all constraints outside
`P.index`, across ALL `P.α ≥ 1` and ALL `K`, allowing one arbitrary exceptional prime
`q_star ∈ P.index.primeFactors`. -/
theorem opn_all_alpha_smooth_index_zero_M_closed_of_abc_uniform_mordell
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc)
    (hUM : UniformMordellHyperellipticTwistStmt) :
    ∀ K B B_k : ℕ, ∃ N_bd : ℕ,
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) →
        (∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
          ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) →
        n < N_bd) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        omega P.index ≤ K ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) ∧
        ∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
          ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B}.Finite := by
  intro K B B_k
  obtain ⟨A_max, hA_max⟩ := opn_euler_alpha_cap_of_uniform_mordell hUM K B_k
  obtain ⟨E_um, hE_um⟩ := (opn_div_exp_tau_and_smooth_exp_cap_of_uniform_mordell hUM).2 K B
  obtain ⟨N_bd, hN_bd⟩ :=
    opn_all_alpha_bounded_non_star_index_sum_closed_of_abc K_abc hABC K A_max (2 * K * E_um)
  have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      omega P.index ≤ K →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) →
      (∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) →
      n < N_bd := by
    intro n hodd hperf P hωK hBk ⟨q_star, hsm_r⟩
    have hα_le : P.α ≤ A_max :=
      hA_max n hodd hperf P ((omega_s_le_omega_index_umea P).trans hωK) hBk
    refine hN_bd n hodd hperf P hα_le hωK ⟨q_star, ?_⟩
    have hcard_le : (P.index.primeFactors.erase q_star).card ≤ K :=
      le_trans Finset.card_erase_le hωK
    calc ∑ r ∈ P.index.primeFactors.erase q_star, P.index.factorization r
        ≤ ∑ _r ∈ P.index.primeFactors.erase q_star, (2 * E_um) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_d : r ∈ P.index.primeFactors := Finset.mem_of_mem_erase hr
          have hr_ne : r ≠ q_star := Finset.ne_of_mem_erase hr
          have hr_m : r ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_umea P hr_d).1
          have hfac_r : P.m.factorization r ≤ E_um :=
            hE_um n hodd hperf P hωK r hr_m (hsm_r r hr_d hr_ne)
          exact le_trans (index_fac_le_two_mul_m_fac_umea P r) (Nat.mul_le_mul_left 2 hfac_r)
      _ = (P.index.primeFactors.erase q_star).card * (2 * E_um) := by rw [Finset.sum_const]; rfl
      _ ≤ K * (2 * E_um) := Nat.mul_le_mul_right _ hcard_le
      _ = 2 * K * E_um := by ring
  refine ⟨N_bd, hbound, (Set.finite_Iio_nat N_bd).subset ?_⟩
  rintro n ⟨hodd, hperf, P, hωK, hBk, hqs⟩
  exact hbound n hodd hperf P hωK hBk hqs

/-- **Block 2.3 (Hybrid GRH-Littlewood / Smooth-Index Zero-`M` Closure — `EffectiveABC + UniformMordell + GRH-Littlewood`)**:
all-`α`, all-`K`, zero-`M`, one-exception effective finiteness where `(P.α + 1) / 2` is EITHER
`B_k`-smooth OR has bounded squarefree imaginary-quadratic discriminant `d_A ≤ D_A`, and every
non-star `r ∈ P.index.primeFactors` has `2 * v_r(m) + 1` EITHER `B`-smooth OR `d_r ≤ D`. -/
theorem opn_all_alpha_littlewood_or_smooth_index_zero_M_closed
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc)
    (hUM : UniformMordellHyperellipticTwistStmt)
    (hGL : ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∀ K B B_k D D_A : ℕ, ∃ N_bd : ℕ,
      (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        omega P.index ≤ K →
        ((∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) ∨
          ∃ d_A w_A : ℕ, 0 < d_A ∧ Squarefree d_A ∧ d_A ≤ D_A ∧
            P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2) →
        (∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
          (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) ∨
          ∃ d_r w_r : ℕ, 0 < d_r ∧ Squarefree d_r ∧ d_r ≤ D ∧
            r ^ (2 * P.m.factorization r + 1) = 1 + d_r * w_r ^ 2) →
        n < N_bd) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        omega P.index ≤ K ∧
        ((∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) ∨
          ∃ d_A w_A : ℕ, 0 < d_A ∧ Squarefree d_A ∧ d_A ≤ D_A ∧
            P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2) ∧
        ∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
          (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) ∨
          ∃ d_r w_r : ℕ, 0 < d_r ∧ Squarefree d_r ∧ d_r ≤ D ∧
            r ^ (2 * P.m.factorization r + 1) = 1 + d_r * w_r ^ 2}.Finite := by
  intro K B B_k D D_A
  obtain ⟨C, _, _, _, _, hEulerD, hNonEulerD⟩ :=
    opn_grh_littlewood_loglog_and_near_quad_growth hGL
  set B_k_eff : ℕ :=
    max B_k (⌈2 * C * Real.sqrt (D_A : ℝ) * Real.log (Real.log ((4 * D_A + 16 : ℕ) : ℝ))⌉₊ + 1)
  set B_eff : ℕ :=
    max B (max 5 ⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊)
  obtain ⟨N_bd, hN_bd, _⟩ :=
    opn_all_alpha_smooth_index_zero_M_closed_of_abc_uniform_mordell K_abc hABC hUM K B_eff B_k_eff
  have hbound : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      omega P.index ≤ K →
      ((∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k) ∨
        ∃ d_A w_A : ℕ, 0 < d_A ∧ Squarefree d_A ∧ d_A ≤ D_A ∧
          P.p ^ ((P.α + 1) / 2) = 1 + d_A * w_A ^ 2) →
      (∃ q_star : ℕ, ∀ r ∈ P.index.primeFactors, r ≠ q_star →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) ∨
        ∃ d_r w_r : ℕ, 0 < d_r ∧ Squarefree d_r ∧ d_r ≤ D ∧
          r ^ (2 * P.m.factorization r + 1) = 1 + d_r * w_r ^ 2) →
      n < N_bd := by
    intro n hodd hperf P hωK hEulerCond ⟨q_star, hNonEulerCond⟩
    have hBk_eff : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ B_k_eff := by
      rcases hEulerCond with hsm_k | ⟨d_A, w_A, hd_A, _, hd_le, heq⟩
      · exact fun ℓ hℓ hℓk ↦ (hsm_k ℓ hℓ hℓk).trans (le_max_left _ _)
      · intro ℓ hℓ hℓk
        by_cases hα5 : 5 ≤ P.α
        · have hbd := hEulerD n D_A d_A w_A P hα5 hd_A hd_le heq
          have hceil : (P.α : ℝ) ≤
              (⌈2 * C * Real.sqrt (D_A : ℝ) * Real.log (Real.log ((4 * D_A + 16 : ℕ) : ℝ))⌉₊ : ℝ) :=
            hbd.trans (Nat.le_ceil _)
          have hα_nat : P.α ≤
              ⌈2 * C * Real.sqrt (D_A : ℝ) * Real.log (Real.log ((4 * D_A + 16 : ℕ) : ℝ))⌉₊ := by
            exact_mod_cast hceil
          have hℓ_le_k : ℓ ≤ (P.α + 1) / 2 := Nat.le_of_dvd (by have := P.hα4; omega) hℓk
          exact le_trans (by omega : ℓ ≤
              ⌈2 * C * Real.sqrt (D_A : ℝ) * Real.log (Real.log ((4 * D_A + 16 : ℕ) : ℝ))⌉₊ + 1)
            (le_max_right _ _)
        · have hk1 : (P.α + 1) / 2 = 1 := by have := P.hα4; omega
          rw [hk1] at hℓk
          exact absurd hℓk hℓ.not_dvd_one
    refine hN_bd n hodd hperf P hωK hBk_eff ⟨q_star, fun r hr_d hr_ne ℓ hℓ hℓr ↦ ?_⟩
    rcases hNonEulerCond r hr_d hr_ne with hsm_r | ⟨d_r, w_r, hd_r, _, hd_le, heq⟩
    · exact (hsm_r ℓ hℓ hℓr).trans (le_max_left _ _)
    · by_cases h32 : r = 3 ∧ P.m.factorization r = 2
      · have h5 : 2 * P.m.factorization r + 1 = 5 := by omega
        have hℓ5 : ℓ ≤ 5 := Nat.le_of_dvd (by decide) (h5 ▸ hℓr)
        exact le_trans hℓ5 (le_trans (le_max_left _ _) (le_max_right _ _))
      · have hr_m : r ∈ P.m.primeFactors := (prime_mem_m_of_mem_index_umea P hr_d).1
        have hbd := (hNonEulerD n D r d_r w_r P hr_m h32 hd_r hd_le heq).1
        have hceil : ((2 * P.m.factorization r + 1 : ℕ) : ℝ) ≤
            (⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊ : ℝ) :=
          hbd.trans (Nat.le_ceil _)
        have hnat : 2 * P.m.factorization r + 1 ≤
            ⌈C * Real.sqrt (D : ℝ) * Real.log (Real.log ((4 * D + 16 : ℕ) : ℝ))⌉₊ := by
          exact_mod_cast hceil
        exact le_trans (Nat.le_of_dvd (by omega) hℓr)
          (le_trans hnat (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨N_bd, hbound, (Set.finite_Iio_nat N_bd).subset ?_⟩
  rintro n ⟨hodd, hperf, P, hωK, hEulerCond, hNonEulerCond⟩
  exact hbound n hodd hperf P hωK hEulerCond hNonEulerCond

/-- **Block 2.4a (Lock C `ω(d) = 4` Dual Non-Smooth Forcing — `EffectiveABC + UniformMordell`)**:
for every `B : ℕ`, above an effective `N_bd`, every `P.α = 1, omega P.index = 4` OPN has TWO
distinct primes `a, b ∈ P.index.primeFactors` (`a ≠ b`) whose `2 * v_a(m) + 1` and
`2 * v_b(m) + 1` BOTH have prime divisors `> B`. -/
theorem lock_c_omega_four_dual_nonsmooth_forcing_of_abc_uniform_mordell
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc)
    (hUM : UniformMordellHyperellipticTwistStmt) :
    ∀ B : ℕ, ∃ N_bd : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 4 → N_bd ≤ n →
        ∃ a ∈ P.index.primeFactors, ∃ b ∈ P.index.primeFactors, a ≠ b ∧
          (∃ ℓa : ℕ, ℓa.Prime ∧ ℓa ∣ (2 * P.m.factorization a + 1) ∧ B < ℓa) ∧
          (∃ ℓb : ℕ, ℓb.Prime ∧ ℓb ∣ (2 * P.m.factorization b + 1) ∧ B < ℓb) := by
  intro B
  obtain ⟨N_bd, hN_bd, _⟩ :=
    opn_all_alpha_smooth_index_zero_M_closed_of_abc_uniform_mordell K_abc hABC hUM 4 B 1
  refine ⟨N_bd, fun n hodd hperf P hα1 hω4 hN_le ↦ ?_⟩
  have hBk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ 1 := fun ℓ hℓ hℓk ↦ by
    rw [hα1] at hℓk
    exact absurd hℓk hℓ.not_dvd_one
  have hno_star : ∀ q_star : ℕ,
      ∃ r ∈ P.index.primeFactors, r ≠ q_star ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ (2 * P.m.factorization r + 1) ∧ B < ℓ := fun q_star ↦ by
    by_contra h
    push Not at h
    have hlt := hN_bd n hodd hperf P (le_of_eq hω4) hBk ⟨q_star, h⟩
    omega
  obtain ⟨a, ha_d, _, hℓa⟩ := hno_star 0
  obtain ⟨b, hb_d, hba, hℓb⟩ := hno_star a
  exact ⟨a, ha_d, b, hb_d, hba.symm, hℓa, hℓb⟩

/-- **Block 2.4b (Corollary under `+ GRH-Littlewood`: Dual Non-Smooth & Large-Discriminant Forcing)**:
for every `B D : ℕ`, above an effective `N_bd`, every `P.α = 1, omega P.index = 4` OPN has TWO
distinct primes `a, b ∈ P.index.primeFactors` (`a ≠ b`) that BOTH have prime factors `> B` of
`2 * v(m) + 1` AND have squarefree imaginary-quadratic discriminants `> D`. -/
theorem lock_c_omega_four_dual_nonsmooth_and_large_disc_forcing_of_grh
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc)
    (hUM : UniformMordellHyperellipticTwistStmt)
    (hGL : ExplicitGRHLittlewoodClassNumberStmt imagQuadClassNumber) :
    ∀ B D : ℕ, ∃ N_bd : ℕ,
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 4 → N_bd ≤ n →
        ∃ a ∈ P.index.primeFactors, ∃ b ∈ P.index.primeFactors, a ≠ b ∧
          ((∃ ℓa : ℕ, ℓa.Prime ∧ ℓa ∣ (2 * P.m.factorization a + 1) ∧ B < ℓa) ∧
            ∀ d_a w_a : ℕ, 0 < d_a → Squarefree d_a →
              a ^ (2 * P.m.factorization a + 1) = 1 + d_a * w_a ^ 2 → D < d_a) ∧
          ((∃ ℓb : ℕ, ℓb.Prime ∧ ℓb ∣ (2 * P.m.factorization b + 1) ∧ B < ℓb) ∧
            ∀ d_b w_b : ℕ, 0 < d_b → Squarefree d_b →
              b ^ (2 * P.m.factorization b + 1) = 1 + d_b * w_b ^ 2 → D < d_b) := by
  intro B D
  obtain ⟨N_bd, hN_bd, _⟩ :=
    opn_all_alpha_littlewood_or_smooth_index_zero_M_closed K_abc hABC hUM hGL 4 B 1 D 0
  refine ⟨N_bd, fun n hodd hperf P hα1 hω4 hN_le ↦ ?_⟩
  have hBk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (P.α + 1) / 2 → ℓ ≤ 1 := fun ℓ hℓ hℓk ↦ by
    rw [hα1] at hℓk
    exact absurd hℓk hℓ.not_dvd_one
  have hno_star : ∀ q_star : ℕ,
      ∃ r ∈ P.index.primeFactors, r ≠ q_star ∧
        (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ (2 * P.m.factorization r + 1) ∧ B < ℓ) ∧
        ∀ d_r w_r : ℕ, 0 < d_r → Squarefree d_r →
          r ^ (2 * P.m.factorization r + 1) = 1 + d_r * w_r ^ 2 → D < d_r := fun q_star ↦ by
    by_contra h
    have hall : ∀ r ∈ P.index.primeFactors, r ≠ q_star →
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B) ∨
        ∃ d_r w_r : ℕ, 0 < d_r ∧ Squarefree d_r ∧ d_r ≤ D ∧
          r ^ (2 * P.m.factorization r + 1) = 1 + d_r * w_r ^ 2 := by
      intro r hr_d hr_ne
      by_cases hsm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (2 * P.m.factorization r + 1) → ℓ ≤ B
      · exact Or.inl hsm
      · right
        push Not at hsm
        by_contra hnoD
        push Not at hnoD
        exact h ⟨r, hr_d, hr_ne, hsm,
          fun d_r w_r hd hsq heq ↦ by by_contra hle; exact hnoD d_r w_r hd hsq (by omega) heq⟩
    have hlt := hN_bd n hodd hperf P (le_of_eq hω4) (Or.inl hBk) ⟨q_star, hall⟩
    omega
  obtain ⟨a, ha_d, _, hℓa, hd_a⟩ := hno_star 0
  obtain ⟨b, hb_d, hba, hℓb, hd_b⟩ := hno_star a
  exact ⟨a, ha_d, b, hb_d, hba.symm, ⟨hℓa, hd_a⟩, ⟨hℓb, hd_b⟩⟩

/-! ### Block 3 — Dual Anti-Spoof & Concrete Divisor-Chain Witness Certificate -/

/-- **Block 3 (Dual anti-spoof & concrete divisor-chain witness certificate)**:
certifies:
1. Descartes's spoof (`IsSpoofPerfect descartesSpoof`, `(spoofValue descartesSpoof).natAbs = 198585576189`,
   `(22021, 1) ∈ descartesSpoof`, `¬ Nat.Prime 22021`).
2. Voight's signed spoof (`P = -127`, `(-127 : ℤ) + 1 < 0`, `Nat.Prime 127`).
3. Concrete divisor-chain witness at `q = 3, L = 27 = 9 * 3`: BOTH `t = 1`
   (`(∑ j ∈ Finset.range 9, 3 ^ j) ∣ σ 1 (3 ^ 26)`) and `t = 3`
   (`(∑ j ∈ Finset.range 9, 27 ^ j) ∣ σ 1 (3 ^ 26)`). -/
theorem descartes_voight_uniform_mordell_abc_synergy_filter :
    (IsSpoofPerfect descartesSpoof ∧
      (spoofValue descartesSpoof).natAbs = 198585576189 ∧
      (22021, 1) ∈ descartesSpoof ∧ ¬ Nat.Prime 22021) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) + 1 < 0 ∧ Nat.Prime 127) ∧
    (27 = 9 * 3 ∧ 1 ∈ (3 : ℕ).divisors ∧ 3 ∈ (3 : ℕ).divisors ∧
      (∑ j ∈ Finset.range 9, 3 ^ j) ∣ σ 1 (3 ^ 26) ∧
      (∑ j ∈ Finset.range 9, 27 ^ j) ∣ σ 1 (3 ^ 26)) := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue
    norm_num
  have hnot22021 : ¬ Nat.Prime 22021 := fun hp ↦ by
    rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by norm_num⟩ with h | h <;> omega
  obtain ⟨hvoight, _, h127, _, _⟩ := voight_spoof
  have ht1_dvd : (∑ j ∈ Finset.range 9, 3 ^ j) ∣ σ 1 (3 ^ 26) := by
    rw [sigma_one_prime_pow Nat.prime_three, show (26 + 1 : ℕ) = (1 * 9) * 3 by decide,
      geom_sum_mid_factor_eq_umea]
    simp only [pow_one]
    exact dvd_mul_left _ _
  have ht3_dvd : (∑ j ∈ Finset.range 9, 27 ^ j) ∣ σ 1 (3 ^ 26) := by
    rw [sigma_one_prime_pow Nat.prime_three, show (26 + 1 : ℕ) = (3 * 9) * 1 by decide,
      geom_sum_mid_factor_eq_umea]
    rw [show (3 : ℕ) ^ 3 = 27 by decide]
    exact dvd_mul_left _ _
  exact ⟨⟨descartesSpoof_isSpoofPerfect, hval, by decide, hnot22021⟩,
    ⟨hvoight, by omega, h127⟩,
    ⟨by decide, by decide, by decide, ht1_dvd, ht3_dvd⟩⟩

end Strategy.Proofs
