module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.ResidualLocksTight

import Assumptions.Proofs.AcquaahKonyagin
import Assumptions.Proofs.Euler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.FourTermMinimalExceptionTopPrime
import Strategy.Proofs.LockCHirzebruchTruncatedVojta
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.TierCFinalThreeSlicesDawn
import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
import Strategy.Proofs.TopPrimesEngine
import Strategy.Proofs.UniversalFixedExponentAndPell7

/-!
# Target D2: Global 0-`Poly` Radical Exponent Atlas, Pell-7 `q₀ % 3 = 2` Smash & `e₀ = 1` `2/3 + δ` Upgrade

Formalizes completely in Lean `v4.37.0` + Mathlib `v4.37.0` (zero `sorry`, zero `axiom`,
zero `admit`, zero `unsafe`, zero `native_decide`, zero `partial def`, zero new `instance`):

1. **`alpha_one_H1_f1_unconditional_rad_bound`** (100% Unconditional Pure `ℕ`):
   For `P.α = 1`, `2 ≤ e₀`, `P.p ∣ σ₁(q₀^(2 e₀))`, `q₀ ∣ (P.p + 1) / 2` (all `f ≥ 1`):
   `10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) < 3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)`
   and `(radical n) ^ (12 * e₀ - 4) < 2 * n ^ (6 * e₀ - 1)` (`11/20 < 5/9` at `e₀ = 2`,
   `17/32 < 6/11` at `e₀ = 3`).
2. **`alpha_one_e0_two_f0_rad_atlas_zero_poly`** (Zero-`Poly`, `H1 e₀ = 2, f = 0`):
   Stratified radical atlas by `β₂ = e0TwoSquarefullVal P q₀`:
   - `β₂ = 0` unconditionally: `rad(n) ≤ C₀ * n ^ (29 / 50)` (`29/50 < 7/12`);
   - `β₂ ≥ 4` unconditionally: `rad(n) ≤ 2 * n ^ (1 / 2)`;
   - `β₂ ≥ 1` under `EffectiveABC` alone: `rad(n) ≤ C * n ^ (14 / 25 + δ)`;
   - `1 ≤ β₂ ≤ 3` under `TruncatedVojtaSigmaSurfaceStmt` alone:
     `rad(n) ≤ C * n ^ (16 / (28 + β₂) + δ)` (`16/29 + δ`, `8/15 + δ`, `16/31 + δ`).
3. **`alpha_one_e1_pell7_effective_abc_master`** (Zero-`Poly`, `EffectiveABC` alone, `e₀ = 1, f = 0`):
   `(q₀ : ℝ) ^ (1 - ε) < ((42 : ℝ) ^ (1 + ε) / 4) * K ε * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε)`
   via `(2 * q₀ + 1) ^ 2 + (4 * g + 3) = 8 * g * P.s * P.v ^ 2`.
4. **`alpha_one_q0_mod3_eq2_two_sevenths_four_sevenths_of_abc`** (Zero-`Poly`, `EffectiveABC` alone):
   For 100% of `P.α = 1` OPNs with `q₀ % 3 = 2` (all `e₀ ≥ 1`):
   `(P.p : ℝ) ≤ C * (n : ℝ) ^ (2 / 7 + δ)` and `(radical n : ℝ) ≤ C * (n : ℝ) ^ (4 / 7 + δ)`.
5. **`alpha_one_e1_singleton_preimage_rad_half_plus_delta_of_abc`** (Zero-`Poly`, `EffectiveABC` alone):
   Uniform in ALL `a_r = P.m.factorization r ≥ 2` with `q₀ ^ 2 ∣ σ₁(r^(2 a_r))`:
   `(radical n : ℝ) ≤ C * (n : ℝ) ^ (1 / 2 + δ)`.
6. **`alpha_one_e1_rad_two_thirds_plus_delta_of_minimal_four_term`** (`MinimalFourTermExceptionStmt`):
   For `P.α = 1, e₀ = 1, ¬ (q₀ ∣ P.p + 1)` off `P_exc(g*q₀/q₀³, -(g+1)/q₀³) = 0`:
   `(radical n : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 + δ)`.
7. **`descartes_and_voight_radical_atlas_pell7_filter`**:
   Descartes/Voight anti-spoof and rational exponent comparison certificates.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Private Pure-`ℕ` & Real-Power Helpers (`_td`) -/

private theorem m_pos_td {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_td {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq
  rwa [hα, pow_one] at h

private theorem p_add_one_eq_td {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h := P.hsigma_p
  rwa [hα, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h

private theorem radical_pos_td (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_self_td {m : ℕ} (hm : 0 < m) : radical m ≤ m :=
  Nat.le_of_dvd hm (radical_dvd_self hm.ne').1

private theorem radical_le_of_prime_dvd_td {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hrad_dvd : radical M ∣ M := (radical_dvd_self hM.ne').1
  exact Nat.le_of_dvd hM (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩) hrad_dvd)

private theorem sigma_pp_pos_td {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem prime_pow_lt_sigma_td {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_pp_lt_two_mul_td {q : ℕ} (hq : q.Prime) (k : ℕ) :
    σ 1 (q ^ k) < 2 * q ^ k := by
  have h1 := one_add_pred_mul_sigma_one_prime_pow hq k
  have hq2 := hq.two_le
  exact Nat.lt_of_mul_lt_mul_left (a := q - 1) (
    calc (q - 1) * σ 1 (q ^ k) < q ^ (k + 1) := by omega
      _ = q * q ^ k := pow_succ' q k
      _ ≤ ((q - 1) * 2) * q ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ k) := by ring)

private theorem two_mul_sigma_lt_three_mul_td {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := sigma_one_prime_pow_geom_eq hq k
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [pow_succ'] at hgeom
    omega
  have hmul : q * (2 * σ 1 (q ^ k)) < q * (3 * q ^ k) := by
    calc q * (2 * σ 1 (q ^ k)) = (2 * q) * σ 1 (q ^ k) := by ring
      _ ≤ 3 * (q - 1) * σ 1 (q ^ k) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 3 * (q * q ^ k) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = q * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_two_eq_td {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem sigma_prime_pow_four_eq_td {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem sigma_m_sq_lt_two_m_sq_td {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_td P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc P.p ^ P.α * σ 1 (P.m ^ 2)
          < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by dsimp only [OddPerfectParams.m]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_dvd_lt_two_sq_td {M A B : ℕ} (hM : M = A * B) (hcop : Nat.Coprime A B)
    (hB : 0 < B) (hσM : σ 1 (M ^ 2) < 2 * M ^ 2) :
    σ 1 (A ^ 2) < 2 * A ^ 2 := by
  have hB2_le : B ^ 2 ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hB 2).ne'⟩)
  have hsplit : σ 1 (M ^ 2) = σ 1 (A ^ 2) * σ 1 (B ^ 2) := by
    rw [hM, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hmul : B ^ 2 * σ 1 (A ^ 2) < B ^ 2 * (2 * A ^ 2) := by
    calc B ^ 2 * σ 1 (A ^ 2) = σ 1 (A ^ 2) * B ^ 2 := by ring
      _ ≤ σ 1 (A ^ 2) * σ 1 (B ^ 2) := Nat.mul_le_mul_left _ hB2_le
      _ = σ 1 (M ^ 2) := hsplit.symm
      _ < 2 * M ^ 2 := hσM
      _ = B ^ 2 * (2 * A ^ 2) := by rw [hM]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem prime_dvd_finset_prod_td {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem coprime_prod_prime_pow_td (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_td (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ T, r.Prime) :
    σ 1 (∏ r ∈ T, r ^ f r) = ∏ r ∈ T, σ 1 (r ^ f r) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr hne).pow (f a) (f r)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem div_radical_eq_prod_sub_one_td {M : ℕ} (hM : 0 < M) :
    M / radical M = ∏ r ∈ M.primeFactors, r ^ (M.factorization r - 1) := by
  obtain ⟨hdvd, hrad_pos⟩ := radical_dvd_self hM.ne'
  have hmul : radical M * (M / radical M) =
      radical M * (∏ r ∈ M.primeFactors, r ^ (M.factorization r - 1)) := by
    rw [Nat.mul_div_cancel' hdvd]
    unfold radical
    rw [← Finset.prod_mul_distrib]
    have hprod : ∏ r ∈ M.primeFactors, r * r ^ (M.factorization r - 1) =
        ∏ r ∈ M.primeFactors, r ^ M.factorization r := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : 1 ≤ M.factorization r :=
        ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hM.ne').mp
          (Nat.dvd_of_mem_primeFactors hr)
      rw [← pow_succ', Nat.sub_add_cancel hne]
    rw [hprod, ← Nat.support_factorization M]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  exact Nat.mul_left_cancel hrad_pos hmul

private theorem le_nthLargestPrimeFactor_one_td {n r : ℕ} (hr : r ∈ n.primeFactors) :
    r ≤ nthLargestPrimeFactor n 1 := by
  have hne : n.primeFactors.Nonempty := ⟨r, hr⟩
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil =>
    have hlen := Finset.length_sort (s := n.primeFactors) (r := (· ≥ ·))
    rw [hL, List.length_nil] at hlen
    exact absurd hlen.symm hne.card_pos.ne'
  | cons a rest =>
    simp only [List.getD_cons_zero]
    have hmem : r ∈ a :: rest := by
      rw [← hL]
      exact (Finset.mem_sort (s := n.primeFactors) (r := (· ≥ ·))).mpr hr
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · have hpair : (a :: rest).Pairwise (· ≥ ·) := by
        rw [← hL]; exact Finset.pairwise_sort _ _
      exact (List.pairwise_cons.mp hpair).1 r hrest

private theorem rpow_le_from_nat_pow_td {x y A : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 < y)
    (hA : 0 < A) (hk : 0 < k) {α : ℝ} (hpow : x ^ k ≤ A * y ^ α) :
    x ≤ A ^ ((1 : ℝ) / (k : ℝ)) * y ^ (α / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hroot := Real.rpow_le_rpow (pow_nonneg hx k) hpow (div_nonneg zero_le_one hk_pos.le)
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    Real.mul_rpow hA.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
    mul_one_div] at hroot
  exact hroot

private theorem le_of_sq_le_sq_real_td {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private theorem two_mul_g_rad_sq_lt_three_q_sq_n_td {n q₀ : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hq₀3 : 3 ≤ q₀) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := σ 1 (q₀ ^ (2 * e₀)) / P.p
    2 * g * (radical n) ^ 2 < 3 * q₀ ^ 2 * n := by
  intro e₀ g
  have hm_pos : 0 < P.m := m_pos_td P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have he₀1 : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
  have hgp : g * P.p = σ 1 (q₀ ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have h2gp : 2 * (g * P.p) < 3 * q₀ ^ (2 * e₀) :=
    hgp.symm ▸ two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 (2 * e₀)
  have hn_eq : n = P.p * P.m ^ 2 := n_eq_alpha_one_td P hα1
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2)
  have hrad_m_mul : q₀ ^ (e₀ - 1) * radical P.m ≤ P.m := by
    have hK := div_radical_eq_prod_sub_one_td hm_pos
    obtain ⟨hdvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hq_le_K : q₀ ^ (e₀ - 1) ≤ P.m / radical P.m := by
      rw [hK]
      have hsub : ({q₀} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hq₀_m
      calc q₀ ^ (e₀ - 1) = ∏ r ∈ ({q₀} : Finset ℕ), r ^ (P.m.factorization r - 1) := by
            rw [Finset.prod_singleton]
        _ ≤ ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
              one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    calc q₀ ^ (e₀ - 1) * radical P.m ≤ (P.m / radical P.m) * radical P.m :=
          Nat.mul_le_mul_right _ hq_le_K
      _ = P.m := Nat.div_mul_cancel hdvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hsq : q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2 ≤ P.m ^ 2 := by
    calc q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2
          = (q₀ ^ (e₀ - 1) * radical P.m) ^ 2 := by
            rw [mul_pow, ← pow_mul, show (e₀ - 1) * 2 = 2 * e₀ - 2 by omega]
      _ ≤ P.m ^ 2 := Nat.pow_le_pow_left hrad_m_mul 2
  have hmul : q₀ ^ (2 * e₀ - 2) * (2 * g * (radical n) ^ 2) <
      q₀ ^ (2 * e₀ - 2) * (3 * q₀ ^ 2 * n) := by
    have hpow_eq : q₀ ^ (2 * e₀) = q₀ ^ (2 * e₀ - 2) * q₀ ^ 2 := by
      rw [← pow_add, show 2 * e₀ - 2 + 2 = 2 * e₀ by omega]
    calc q₀ ^ (2 * e₀ - 2) * (2 * g * (radical n) ^ 2)
          = (2 * g * P.p ^ 2) * (q₀ ^ (2 * e₀ - 2) * (radical P.m) ^ 2) := by rw [hrad_n]; ring
      _ ≤ (2 * g * P.p ^ 2) * P.m ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = (2 * (g * P.p)) * (P.p * P.m ^ 2) := by ring
      _ = (2 * (g * P.p)) * n := by rw [← hn_eq]
      _ < (3 * q₀ ^ (2 * e₀)) * n := Nat.mul_lt_mul_of_pos_right h2gp hn_pos
      _ = q₀ ^ (2 * e₀ - 2) * (3 * q₀ ^ 2 * n) := by rw [hpow_eq]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ### Block 1 — Unconditional `H1, f ≥ 1` Pure-`ℕ` Radical Bound -/

private theorem three_mul_nine_pow_le_two_mul_ten_pow_td {k : ℕ} (hk : 9 ≤ k) :
    3 * 9 ^ k ≤ 2 * 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    calc 3 * 9 ^ (m + 1) = 9 * (3 * 9 ^ m) := by rw [pow_succ]; ring
      _ ≤ 9 * (2 * 10 ^ m) := Nat.mul_le_mul_left 9 ih
      _ ≤ 10 * (2 * 10 ^ m) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 * 10 ^ (m + 1) := by rw [pow_succ]; ring

private theorem two_mul_ten_pow_lt_three_mul_nine_pow_mul_81_td {e₀ : ℕ} (he2 : 2 ≤ e₀) :
    2 * 10 ^ (6 * e₀ - 3) ≤ 3 * 9 ^ (6 * e₀ - 3) * 81 ^ e₀ := by
  induction e₀, he2 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h6 : 6 * (m + 1) - 3 = (6 * m - 3) + 6 := by omega
    rw [h6, pow_add, pow_add, pow_succ]
    calc 2 * (10 ^ (6 * m - 3) * 10 ^ 6)
          = 10 ^ 6 * (2 * 10 ^ (6 * m - 3)) := by ring
      _ ≤ 10 ^ 6 * (3 * 9 ^ (6 * m - 3) * 81 ^ m) := Nat.mul_le_mul_left _ ih
      _ ≤ (9 ^ 6 * 81) * (3 * 9 ^ (6 * m - 3) * 81 ^ m) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 3 * (9 ^ (6 * m - 3) * 9 ^ 6) * (81 ^ m * 81) := by ring

private theorem four_mul_twenty_pow_lt_three_mul_nine_pow_mul_625_td {e₀ : ℕ} (he2 : 2 ≤ e₀) :
    4 * 20 ^ (6 * e₀ - 3) ≤ 3 * 9 ^ (6 * e₀ - 3) * 625 ^ e₀ := by
  induction e₀, he2 using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h6 : 6 * (m + 1) - 3 = (6 * m - 3) + 6 := by omega
    rw [h6, pow_add, pow_add, pow_succ]
    calc 4 * (20 ^ (6 * m - 3) * 20 ^ 6)
          = 20 ^ 6 * (4 * 20 ^ (6 * m - 3)) := by ring
      _ ≤ 20 ^ 6 * (3 * 9 ^ (6 * m - 3) * 625 ^ m) := Nat.mul_le_mul_left _ ih
      _ ≤ (9 ^ 6 * 625) * (3 * 9 ^ (6 * m - 3) * 625 ^ m) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = 3 * (9 ^ (6 * m - 3) * 9 ^ 6) * (625 ^ m * 625) := by ring

/-- **Theorem 1 (`alpha_one_H1_f1_unconditional_rad_bound`, 100% Unconditional Pure `ℕ`)**:
For every `P.α = 1` OPN with Euler generator `q₀ ∈ P.m.primeFactors`, `2 ≤ e₀ := P.m.factorization q₀`,
`P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, and `q₀ ∣ (P.p + 1) / 2` (all `f ≥ 1`):
- `10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) < 3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)`;
- `(radical n) ^ (12 * e₀ - 4) < 2 * n ^ (6 * e₀ - 1)`
(`11/20 = 0.55 < 5/9` at `e₀ = 2`, `17/32 = 0.53125 < 6/11` at `e₀ = 3`!). -/
theorem alpha_one_H1_f1_unconditional_rad_bound
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : 2 ≤ P.m.factorization q₀)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_half : q₀ ∣ (P.p + 1) / 2) :
    let e₀ := P.m.factorization q₀
    10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) < 3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1) ∧
    (radical n) ^ (12 * e₀ - 4) < 2 * n ^ (6 * e₀ - 1) := by
  intro e₀
  obtain ⟨hq₀_pr, hq₀_od, hq₀3, _, hm_eq, hm'_pos, hcop_qm', hσq_eq, hg1, hg_od, _,
    h2h, _, _, _, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  set g := σ 1 (q₀ ^ (2 * e₀)) / P.p
  set m' := P.m / q₀ ^ e₀
  set h := (P.p + 1) / 2
  set f := h.factorization q₀
  set b := 2 * e₀ - f
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hf1 : 1 ≤ f := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hq₀_half
  have hb1 : 1 ≤ b := hqb.1
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hrad_g : 2 * g * (radical n) ^ 2 < 3 * q₀ ^ 2 * n :=
    two_mul_g_rad_sq_lt_three_q_sq_n_td P hα1 hq₀_m hq₀3 hp_dvd
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    sigma_dvd_lt_two_sq_td (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left e₀).symm
      (pow_pos hq₀_pr.pos e₀) (sigma_m_sq_lt_two_m_sq_td P)
  have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
  have hqb_lt_2m'2 : q₀ ^ b < 2 * m' ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd hσm'_pos hqb_dvd) hσm'_lt
  have hn_eq : n = P.p * q₀ ^ (2 * e₀) * m' ^ 2 := by
    conv_lhs => rw [n_eq_alpha_one_td P hα1]
    rw [hm_eq]; ring
  have h3pow_eq : 3 ^ (12 * e₀ - 5) = 3 * 9 ^ (6 * e₀ - 3) := by
    rw [show 12 * e₀ - 5 = 1 + 2 * (6 * e₀ - 3) by omega, pow_add, pow_one, pow_mul]
    norm_num
  -- Prove the sharp first inequality by splitting `f = 1` vs `2 ≤ f`.
  have hsharp : 10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) <
      3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1) := by
    by_cases hf_eq1 : f = 1
    · -- Branch `f = 1`: combine `2 g rad² < 3 q₀² n`, `q₀^(6e₀ - 1) < 2 g n`, `5 q₀ ≤ 3 g`.
      have hq_p1 : q₀ ∣ P.p + 1 := by rw [← h2h]; exact dvd_mul_of_dvd_right hq₀_half 2
      have hq_g1 : q₀ ∣ g + 1 := by
        have hM : σ 1 (q₀ ^ (2 * e₀)) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + 1 := by
          rw [sigma_one_prime_pow hq₀_pr (2 * e₀), Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
        have hgp1 : g * (P.p + 1) = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
          calc g * (P.p + 1) = g * P.p + g := by ring
            _ = q₀ * (∑ j ∈ Finset.range (2 * e₀), q₀ ^ j) + (g + 1) := by
                rw [← hσq_eq, hM]; ring
        exact (Nat.dvd_add_right (dvd_mul_right q₀ _)).mp (hgp1 ▸ dvd_mul_of_dvd_right hq_p1 g)
      have h2_g1 : 2 ∣ g + 1 := by obtain ⟨u, hu⟩ := hg_od; exact ⟨u + 1, by omega⟩
      have h2q_dvd : 2 * q₀ ∣ g + 1 :=
        hq₀_od.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_g1 hq_g1
      have hg_ge : 2 * q₀ - 1 ≤ g := by
        have := Nat.le_of_dvd (Nat.succ_pos g) h2q_dvd; omega
      have h5q_le_3g : 5 * q₀ ≤ 3 * g := by omega
      have hq6e1_lt : q₀ ^ (6 * e₀ - 1) < 2 * g * n := by
        have hq2e_lt : q₀ ^ (2 * e₀) < g * P.p := hσq_eq ▸ prime_pow_lt_sigma_td hq₀_pr (by omega)
        have hqb1 : q₀ ^ (2 * e₀ - 1) < 2 * m' ^ 2 := by
          simpa only [b, hf_eq1] using hqb_lt_2m'2
        calc q₀ ^ (6 * e₀ - 1)
              = q₀ ^ (2 * e₀) * q₀ ^ (2 * e₀) * q₀ ^ (2 * e₀ - 1) := by
                rw [← pow_add, ← pow_add, show 2 * e₀ + 2 * e₀ + (2 * e₀ - 1) = 6 * e₀ - 1 by omega]
          _ < (g * P.p) * q₀ ^ (2 * e₀) * (2 * m' ^ 2) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_right hq2e_lt (pow_pos hq₀_pr.pos _)) hqb1
          _ = 2 * g * (P.p * q₀ ^ (2 * e₀) * m' ^ 2) := by ring
          _ = 2 * g * n := by rw [← hn_eq]
      have hpowA := Nat.pow_lt_pow_left hrad_g (by omega : 6 * e₀ - 2 ≠ 0)
      have hpowC := Nat.pow_le_pow_left h5q_le_3g (6 * e₀ - 3)
      have hL : (2 * g * (radical n) ^ 2) ^ (6 * e₀ - 2) =
          2 * g ^ (6 * e₀ - 2) * (2 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4)) := by
        rw [mul_pow, mul_pow, ← pow_mul, show 2 * (6 * e₀ - 2) = 12 * e₀ - 4 by omega,
          show 2 ^ (6 * e₀ - 2) = 2 * 2 ^ (6 * e₀ - 3) by
            rw [← pow_succ', show 6 * e₀ - 3 + 1 = 6 * e₀ - 2 by omega]]
        ring
      have hR : (3 * q₀ ^ 2 * n) ^ (6 * e₀ - 2) =
          3 ^ (6 * e₀ - 2) * q₀ ^ (6 * e₀ - 1) * q₀ ^ (6 * e₀ - 3) * n ^ (6 * e₀ - 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, show 2 * (6 * e₀ - 2) = (6 * e₀ - 1) + (6 * e₀ - 3) by omega,
          pow_add]
        ring
      have hmul : (2 * g ^ (6 * e₀ - 2)) * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4)) <
          (2 * g ^ (6 * e₀ - 2)) * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
        have h10 : 5 ^ (6 * e₀ - 3) * 2 ^ (6 * e₀ - 3) = 10 ^ (6 * e₀ - 3) := by
          rw [← mul_pow]; norm_num
        have h3add : 3 ^ (6 * e₀ - 2) * 3 ^ (6 * e₀ - 3) = 3 ^ (12 * e₀ - 5) := by
          rw [← pow_add, show (6 * e₀ - 2) + (6 * e₀ - 3) = 12 * e₀ - 5 by omega]
        have hgn : g * g ^ (6 * e₀ - 3) = g ^ (6 * e₀ - 2) := by
          rw [← pow_succ', show 6 * e₀ - 3 + 1 = 6 * e₀ - 2 by omega]
        have hnn : n * n ^ (6 * e₀ - 2) = n ^ (6 * e₀ - 1) := by
          rw [← pow_succ', show 6 * e₀ - 2 + 1 = 6 * e₀ - 1 by omega]
        calc (2 * g ^ (6 * e₀ - 2)) * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4))
              = 5 ^ (6 * e₀ - 3) * (2 * g * (radical n) ^ 2) ^ (6 * e₀ - 2) := by
                rw [hL, ← h10]; ring
          _ < 5 ^ (6 * e₀ - 3) * (3 * q₀ ^ 2 * n) ^ (6 * e₀ - 2) :=
              Nat.mul_lt_mul_of_pos_left hpowA (pow_pos (by decide) _)
          _ = 3 ^ (6 * e₀ - 2) * q₀ ^ (6 * e₀ - 1) * (5 * q₀) ^ (6 * e₀ - 3) * n ^ (6 * e₀ - 2) := by
              rw [hR, mul_pow]; ring
          _ ≤ 3 ^ (6 * e₀ - 2) * q₀ ^ (6 * e₀ - 1) * (3 * g) ^ (6 * e₀ - 3) * n ^ (6 * e₀ - 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowC)
          _ < 3 ^ (6 * e₀ - 2) * (2 * g * n) * (3 * g) ^ (6 * e₀ - 3) * n ^ (6 * e₀ - 2) := by
              have hpos : 0 < (3 * g) ^ (6 * e₀ - 3) * n ^ (6 * e₀ - 2) :=
                Nat.mul_pos (pow_pos (by omega : 0 < 3 * g) (6 * e₀ - 3)) (pow_pos hperf.2 (6 * e₀ - 2))
              have h1 := Nat.mul_lt_mul_of_pos_left hq6e1_lt (pow_pos (by decide : 0 < 3) (6 * e₀ - 2))
              have h2 := Nat.mul_lt_mul_of_pos_right h1 hpos
              simpa only [mul_assoc] using h2
          _ = (2 * (g * g ^ (6 * e₀ - 3))) *
                ((3 ^ (6 * e₀ - 2) * 3 ^ (6 * e₀ - 3)) * (n * n ^ (6 * e₀ - 2))) := by
              rw [mul_pow]; ring
          _ = (2 * g ^ (6 * e₀ - 2)) * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
              rw [hgn, h3add, hnn]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · -- Branch `2 ≤ f`: `q₀^f ∣ (q₀ - 1)*g - 1` forces `rad² < n` (`q₀ = 3`) or `rad² < 2n` (`q₀ ≥ 5`).
      have hf2 : 2 ≤ f := by omega
      have hqf_dvd_h : q₀ ^ f ∣ h := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr le_rfl
      have hqf_dvd_p1 : q₀ ^ f ∣ P.p + 1 := by
        rw [← h2h]; exact dvd_mul_of_dvd_right hqf_dvd_h 2
      have hqf_lt_p : q₀ ^ f < P.p := by
        have hle := Nat.le_of_dvd hh_pos hqf_dvd_h
        have h9 : 9 ≤ q₀ ^ f := le_trans (by decide : 9 ≤ 3 ^ 2)
          (le_trans (Nat.pow_le_pow_left hq₀3 2) (Nat.pow_le_pow_right hq₀_pr.pos hf2))
        omega
      have hq4e_lt_2n : q₀ ^ (4 * e₀) < 2 * n := by
        calc q₀ ^ (4 * e₀) = q₀ ^ f * q₀ ^ (2 * e₀) * q₀ ^ b := by
              rw [← pow_add, ← pow_add, show f + 2 * e₀ + b = 4 * e₀ by dsimp only [b]; omega]
          _ < P.p * q₀ ^ (2 * e₀) * (2 * m' ^ 2) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_right hqf_lt_p (pow_pos hq₀_pr.pos _)) hqb_lt_2m'2
          _ = 2 * n := by (conv_rhs => rw [hn_eq]); ring
      have hgeom : 1 + (q₀ - 1) * (g * P.p) = q₀ ^ (2 * e₀ + 1) :=
        hσq_eq ▸ sigma_one_prime_pow_geom_eq hq₀_pr (2 * e₀)
      have hqf_dvd_sub : q₀ ^ f ∣ (q₀ - 1) * g - 1 := by
        have h2le : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg1
        have hadd : q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1) = (q₀ - 1) * g * (P.p + 1) := by
          have hsub : 1 + ((q₀ - 1) * g - 1) = (q₀ - 1) * g := by omega
          calc q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1)
                = (1 + (q₀ - 1) * (g * P.p)) + ((q₀ - 1) * g - 1) := by rw [← hgeom]
            _ = (q₀ - 1) * (g * P.p) + (1 + ((q₀ - 1) * g - 1)) := by ring
            _ = (q₀ - 1) * (g * P.p) + (q₀ - 1) * g := by rw [hsub]
            _ = (q₀ - 1) * g * (P.p + 1) := by ring
        have hqf_pow : q₀ ^ f ∣ q₀ ^ (2 * e₀ + 1) := Nat.pow_dvd_pow q₀ (by dsimp only [b] at hb1; omega)
        exact (Nat.dvd_add_right hqf_pow).mp (hadd.symm ▸ dvd_mul_of_dvd_right hqf_dvd_p1 _)
      obtain ⟨u, hu⟩ := hqf_dvd_sub
      have hu1 : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | hup
        · have : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg1
          omega
        · exact hup
      have hqmg_eq : (q₀ - 1) * g = q₀ ^ f * u + 1 := by
        have : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg1
        omega
      by_cases hq3_eq : q₀ = 3
      · -- `q₀ = 3`: `g ≠ 5` (since `5 ∤ 3^(2e₀+1) - 1`), so `2 g ≥ 28 > 27`, hence `rad² < n`.
        have h2g_eq : 2 * g = 3 ^ f * u + 1 := by rw [hq3_eq] at hqmg_eq; exact hqmg_eq
        have h2g_ge28 : 28 ≤ 2 * g := by
          by_cases hf3 : 3 ≤ f
          · have h27 : 27 ≤ 3 ^ f := le_trans (by decide : 27 ≤ 3 ^ 3)
              (Nat.pow_le_pow_right (by decide) hf3)
            have : 27 ≤ 3 ^ f * u := le_trans h27 (Nat.le_mul_of_pos_right _ hu1)
            omega
          · have hf_is2 : f = 2 := by omega
            rw [hf_is2] at h2g_eq
            have hu_ne1 : u ≠ 1 := by
              intro hu1_eq
              have hg5 : g = 5 := by omega
              have h5_dvd : 5 ∣ 3 ^ (2 * e₀ + 1) - 1 := by
                rw [hq3_eq, hg5] at hgeom
                exact ⟨2 * P.p, by omega⟩
              have hmod : 3 ^ (2 * e₀ + 1) % 5 = 3 ∨ 3 ^ (2 * e₀ + 1) % 5 = 2 := by
                have h9 : ∀ k : ℕ, (9 ^ k * 3) % 5 = 3 ∨ (9 ^ k * 3) % 5 = 2 := by
                  intro k; induction k with
                  | zero => left; decide
                  | succ k ih =>
                    rw [pow_succ, show 9 ^ k * 9 * 3 = (9 ^ k * 3) * 9 by ring, Nat.mul_mod]
                    rcases ih with h | h <;> rw [h] <;> decide
                have hrew : 3 ^ (2 * e₀ + 1) = 9 ^ e₀ * 3 := by
                  rw [pow_succ, pow_mul]; norm_num
                rw [hrew]; exact h9 e₀
              have h1mod : 3 ^ (2 * e₀ + 1) % 5 = 1 := by
                have hge1 : 1 ≤ 3 ^ (2 * e₀ + 1) := one_le_pow₀ (by decide)
                omega
              rcases hmod with h | h <;> omega
            have hu_od : Odd u := by
              obtain ⟨k, hk⟩ := hg_od
              rcases Nat.even_or_odd u with ⟨v, hv⟩ | hod
              · exfalso; omega
              · exact hod
            have hu3 : 3 ≤ u := by obtain ⟨v, hv⟩ := hu_od; omega
            omega
        have hrad2_lt_n : (radical n) ^ 2 < n := by
          have h1 : 27 * (radical n) ^ 2 < 27 * n := by
            calc 27 * (radical n) ^ 2 ≤ 2 * g * (radical n) ^ 2 :=
                  Nat.mul_le_mul_right _ (by omega)
              _ < 3 * q₀ ^ 2 * n := hrad_g
              _ = 27 * n := by rw [hq3_eq]; ring
          exact Nat.lt_of_mul_lt_mul_left h1
        have h81_lt : 81 ^ e₀ < 2 * n := by
          rw [hq3_eq, show 3 ^ (4 * e₀) = 81 ^ e₀ by rw [pow_mul]; norm_num] at hq4e_lt_2n
          exact hq4e_lt_2n
        have hpow_rad : (radical n) ^ (12 * e₀ - 4) < n ^ (6 * e₀ - 2) := by
          have h := Nat.pow_lt_pow_left hrad2_lt_n (by omega : 6 * e₀ - 2 ≠ 0)
          rwa [← pow_mul, show 2 * (6 * e₀ - 2) = 12 * e₀ - 4 by omega] at h
        have hcoeff := two_mul_ten_pow_lt_three_mul_nine_pow_mul_81_td he2
        have hmul2 : 2 * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4)) <
            2 * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
          calc 2 * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4))
                = (2 * 10 ^ (6 * e₀ - 3)) * (radical n) ^ (12 * e₀ - 4) := by ring
            _ < (2 * 10 ^ (6 * e₀ - 3)) * n ^ (6 * e₀ - 2) :=
                Nat.mul_lt_mul_of_pos_left hpow_rad (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < 10) _))
            _ ≤ (3 * 9 ^ (6 * e₀ - 3) * 81 ^ e₀) * n ^ (6 * e₀ - 2) :=
                Nat.mul_le_mul_right _ hcoeff
            _ < (3 * 9 ^ (6 * e₀ - 3) * (2 * n)) * n ^ (6 * e₀ - 2) := by
                have h1 := Nat.mul_lt_mul_of_pos_left h81_lt
                  (Nat.mul_pos (by decide : 0 < 3) (pow_pos (by decide : 0 < 9) (6 * e₀ - 3)))
                exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos hperf.2 (6 * e₀ - 2))
            _ = 2 * ((3 * 9 ^ (6 * e₀ - 3)) * (n * n ^ (6 * e₀ - 2))) := by ring
            _ = 2 * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
                rw [← h3pow_eq, ← pow_succ', show 6 * e₀ - 2 + 1 = 6 * e₀ - 1 by omega]
        exact Nat.lt_of_mul_lt_mul_left hmul2
      · -- `q₀ ≥ 5`: `q₀ - 1 ∣ u + 1` gives `u ≥ q₀ - 2`, so `4 g > 3 q₀²`, hence `rad² < 2 n`.
        have hq₀5 : 5 ≤ q₀ := by have := Nat.odd_iff.mp hq₀_od; omega
        have hu_ge : q₀ - 2 ≤ u := by
          have hq_mod : q₀ ^ f ≡ 1 [MOD (q₀ - 1)] := by
            have h1 : q₀ ≡ 1 [MOD (q₀ - 1)] := by
              rw [Nat.ModEq, ← Nat.add_mod_left (q₀ - 1) 1, Nat.sub_add_cancel (by omega)]
            simpa only [one_pow] using h1.pow f
          have h0 : q₀ ^ f * u + 1 ≡ 0 [MOD (q₀ - 1)] := by
            rw [← hqmg_eq, Nat.ModEq, Nat.mul_mod_right, Nat.zero_mod]
          have hu1_mod : u + 1 ≡ 0 [MOD (q₀ - 1)] := by
            have hstep : q₀ ^ f * u + 1 ≡ 1 * u + 1 [MOD (q₀ - 1)] :=
              (hq_mod.mul_right u).add_right 1
            rw [one_mul] at hstep
            exact hstep.symm.trans h0
          have hdvd : q₀ - 1 ∣ u + 1 := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.ModEq, Nat.zero_mod] using hu1_mod)
          have hle := Nat.le_of_dvd (Nat.succ_pos u) hdvd
          omega
        have h4g_gt : 3 * q₀ ^ 2 < 4 * g := by
          have hqf_ge : q₀ ^ 2 ≤ q₀ ^ f := Nat.pow_le_pow_right hq₀_pr.pos hf2
          have hmul : (q₀ - 1) * (3 * q₀ ^ 2) < (q₀ - 1) * (4 * g) := by
            have h1 : 4 * ((q₀ - 2) * q₀ ^ 2) ≤ 4 * (q₀ ^ f * u) := by
              have hprod := Nat.mul_le_mul hqf_ge hu_ge
              calc 4 * ((q₀ - 2) * q₀ ^ 2) = 4 * (q₀ ^ 2 * (q₀ - 2)) := by ring
                _ ≤ 4 * (q₀ ^ f * u) := Nat.mul_le_mul_left 4 hprod
            have h2 : (q₀ - 1) * (3 * q₀ ^ 2) < 4 * ((q₀ - 2) * q₀ ^ 2) + 4 := by
              obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀5
              rw [show 5 + y - 1 = 4 + y by omega, show 5 + y - 2 = 3 + y by omega]
              have hid : 4 * ((3 + y) * (5 + y) ^ 2) + 4 =
                  (4 + y) * (3 * (5 + y) ^ 2) + (y * (5 + y) ^ 2 + 4) := by ring
              omega
            calc (q₀ - 1) * (3 * q₀ ^ 2) < 4 * ((q₀ - 2) * q₀ ^ 2) + 4 := h2
              _ ≤ 4 * (q₀ ^ f * u) + 4 := by omega
              _ = 4 * ((q₀ - 1) * g) := by rw [hqmg_eq]; ring
              _ = (q₀ - 1) * (4 * g) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hrad2_lt_2n : (radical n) ^ 2 < 2 * n := by
          have hmul : (3 * q₀ ^ 2) * (radical n) ^ 2 < (3 * q₀ ^ 2) * (2 * n) := by
            calc (3 * q₀ ^ 2) * (radical n) ^ 2
                  < (4 * g) * (radical n) ^ 2 := Nat.mul_lt_mul_of_pos_right h4g_gt (pow_pos (radical_pos_td n) 2)
              _ = 2 * (2 * g * (radical n) ^ 2) := by ring
              _ < 2 * (3 * q₀ ^ 2 * n) := Nat.mul_lt_mul_of_pos_left hrad_g (by decide)
              _ = (3 * q₀ ^ 2) * (2 * n) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h625_lt : 625 ^ e₀ < 2 * n := by
          have h54 : 625 ^ e₀ ≤ q₀ ^ (4 * e₀) := by
            rw [show 625 ^ e₀ = 5 ^ (4 * e₀) by rw [pow_mul]; norm_num]
            exact Nat.pow_le_pow_left hq₀5 (4 * e₀)
          exact lt_of_le_of_lt h54 hq4e_lt_2n
        have hpow_rad : (radical n) ^ (12 * e₀ - 4) < 2 ^ (6 * e₀ - 2) * n ^ (6 * e₀ - 2) := by
          have h := Nat.pow_lt_pow_left hrad2_lt_2n (by omega : 6 * e₀ - 2 ≠ 0)
          rw [← pow_mul, show 2 * (6 * e₀ - 2) = 12 * e₀ - 4 by omega, mul_pow] at h
          exact h
        have hcoeff := four_mul_twenty_pow_lt_three_mul_nine_pow_mul_625_td he2
        have hmul2 : 2 * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4)) <
            2 * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
          have h20 : 2 * (10 ^ (6 * e₀ - 3) * 2 ^ (6 * e₀ - 2)) = 4 * 20 ^ (6 * e₀ - 3) := by
            rw [show 2 ^ (6 * e₀ - 2) = 2 * 2 ^ (6 * e₀ - 3) by
              rw [← pow_succ', show 6 * e₀ - 3 + 1 = 6 * e₀ - 2 by omega],
              show (20 : ℕ) = 10 * 2 by decide, mul_pow]
            ring
          calc 2 * (10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4))
                < 2 * (10 ^ (6 * e₀ - 3) * (2 ^ (6 * e₀ - 2) * n ^ (6 * e₀ - 2))) :=
                Nat.mul_lt_mul_of_pos_left
                  (Nat.mul_lt_mul_of_pos_left hpow_rad (pow_pos (by decide : 0 < 10) _)) (by decide)
            _ = (4 * 20 ^ (6 * e₀ - 3)) * n ^ (6 * e₀ - 2) := by rw [← h20]; ring
            _ ≤ (3 * 9 ^ (6 * e₀ - 3) * 625 ^ e₀) * n ^ (6 * e₀ - 2) :=
                Nat.mul_le_mul_right _ hcoeff
            _ < (3 * 9 ^ (6 * e₀ - 3) * (2 * n)) * n ^ (6 * e₀ - 2) := by
                have h1 := Nat.mul_lt_mul_of_pos_left h625_lt
                  (Nat.mul_pos (by decide : 0 < 3) (pow_pos (by decide : 0 < 9) (6 * e₀ - 3)))
                exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos hperf.2 (6 * e₀ - 2))
            _ = 2 * ((3 * 9 ^ (6 * e₀ - 3)) * (n * n ^ (6 * e₀ - 2))) := by ring
            _ = 2 * (3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)) := by
                rw [← h3pow_eq, ← pow_succ', show 6 * e₀ - 2 + 1 = 6 * e₀ - 1 by omega]
        exact Nat.lt_of_mul_lt_mul_left hmul2
  -- Second inequality follows immediately from `3^(12 e₀ - 5) = 3 * 9^(6 e₀ - 3) ≤ 2 * 10^(6 e₀ - 3)`.
  have hsimple : (radical n) ^ (12 * e₀ - 4) < 2 * n ^ (6 * e₀ - 1) := by
    have hcoeff : 3 ^ (12 * e₀ - 5) ≤ 2 * 10 ^ (6 * e₀ - 3) := by
      rw [h3pow_eq]
      exact three_mul_nine_pow_le_two_mul_ten_pow_td (by omega)
    have hmul : 10 ^ (6 * e₀ - 3) * (radical n) ^ (12 * e₀ - 4) <
        10 ^ (6 * e₀ - 3) * (2 * n ^ (6 * e₀ - 1)) :=
      lt_of_lt_of_le hsharp (by
        calc 3 ^ (12 * e₀ - 5) * n ^ (6 * e₀ - 1)
              ≤ (2 * 10 ^ (6 * e₀ - 3)) * n ^ (6 * e₀ - 1) := Nat.mul_le_mul_right _ hcoeff
          _ = 10 ^ (6 * e₀ - 3) * (2 * n ^ (6 * e₀ - 1)) := by ring)
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hsharp, hsimple⟩

/-! ### Block 2 — Zero-`Poly` `H1 e₀ = 2, f = 0` Stratified Radical Atlas -/

/-- For `e₀ = 2`, the `q₀`-adic valuation `β₂ = v_{q₀}(σ 1 (M₂ ^ 2))` of the squarefull preimage
product `M₂ = ∏_{r ∈ S₂} r ^ (m'.factorization r)` where `m' = P.m / q₀ ^ 2` and
`S₂ = {r ∈ m'.primeFactors | q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) ∧ 2 ≤ m'.factorization r}`. -/
@[expose] def e0TwoSquarefullVal {n : ℕ} (P : OddPerfectParams n) (q₀ : ℕ) : ℕ :=
  let m' := P.m / q₀ ^ 2
  let S₂ := m'.primeFactors.filter
    (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) ∧ 2 ≤ m'.factorization r)
  let M₂ := ∏ r ∈ S₂, r ^ m'.factorization r
  (σ 1 (M₂ ^ 2)).factorization q₀

/-- Shared pure-`ℕ` structure for `e₀ = 2, f = 0`:
1. `q₀ ^ (4 + β₂) < 2 * K ^ 4` (where `K = P.m / radical P.m`),
2. `K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2`,
3. `2 * g ^ 2 * (radical n) ^ 4 < 9 * q₀ ^ (4 - β₂) * n ^ 2` (when `β₂ ≤ 4`),
4. `q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4`,
5. `β₂ = 0 → ∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) → m'.factorization r = 1`. -/
private theorem e0_two_beta2_nat_core_td
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : P.m.factorization q₀ = 2) (hp_dvd : P.p ∣ σ 1 (q₀ ^ 4)) :
    let m' := P.m / q₀ ^ 2
    let g := σ 1 (q₀ ^ 4) / P.p
    let K := P.m / radical P.m
    let β₂ := e0TwoSquarefullVal P q₀
    q₀ ^ (4 + β₂) < 2 * K ^ 4 ∧
    K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 ∧
    (β₂ ≤ 4 → 2 * g ^ 2 * (radical n) ^ 4 < 9 * q₀ ^ (4 - β₂) * n ^ 2) ∧
    q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4 ∧
    (β₂ = 0 → ∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
      m'.factorization r = 1) := by
  intro m' g K β₂
  have hm_pos : 0 < P.m := m_pos_td P
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    rw [he2]; exact hp_dvd
  obtain ⟨hq₀_pr, _, hq₀3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hg1_raw, _, _,
    _, _, _, _, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he2] using hcop_qm'_raw
  have hgp : g * P.p = σ 1 (q₀ ^ 4) := by
    have h := hσq_raw; rw [he2] at h; exact h.symm
  have hg1 : 1 ≤ g := by simpa only [he2] using hg1_raw
  set S₂ := m'.primeFactors.filter
    (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) ∧ 2 ≤ m'.factorization r)
  have hS₂_sub : S₂ ⊆ m'.primeFactors := Finset.filter_subset _ _
  set M₂ := ∏ r ∈ S₂, r ^ m'.factorization r
  set M_rest := ∏ r ∈ m'.primeFactors \ S₂, r ^ m'.factorization r
  have hM₂_pos : 0 < M₂ :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).pos _
  have hMrest_pos : 0 < M_rest :=
    Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  have hm'_split : m' = M_rest * M₂ := by
    dsimp only [M_rest, M₂]
    rw [Finset.prod_sdiff hS₂_sub, ← Nat.support_factorization m']
    exact (Nat.prod_factorization_pow_eq_self hm'_pos.ne').symm
  have hcop_split : Nat.Coprime M_rest M₂ :=
    coprime_prod_prime_pow_td (m'.primeFactors \ S₂) S₂ _ _ Finset.sdiff_disjoint
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS₂_sub hr))
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    sigma_dvd_lt_two_sq_td (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left 2).symm
      (pow_pos hq₀_pr.pos 2) (sigma_m_sq_lt_two_m_sq_td P)
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 :=
    sigma_dvd_lt_two_sq_td (by rw [hm'_split, mul_comm]) hcop_split.symm hMrest_pos hσm'_lt
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
  have hqβ₂_lt : q₀ ^ β₂ < 2 * M₂ ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd hσM₂_pos (Nat.ordProj_dvd (σ 1 (M₂ ^ 2)) q₀)) hσM₂_lt
  have hm'_fac_eq : ∀ r ∈ m'.primeFactors, r ∈ P.m.primeFactors ∧ r ≠ q₀ ∧
      P.m.factorization r = m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_ne : r ≠ q₀ := fun heq ↦
      (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (by rwa [heq] at hr_dvd_m')
    have hr_m : r ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_pr, hm_eq.symm ▸ dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
    have hfac : P.m.factorization r = m'.factorization r := by
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero 2 hq₀_pr.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fac0, smul_zero, zero_add]
    exact ⟨hr_m, hr_ne, hfac⟩
  -- Part 1: `q₀ ^ (4 + β₂) < 2 * K ^ 4`.
  have hK2_ge : q₀ ^ 2 * M₂ ≤ K ^ 2 := by
    have hK_eq := div_radical_eq_prod_sub_one_td hm_pos
    have hS₂_sub_m : S₂ ⊆ P.m.primeFactors := fun r hr ↦ (hm'_fac_eq r (hS₂_sub hr)).1
    have hq₀_notS₂ : q₀ ∉ S₂ := fun hmem ↦ (hm'_fac_eq q₀ (hS₂_sub hmem)).2.1 rfl
    have hins_sub : insert q₀ S₂ ⊆ P.m.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨hq₀_m, hS₂_sub_m⟩
    have hK_ge : q₀ * ∏ r ∈ S₂, r ^ (m'.factorization r - 1) ≤ K := by
      dsimp only [K]
      rw [hK_eq]
      have hprod_ins : q₀ * ∏ r ∈ S₂, r ^ (m'.factorization r - 1) =
          ∏ r ∈ insert q₀ S₂, r ^ (P.m.factorization r - 1) := by
        rw [Finset.prod_insert hq₀_notS₂, he2, show 2 - 1 = 1 by decide, pow_one]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ by rw [(hm'_fac_eq r (hS₂_sub hr)).2.2]
      rw [hprod_ins]
      exact Finset.prod_le_prod_of_subset_of_one_le hins_sub fun r hr _ ↦
        one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    have hM₂_le : M₂ ≤ (∏ r ∈ S₂, r ^ (m'.factorization r - 1)) ^ 2 := by
      dsimp only [M₂]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub hr)
      have hge2 : 2 ≤ m'.factorization r := (Finset.mem_filter.mp hr).2.2
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr_pr.pos (by omega)
    calc q₀ ^ 2 * M₂ ≤ q₀ ^ 2 * (∏ r ∈ S₂, r ^ (m'.factorization r - 1)) ^ 2 :=
          Nat.mul_le_mul_left _ hM₂_le
      _ = (q₀ * ∏ r ∈ S₂, r ^ (m'.factorization r - 1)) ^ 2 := by ring
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hK_ge 2
  have hK4_gt : q₀ ^ (4 + β₂) < 2 * K ^ 4 := by
    have hsq : q₀ ^ 4 * M₂ ^ 2 ≤ K ^ 4 := by
      have h := Nat.pow_le_pow_left hK2_ge 2
      simpa only [mul_pow, ← pow_mul] using h
    calc q₀ ^ (4 + β₂) = q₀ ^ 4 * q₀ ^ β₂ := pow_add q₀ 4 β₂
      _ < q₀ ^ 4 * (2 * M₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hqβ₂_lt (pow_pos hq₀_pr.pos 4)
      _ = 2 * (q₀ ^ 4 * M₂ ^ 2) := by ring
      _ ≤ 2 * K ^ 4 := Nat.mul_le_mul_left 2 hsq
  -- Part 2: `K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2`.
  have hK4_rad4 : K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_rad : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hK2_rad2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
      calc K ^ 2 * (radical n) ^ 2 = P.p ^ 2 * (K * radical P.m) ^ 2 := by rw [hrad_n]; ring
        _ = P.p * (P.p * P.m ^ 2) := by rw [hK_rad]; ring
        _ = P.p * n := by rw [← n_eq_alpha_one_td P hα1]
    have h := congrArg (· ^ 2) hK2_rad2
    simpa only [mul_pow, ← pow_mul] using h
  -- Part 3: `β₂ ≤ 4 → 2 * g ^ 2 * (radical n) ^ 4 < 9 * q₀ ^ (4 - β₂) * n ^ 2`.
  have hpart3 : β₂ ≤ 4 → 2 * g ^ 2 * (radical n) ^ 4 < 9 * q₀ ^ (4 - β₂) * n ^ 2 := by
    intro hβ4
    have h2gp : 2 * (g * P.p) < 3 * q₀ ^ 4 :=
      hgp.symm ▸ two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 4
    have h4g2p2 : 4 * g ^ 2 * P.p ^ 2 < 9 * q₀ ^ 8 := by
      have h := Nat.pow_lt_pow_left h2gp (by decide : 2 ≠ 0)
      have hL : (2 * (g * P.p)) ^ 2 = 4 * g ^ 2 * P.p ^ 2 := by ring
      have hR : (3 * q₀ ^ 4) ^ 2 = 9 * q₀ ^ 8 := by ring
      rwa [hL, hR] at h
    have hmul : q₀ ^ (4 + β₂) * (2 * g ^ 2 * (radical n) ^ 4) <
        q₀ ^ (4 + β₂) * (9 * q₀ ^ (4 - β₂) * n ^ 2) := by
      have hq8 : q₀ ^ (4 + β₂) * q₀ ^ (4 - β₂) = q₀ ^ 8 := by
        rw [← pow_add, show 4 + β₂ + (4 - β₂) = 8 by omega]
      calc q₀ ^ (4 + β₂) * (2 * g ^ 2 * (radical n) ^ 4)
            < (2 * K ^ 4) * (2 * g ^ 2 * (radical n) ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hK4_gt
                (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hg1 2))
                  (pow_pos (radical_pos_td n) 4))
        _ = 4 * g ^ 2 * (K ^ 4 * (radical n) ^ 4) := by ring
        _ = (4 * g ^ 2 * P.p ^ 2) * n ^ 2 := by rw [hK4_rad4]; ring
        _ < (9 * q₀ ^ 8) * n ^ 2 := Nat.mul_lt_mul_of_pos_right h4g2p2 (pow_pos hperf.2 2)
        _ = q₀ ^ (4 + β₂) * (9 * q₀ ^ (4 - β₂) * n ^ 2) := by rw [← hq8]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 4: `q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4`.
  have hradM₂_sq : (radical M₂) ^ 2 ≤ M₂ := by
    have hpf_sub : M₂.primeFactors ⊆ S₂ := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS₂, hqr⟩ :=
        prime_dvd_finset_prod_td S₂ _ hr_pr (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub hqS₂)
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)
      exact heq ▸ hqS₂
    have hrad_le : radical M₂ ≤ ∏ r ∈ S₂, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).one_le
    calc (radical M₂) ^ 2 ≤ (∏ r ∈ S₂, r) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = ∏ r ∈ S₂, r ^ 2 := (Finset.prod_pow S₂ 2 _).symm
      _ ≤ ∏ r ∈ S₂, r ^ m'.factorization r := Finset.prod_le_prod fun r hr ↦
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).pos
            (Finset.mem_filter.mp hr).2.2
  have hrad_m'4 : (radical m') ^ 4 ≤ m' ^ 2 * M_rest ^ 2 := by
    have hrad2 : (radical m') ^ 2 ≤ m' * M_rest := by
      have hmul : radical m' ≤ radical M_rest * radical M₂ := by
        rw [hm'_split]; exact radical_mul_le hMrest_pos.ne' hM₂_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_rest * radical M₂) ^ 2 := Nat.pow_le_pow_left hmul 2
        _ = (radical M_rest) ^ 2 * (radical M₂) ^ 2 := by ring
        _ ≤ M_rest ^ 2 * M₂ :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (radical_le_self_td hMrest_pos) 2) hradM₂_sq
        _ = (M_rest * M₂) * M_rest := by ring
        _ = m' * M_rest := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2 2
    simpa only [mul_pow, ← pow_mul] using h
  have hqβ₂_rad4 : q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4 := by
    calc q₀ ^ β₂ * (radical m') ^ 4
          < (2 * M₂ ^ 2) * (radical m') ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hqβ₂_lt (pow_pos (radical_pos_td m') 4)
      _ ≤ (2 * M₂ ^ 2) * (m' ^ 2 * M_rest ^ 2) := Nat.mul_le_mul_left _ hrad_m'4
      _ = 2 * m' ^ 2 * (M_rest * M₂) ^ 2 := by ring
      _ = 2 * m' ^ 4 := by rw [← hm'_split]; ring
  -- Part 5: `β₂ = 0 → ∀ r ∈ m'.primeFactors, q₀ ∣ σ(r^(2 a_r)) → a_r = 1`.
  have hpart5 : β₂ = 0 → ∀ r ∈ m'.primeFactors, q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) →
      m'.factorization r = 1 := by
    intro hβ0 r hr hdiv
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr1 : 1 ≤ m'.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne1
    have hr2 : 2 ≤ m'.factorization r := by omega
    have hrS₂ : r ∈ S₂ := Finset.mem_filter.mpr ⟨hr, hdiv, hr2⟩
    have hM₂_split : M₂ = r ^ m'.factorization r * ∏ q ∈ S₂.erase r, q ^ m'.factorization q :=
      (Finset.mul_prod_erase S₂ _ hrS₂).symm
    have hcop_r : Nat.Coprime (r ^ m'.factorization r)
        (∏ q ∈ S₂.erase r, q ^ m'.factorization q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub (Finset.mem_erase.mp hq).2)
      exact ((Nat.coprime_primes hr_pr hq_pr).mpr (Finset.mem_erase.mp hq).1.symm).pow _ _
    have hσ_r_dvd : σ 1 (r ^ (2 * m'.factorization r)) ∣ σ 1 (M₂ ^ 2) := by
      have hM₂2 : M₂ ^ 2 = r ^ (2 * m'.factorization r) *
          (∏ q ∈ S₂.erase r, q ^ m'.factorization q) ^ 2 := by
        rw [hM₂_split, mul_pow, ← pow_mul, mul_comm (m'.factorization r) 2]
      rw [hM₂2, isMultiplicative_sigma.map_mul_of_coprime
        (by rw [mul_comm 2, pow_mul]; exact hcop_r.pow 2 2)]
      exact dvd_mul_right _ _
    have hge1 : 1 ≤ β₂ :=
      (hq₀_pr.dvd_iff_one_le_factorization hσM₂_pos.ne').mp (dvd_trans hdiv hσ_r_dvd)
    omega
  exact ⟨hK4_gt, hK4_rad4, hpart3, hqβ₂_rad4, hpart5⟩

/-- **Theorem 2 (`alpha_one_e0_two_f0_rad_atlas_zero_poly`, Zero-`Poly`, `H1 e₀ = 2, f = 0`)**:
Complete zero-`Poly` stratified radical atlas at `e₀ = 2, f = 0` (`¬ (q₀ ∣ P.p + 1)`),
indexed by `β₂ := e0TwoSquarefullVal P q₀`:
1. **100% Unconditional**:
   - `β₂ = 0 → (radical n : ℝ) ≤ C₀ * (n : ℝ) ^ ((29 : ℝ) / 50)` (`29/50 = 0.58 < 7/12`);
   - `4 ≤ β₂ → (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)`.
2. **Under `EffectiveABCConjectureStmt K` alone** (`β₂ ≥ 1`):
   for every `δ > 0`, `∃ C > 0`, `(radical n : ℝ) ≤ C * (n : ℝ) ^ ((14 : ℝ) / 25 + δ)` (`0.56 + δ`).
3. **Under `TruncatedVojtaSigmaSurfaceStmt` alone** (`1 ≤ β₂ ≤ 3`):
   for every `δ > 0`, `∃ C > 0`, `(radical n : ℝ) ≤ C * (n : ℝ) ^ ((16 : ℝ) / (28 + (β₂ : ℝ)) + δ)`
   (`16/29 + δ`, `8/15 + δ`, `16/31 + δ`). -/
theorem alpha_one_e0_two_f0_rad_atlas_zero_poly :
    (∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
        P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
        let β₂ := e0TwoSquarefullVal P q₀
        (β₂ = 0 → (radical n : ℝ) ≤ C₀ * (n : ℝ) ^ ((29 : ℝ) / 50)) ∧
        (4 ≤ β₂ → (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2))) ∧
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
          P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
          1 ≤ e0TwoSquarefullVal P q₀ →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((14 : ℝ) / 25 + δ)) ∧
    (TruncatedVojtaSigmaSurfaceStmt → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
          P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
          let β₂ := e0TwoSquarefullVal P q₀
          1 ≤ β₂ → β₂ ≤ 3 →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((16 : ℝ) / (28 + (β₂ : ℝ)) + δ)) := by
  -- Part 1: 100% Unconditional (`β₂ = 0` → `29/50` and `β₂ ≥ 4` → `1/2`).
  have hpart1 : ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
        P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
        let β₂ := e0TwoSquarefullVal P q₀
        (β₂ = 0 → (radical n : ℝ) ≤ C₀ * (n : ℝ) ^ ((29 : ℝ) / 50)) ∧
        (4 ≤ β₂ → (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    set C₀ : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / 4) * ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 100)
    refine ⟨C₀, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd hndvd ↦ ?_⟩
    intro β₂
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hσq4 : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := sigma_prime_pow_four_eq_td hq₀_pr
    have hp_dvd_poly : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hσq4 ▸ hp_dvd
    have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he2]; exact hp_dvd
    obtain ⟨_, _, hq₀3, _, _, _, _, _, _, _, _, h2h, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
    obtain ⟨hK4_gt, hK4_rad4, _, _, hβ0_imp⟩ :=
      e0_two_beta2_nat_core_td hodd hperf P hα1 hq₀_m he2 hp_dvd
    set K := P.m / radical P.m
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have h2p_lt : 2 * P.p < 3 * q₀ ^ 4 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_pp_pos_td hq₀_pr 4) hp_dvd))
        (two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 4)
    refine ⟨fun hβ0 ↦ ?_, fun hβ4 ↦ ?_⟩
    · -- `β₂ = 0`: `2 * rad^4 < 3 * p * n^2` + `alpha_one_e0_two_unconditional_subcubic_atlas`.
      have hq4_le_K4 : q₀ ^ 4 ≤ K ^ 4 := by
        have hK_eq := div_radical_eq_prod_sub_one_td (m_pos_td P)
        have hq_le_K : q₀ ≤ K := by
          dsimp only [K]; rw [hK_eq]
          have hsub : ({q₀} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hq₀_m
          calc q₀ = ∏ r ∈ ({q₀} : Finset ℕ), r ^ (P.m.factorization r - 1) := by
                rw [Finset.prod_singleton, he2, show 2 - 1 = 1 by decide, pow_one]
            _ ≤ ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) :=
                Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
                  one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
        exact Nat.pow_le_pow_left hq_le_K 4
      have h2rad4 : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
        have h2p_lt_3K4 : 2 * P.p < 3 * K ^ 4 :=
          lt_of_lt_of_le h2p_lt (Nat.mul_le_mul_left 3 hq4_le_K4)
        have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
          calc P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
            _ < (3 * K ^ 4) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right h2p_lt_3K4 (pow_pos (radical_pos_td n) 4)
            _ = 3 * (K ^ 4 * (radical n) ^ 4) := by ring
            _ = P.p * (3 * P.p * n ^ 2) := by rw [hK4_rad4]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hf0 : ((P.p + 1) / 2).factorization q₀ = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd; exact hndvd (by rw [← h2h]; exact dvd_mul_of_dvd_right hdvd 2)
      obtain ⟨_, _, hf0_atlas⟩ :=
        alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he2 hp_dvd_poly
      obtain ⟨_, hqt_imp, hβ0_atlas⟩ := hf0_atlas hf0
      have hp_le : (P.p : ℝ) ≤ ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25) *
          (n : ℝ) ^ ((8 : ℝ) / 25) := by
        by_cases hqt : q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4
        · have hp13 : (P.p : ℝ) ^ 13 ≤ (243 : ℝ) * (n : ℝ) ^ ((4 : ℝ)) := by
            have h := hqt_imp hqt
            have hnat : P.p ^ 13 ≤ 243 * n ^ 4 := by omega
            have hc : ((P.p ^ 13 : ℕ) : ℝ) ≤ ((243 * n ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
          have h1 := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by norm_num)
            (by decide : 0 < 13) hp13
          have hC_le : (243 : ℝ) ^ ((1 : ℝ) / 13) ≤
              ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25) := by
            have hpow : ((243 : ℝ) ^ ((1 : ℝ) / 13)) ^ (325 : ℕ) ≤
                (((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25)) ^ (325 : ℕ) := by
              rw [← Real.rpow_natCast ((243 : ℝ) ^ _) 325, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ _) 325,
                ← Real.rpow_mul (by positivity)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 325 ≠ 0) (by positivity) hpow
          exact h1.trans (mul_le_mul hC_le
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
            (by positivity) (by positivity))
        · have hp25_nat : P.p ^ 25 ≤ (3 ^ 9 * 726 ^ 4) * n ^ 8 := by
            have h := hβ0_atlas hqt (hβ0_imp hβ0); omega
          have hp25 : (P.p : ℝ) ^ 25 ≤ ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) * (n : ℝ) ^ ((8 : ℝ)) := by
            have hc : ((P.p ^ 25 : ℕ) : ℝ) ≤ (((3 ^ 9 * 726 ^ 4) * n ^ 8 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hp25_nat
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
          simpa only [Nat.cast_ofNat] using
            rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by positivity)
              (by decide : 0 < 25) hp25
      have hrad4_r : (radical n : ℝ) ^ 4 ≤
          ((3 / 2 : ℝ) * ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25)) *
            (n : ℝ) ^ ((58 : ℝ) / 25) := by
        have hcast : (radical n : ℝ) ^ 4 ≤ (3 / 2 : ℝ) * (P.p : ℝ) * (n : ℝ) ^ 2 := by
          have hc : ((2 * (radical n) ^ 4 : ℕ) : ℝ) ≤ ((3 * P.p * n ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr h2rad4.le
          push_cast at hc; linarith
        have hn_add : (n : ℝ) ^ ((8 : ℝ) / 25) * (n : ℝ) ^ 2 = (n : ℝ) ^ ((58 : ℝ) / 25) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; norm_num
        calc (radical n : ℝ) ^ 4 ≤ (3 / 2 : ℝ) * (P.p : ℝ) * (n : ℝ) ^ 2 := hcast
          _ ≤ (3 / 2 : ℝ) * (((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25) *
                (n : ℝ) ^ ((8 : ℝ) / 25)) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le (by norm_num)) (sq_nonneg _)
          _ = ((3 / 2 : ℝ) * ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25)) *
                ((n : ℝ) ^ ((8 : ℝ) / 25) * (n : ℝ) ^ 2) := by ring
          _ = _ := by rw [hn_add]
      have hroot := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by positivity)
        (by decide : 0 < 4) hrad4_r
      have hC_eq : ((3 / 2 : ℝ) * ((3 ^ 9 * 726 ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 25)) ^
            ((1 : ℝ) / ((4 : ℕ) : ℝ)) = C₀ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
        dsimp only [C₀]; norm_num
      have hexp_eq : ((58 : ℝ) / 25) / ((4 : ℕ) : ℝ) = (29 : ℝ) / 50 := by norm_num
      rwa [hC_eq, hexp_eq] at hroot
    · -- `4 ≤ β₂`: `q₀ ^ 8 < 2 * K ^ 4` gives `2 * rad^4 < 9 * n^2`, hence `rad ≤ 2 * n^(1/2)`.
      have hq8_lt : q₀ ^ 8 < 2 * K ^ 4 :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hq₀_pr.pos (by omega : 8 ≤ 4 + β₂)) hK4_gt
      have h4p2_lt : 4 * P.p ^ 2 < 9 * q₀ ^ 8 := by
        have h := Nat.pow_lt_pow_left h2p_lt (by decide : 2 ≠ 0)
        have hL : (2 * P.p) ^ 2 = 4 * P.p ^ 2 := by ring
        have hR : (3 * q₀ ^ 4) ^ 2 = 9 * q₀ ^ 8 := by ring
        rwa [hL, hR] at h
      have hrad4_lt : (radical n) ^ 4 < 16 * n ^ 2 := by
        have hmul : (2 * K ^ 4) * (radical n) ^ 4 < (2 * K ^ 4) * (16 * n ^ 2) := by
          calc (2 * K ^ 4) * (radical n) ^ 4 = 2 * (K ^ 4 * (radical n) ^ 4) := by ring
            _ = 2 * P.p ^ 2 * n ^ 2 := by rw [hK4_rad4]; ring
            _ < (9 * q₀ ^ 8) * n ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hperf.2 2)
            _ < (9 * (2 * K ^ 4)) * n ^ 2 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hq8_lt (by decide)) (pow_pos hperf.2 2)
            _ ≤ (2 * K ^ 4) * (16 * n ^ 2) := by
                have h1 : 9 * (2 * K ^ 4) * n ^ 2 = 9 * (2 * K ^ 4 * n ^ 2) := by ring
                have h2 : (2 * K ^ 4) * (16 * n ^ 2) = 16 * (2 * K ^ 4 * n ^ 2) := by ring
                omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hrad4_r : (radical n : ℝ) ^ 4 ≤ (16 : ℝ) * (n : ℝ) ^ ((2 : ℝ)) := by
        have hc : ((radical n ^ 4 : ℕ) : ℝ) ≤ ((16 * n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hrad4_lt.le
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
      have hroot := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by norm_num)
        (by decide : 0 < 4) hrad4_r
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h24 : (2 : ℝ) / ((4 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
      rwa [h16, h24] at hroot
  -- Part 2: `EffectiveABC` alone (`β₂ ≥ 1`): `rad(n) ≤ C * n ^ (14/25 + δ)`.
  have hpart2 : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
          P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
          1 ≤ e0TwoSquarefullVal P q₀ →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((14 : ℝ) / 25 + δ) := by
    intro K hABC δ hδ
    obtain ⟨C_p, hCp_pos, hP1_bd⟩ :=
      odd_perfect_largest_prime_sub_cubic_global_zero_poly K hABC ((16 / 3 : ℝ) * δ) (by positivity)
    set C : ℝ := ((243 / 2 : ℝ) * C_p ^ 3) ^ ((1 : ℝ) / 16)
    refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd _ hβ1 ↦ ?_⟩
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he2]; exact hp_dvd
    obtain ⟨_, _, hq₀3, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
    obtain ⟨hK4_gt, hK4_rad4, _, _, _⟩ :=
      e0_two_beta2_nat_core_td hodd hperf P hα1 hq₀_m he2 hp_dvd
    set K_m := P.m / radical P.m
    have h2p_lt : 2 * P.p < 3 * q₀ ^ 4 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_pp_pos_td hq₀_pr 4) hp_dvd))
        (two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 4)
    have hq5_lt : q₀ ^ 5 < 2 * K_m ^ 4 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right hq₀_pr.pos (by omega : 5 ≤ 4 + e0TwoSquarefullVal P q₀))
        hK4_gt
    have h2p5_lt : 2 * P.p ^ 5 < 243 * K_m ^ 16 := by
      have hpow5 : 32 * P.p ^ 5 < 243 * q₀ ^ 20 := by
        have h := Nat.pow_lt_pow_left h2p_lt (by decide : 5 ≠ 0)
        have hL : (2 * P.p) ^ 5 = 32 * P.p ^ 5 := by ring
        have hR : (3 * q₀ ^ 4) ^ 5 = 243 * q₀ ^ 20 := by ring
        rwa [hL, hR] at h
      have hpow4 : q₀ ^ 20 < 16 * K_m ^ 16 := by
        have h := Nat.pow_lt_pow_left hq5_lt (by decide : 4 ≠ 0)
        have hL : (q₀ ^ 5) ^ 4 = q₀ ^ 20 := by ring
        have hR : (2 * K_m ^ 4) ^ 4 = 16 * K_m ^ 16 := by ring
        rwa [hL, hR] at h
      have h16 : 16 * (2 * P.p ^ 5) < 16 * (243 * K_m ^ 16) := by
        calc 16 * (2 * P.p ^ 5) = 32 * P.p ^ 5 := by ring
          _ < 243 * q₀ ^ 20 := hpow5
          _ < 243 * (16 * K_m ^ 16) := Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
          _ = 16 * (243 * K_m ^ 16) := by ring
      exact Nat.lt_of_mul_lt_mul_left h16
    have h2rad16 : 2 * (radical n) ^ 16 < 243 * P.p ^ 3 * n ^ 8 := by
      have hK16_rad16 : K_m ^ 16 * (radical n) ^ 16 = P.p ^ 8 * n ^ 8 := by
        have h := congrArg (· ^ 4) hK4_rad4
        simpa only [mul_pow, ← pow_mul] using h
      have hmul : P.p ^ 5 * (2 * (radical n) ^ 16) < P.p ^ 5 * (243 * P.p ^ 3 * n ^ 8) := by
        calc P.p ^ 5 * (2 * (radical n) ^ 16)
              = (2 * P.p ^ 5) * (radical n) ^ 16 := by ring
          _ < (243 * K_m ^ 16) * (radical n) ^ 16 :=
              Nat.mul_lt_mul_of_pos_right h2p5_lt (pow_pos (radical_pos_td n) 16)
          _ = 243 * (K_m ^ 16 * (radical n) ^ 16) := by ring
          _ = 243 * (P.p ^ 8 * n ^ 8) := by rw [hK16_rad16]
          _ = P.p ^ 5 * (243 * P.p ^ 3 * n ^ 8) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp_mem_n : P.p ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self _ _
    have hp_le_P1 : (P.p : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) :=
      Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_td hp_mem_n)
    have hp_bd : (P.p : ℝ) ≤ C_p * (n : ℝ) ^ ((8 : ℝ) / 25 + (16 / 3 : ℝ) * δ) :=
      hp_le_P1.trans (hP1_bd n hodd hperf)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hrad16_r : (radical n : ℝ) ^ 16 ≤
        ((243 / 2 : ℝ) * C_p ^ 3) * (n : ℝ) ^ ((224 : ℝ) / 25 + 16 * δ) := by
      have hcast : (radical n : ℝ) ^ 16 ≤ (243 / 2 : ℝ) * (P.p : ℝ) ^ 3 * (n : ℝ) ^ 8 := by
        have hc : ((2 * (radical n) ^ 16 : ℕ) : ℝ) ≤ ((243 * P.p ^ 3 * n ^ 8 : ℕ) : ℝ) :=
          Nat.cast_le.mpr h2rad16.le
        push_cast at hc; linarith
      have hp3 : (P.p : ℝ) ^ 3 ≤ C_p ^ 3 * (n : ℝ) ^ ((24 : ℝ) / 25 + 16 * δ) := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_bd 3
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hn_pos.le] at h
        have hexp : ((8 : ℝ) / 25 + (16 / 3 : ℝ) * δ) * (3 : ℕ) = (24 : ℝ) / 25 + 16 * δ := by
          push_cast; ring
        rwa [hexp] at h
      have hn_add : (n : ℝ) ^ ((24 : ℝ) / 25 + 16 * δ) * (n : ℝ) ^ 8 =
          (n : ℝ) ^ ((224 : ℝ) / 25 + 16 * δ) := by
        rw [← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      calc (radical n : ℝ) ^ 16 ≤ (243 / 2 : ℝ) * (P.p : ℝ) ^ 3 * (n : ℝ) ^ 8 := hcast
        _ ≤ (243 / 2 : ℝ) * (C_p ^ 3 * (n : ℝ) ^ ((24 : ℝ) / 25 + 16 * δ)) * (n : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp3 (by norm_num)) (by positivity)
        _ = ((243 / 2 : ℝ) * C_p ^ 3) * ((n : ℝ) ^ ((24 : ℝ) / 25 + 16 * δ) * (n : ℝ) ^ 8) := by ring
        _ = _ := by rw [hn_add]
    have hroot := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by positivity)
      (by decide : 0 < 16) hrad16_r
    have hexp : ((224 : ℝ) / 25 + 16 * δ) / ((16 : ℕ) : ℝ) = (14 : ℝ) / 25 + δ := by
      push_cast; ring
    have hC_eq : ((243 / 2 : ℝ) * C_p ^ 3) ^ ((1 : ℝ) / ((16 : ℕ) : ℝ)) = C := by
      dsimp only [C]; norm_num
    rwa [hC_eq, hexp] at hroot
  -- Part 3: `TruncatedVojtaSigmaSurfaceStmt` alone (`1 ≤ β₂ ≤ 3`): `16 / (28 + β₂) + δ`.
  have hpart3 : TruncatedVojtaSigmaSurfaceStmt → ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
          P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
          P.p ∣ σ 1 (q₀ ^ 4) → ¬ (q₀ ∣ P.p + 1) →
          let β₂ := e0TwoSquarefullVal P q₀
          1 ≤ β₂ → β₂ ≤ 3 →
          (radical n : ℝ) ≤ C * (n : ℝ) ^ ((16 : ℝ) / (28 + (β₂ : ℝ)) + δ) := by
    intro hTV δ hδ
    obtain ⟨C_tv, hCtv_pos, hTV_bd⟩ := hirzebruch_vojta_opn_master_ineq hTV 2 (by decide) hδ
    set M_const : ℝ := (9 / 2 : ℝ) ^ (31 : ℕ) * (max 1 (32 * C_tv ^ 4)) ^ (3 : ℕ)
    have hM_ge1 : (1 : ℝ) ≤ M_const := by
      have h1 : (1 : ℝ) ≤ (9 / 2 : ℝ) ^ (31 : ℕ) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (max 1 (32 * C_tv ^ 4)) ^ (3 : ℕ) := one_le_pow₀ (le_max_left _ _)
      dsimp only [M_const]; nlinarith
    refine ⟨M_const, by linarith, fun n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd hndvd hβ1 hβ3 ↦ ?_⟩
    set β₂ := e0TwoSquarefullVal P q₀
    set m' := P.m / q₀ ^ 2
    set g := σ 1 (q₀ ^ 4) / P.p
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he2]; exact hp_dvd
    obtain ⟨_, _, hq₀3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hg1_raw, _, _,
      _, _, _, _, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
    have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
    have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
    have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he2] using hcop_qm'_raw
    have hgp : g * P.p = σ 1 (q₀ ^ 4) := by have h := hσq_raw; rw [he2] at h; exact h.symm
    have hg1 : 1 ≤ g := by simpa only [he2] using hg1_raw
    obtain ⟨_, _, hKrad, hqβ₂_rad4, _⟩ :=
      e0_two_beta2_nat_core_td hodd hperf P hα1 hq₀_m he2 hp_dvd
    have hKrad_nat : 2 * g ^ 2 * (radical n) ^ 4 < 9 * q₀ ^ (4 - β₂) * n ^ 2 :=
      hKrad (by omega)
    -- `radical (P.p + 1) ≤ 2 * radical m'` (since `¬ q₀ ∣ P.p + 1`).
    have hrad_p1_le : radical (P.p + 1) ≤ 2 * radical m' :=
      radical_le_of_prime_dvd_td (Nat.mul_pos (by decide) (radical_pos_td m')) fun r hr hrdvd ↦ by
        rw [p_add_one_eq_td P hα1] at hrdvd
        have hr_ne : r ≠ q₀ := fun h ↦ hndvd (by rw [← h, p_add_one_eq_td P hα1]; exact hrdvd)
        have hrm_to_m' : r ∣ P.m → r ∣ 2 * radical m' := fun hm ↦ by
          rw [hm_eq] at hm
          have hrm' : r ∣ m' :=
            (((Nat.coprime_primes hr hq₀_pr).mpr hr_ne).pow_right 2).dvd_of_dvd_mul_left hm
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
            (Nat.mem_primeFactors.mpr ⟨hr, hrm', hm'_pos.ne'⟩)) 2
        rcases hr.dvd_mul.mp hrdvd with h2s | hv2
        · rcases hr.dvd_mul.mp h2s with hr2 | hrs
          · exact dvd_mul_of_dvd_left hr2 _
          · exact hrm_to_m' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v)
        · exact hrm_to_m' (dvd_mul_of_dvd_right (hr.dvd_of_dvd_pow hv2) (P.s * P.u))
    -- From `hirzebruch_vojta_opn_master_ineq`: `q₀^(28 + β₂) ≤ (32 * C_tv^4) * g^6 * n^(2 + δ)`.
    have htv_raw := (hTV_bd n P q₀ hα1 hq₀_m he2 hp_dvd).1
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hq4_le_n : (q₀ : ℝ) ^ 4 ≤ (n : ℝ) := by
      have hnat : q₀ ^ 4 ≤ n := by
        rw [n_eq_alpha_one_td P hα1, hm_eq]
        calc q₀ ^ 4 = 1 * (q₀ ^ 2 * 1) ^ 2 := by ring
          _ ≤ P.p * (q₀ ^ 2 * m') ^ 2 :=
              Nat.mul_le_mul P.hp_prime.one_le
                (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hm'_pos) 2)
      exact_mod_cast hnat
    have hq4δ_le : (q₀ : ℝ) ^ (4 * δ) ≤ (n : ℝ) ^ δ := by
      have h := Real.rpow_le_rpow (pow_nonneg hq₀_pos.le 4) hq4_le_n hδ.le
      rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_mul hq₀_pos.le] at h
      simpa only [Nat.cast_ofNat] using h
    have hq28_le : (q₀ : ℝ) ^ (28 + β₂) ≤ (32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ (2 + δ) := by
      have hradg_le : (radical g : ℝ) ≤ (g : ℝ) := by exact_mod_cast radical_le_self_td hg1
      have hstep1 : (q₀ : ℝ) ^ ((3 : ℝ) - δ) ≤ 2 * C_tv * (g : ℝ) * (radical m' : ℝ) := by
        have htv' : (q₀ : ℝ) ^ ((3 : ℝ) - δ) ≤ C_tv * (radical g : ℝ) * (radical (P.p + 1) : ℝ) := by
          simpa only [show (2 * (2 : ℕ) : ℝ) - 1 - δ = (3 : ℝ) - δ by norm_num] using htv_raw
        calc (q₀ : ℝ) ^ ((3 : ℝ) - δ)
              ≤ C_tv * (radical g : ℝ) * (radical (P.p + 1) : ℝ) := htv'
          _ ≤ C_tv * (g : ℝ) * (2 * (radical m' : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hradg_le hCtv_pos.le)
                (by exact_mod_cast hrad_p1_le) (Nat.cast_nonneg _) (by positivity)
          _ = 2 * C_tv * (g : ℝ) * (radical m' : ℝ) := by ring
      have hstep4 : (q₀ : ℝ) ^ (12 : ℕ) * (q₀ : ℝ) ^ (-(4 * δ)) ≤
          16 * C_tv ^ 4 * (g : ℝ) ^ 4 * (radical m' : ℝ) ^ 4 := by
        have h := pow_le_pow_left₀ (by positivity) hstep1 4
        rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 4, ← Real.rpow_mul hq₀_pos.le,
          show ((3 : ℝ) - δ) * (4 : ℕ) = (12 : ℝ) + -(4 * δ) by push_cast; ring,
          Real.rpow_add hq₀_pos, Real.rpow_ofNat] at h
        exact h.trans (by ring_nf; exact le_rfl)
      have hqβm'4 : (q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4 ≤ 2 * (m' : ℝ) ^ 4 := by
        exact_mod_cast hqβ₂_rad4.le
      have hq4_le_gp : (q₀ : ℝ) ^ 4 ≤ (g : ℝ) * (P.p : ℝ) := by
        have hnat : q₀ ^ 4 ≤ g * P.p := hgp.symm ▸ (prime_pow_lt_sigma_td hq₀_pr (by decide)).le
        exact_mod_cast hnat
      have hn_r : (n : ℝ) = (P.p : ℝ) * (q₀ : ℝ) ^ 4 * (m' : ℝ) ^ 2 := by
        have hnat : n = P.p * q₀ ^ 4 * m' ^ 2 := by
          conv_lhs => rw [n_eq_alpha_one_td P hα1]
          rw [hm_eq]; ring
        exact_mod_cast hnat
      have h28_raw : (q₀ : ℝ) ^ (28 + β₂) * (q₀ : ℝ) ^ (-(4 * δ)) ≤
          (32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ 2 := by
        have hq8_le_g2p2 : (q₀ : ℝ) ^ 8 ≤ (g : ℝ) ^ 2 * (P.p : ℝ) ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hq4_le_gp 2
          simpa only [mul_pow, ← pow_mul] using h
        have hmul1 : (q₀ : ℝ) ^ (12 + β₂) * (q₀ : ℝ) ^ (-(4 * δ)) ≤
            32 * C_tv ^ 4 * (g : ℝ) ^ 4 * (m' : ℝ) ^ 4 := by
          calc (q₀ : ℝ) ^ (12 + β₂) * (q₀ : ℝ) ^ (-(4 * δ))
                = (q₀ : ℝ) ^ β₂ * ((q₀ : ℝ) ^ 12 * (q₀ : ℝ) ^ (-(4 * δ))) := by
                  rw [pow_add]; ring
            _ ≤ (q₀ : ℝ) ^ β₂ * (16 * C_tv ^ 4 * (g : ℝ) ^ 4 * (radical m' : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hstep4 (by positivity)
            _ = (16 * C_tv ^ 4 * (g : ℝ) ^ 4) * ((q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4) := by ring
            _ ≤ (16 * C_tv ^ 4 * (g : ℝ) ^ 4) * (2 * (m' : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hqβm'4 (by positivity)
            _ = 32 * C_tv ^ 4 * (g : ℝ) ^ 4 * (m' : ℝ) ^ 4 := by ring
        calc (q₀ : ℝ) ^ (28 + β₂) * (q₀ : ℝ) ^ (-(4 * δ))
              = (q₀ : ℝ) ^ 8 * (q₀ : ℝ) ^ 8 * ((q₀ : ℝ) ^ (12 + β₂) * (q₀ : ℝ) ^ (-(4 * δ))) := by
                have hq : (q₀ : ℝ) ^ (28 + β₂) = (q₀ : ℝ) ^ 8 * (q₀ : ℝ) ^ 8 * (q₀ : ℝ) ^ (12 + β₂) := by
                  rw [← pow_add, ← pow_add, show 8 + 8 + (12 + β₂) = 28 + β₂ by omega]
                rw [hq]; ring
          _ ≤ ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 2) * (q₀ : ℝ) ^ 8 *
                (32 * C_tv ^ 4 * (g : ℝ) ^ 4 * (m' : ℝ) ^ 4) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hq8_le_g2p2 (by positivity)) hmul1
                (by positivity) (by positivity)
          _ = (32 * C_tv ^ 4) * (g : ℝ) ^ 6 * ((P.p : ℝ) * (q₀ : ℝ) ^ 4 * (m' : ℝ) ^ 2) ^ 2 := by ring
          _ = (32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ 2 := by rw [← hn_r]
      calc (q₀ : ℝ) ^ (28 + β₂)
            = ((q₀ : ℝ) ^ (28 + β₂) * (q₀ : ℝ) ^ (-(4 * δ))) * (q₀ : ℝ) ^ (4 * δ) := by
              rw [mul_assoc, ← Real.rpow_add hq₀_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ ((32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ 2) * (n : ℝ) ^ δ :=
            mul_le_mul h28_raw hq4δ_le (by positivity) (by positivity)
        _ = (32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ (2 + δ) := by
            rw [Real.rpow_add hn_pos, Real.rpow_ofNat]; ring
    -- Combine `g^2 * rad^4 ≤ (9/2) * q₀^(4 - β₂) * n^2` with `q₀^(28 + β₂) ≤ (32 C_tv^4) * g^6 * n^(2 + δ)`.
    have hKrad_r : (g : ℝ) ^ 2 * (radical n : ℝ) ^ 4 ≤
        (9 / 2 : ℝ) * (q₀ : ℝ) ^ (4 - β₂) * (n : ℝ) ^ 2 := by
      have hc : ((2 * g ^ 2 * (radical n) ^ 4 : ℕ) : ℝ) ≤ ((9 * q₀ ^ (4 - β₂) * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hKrad_nat.le
      push_cast at hc; linarith
    have hpow_rad : (radical n : ℝ) ^ (4 * (28 + β₂)) ≤
        M_const * (n : ℝ) ^ ((64 : ℝ) + ((4 - β₂ : ℕ) : ℝ) * δ) := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hg_pos (6 * (4 - β₂)))
      have hg_dom : (g : ℝ) ^ (6 * (4 - β₂)) ≤ (g : ℝ) ^ (2 * (28 + β₂)) :=
        pow_le_pow_right₀ hg_ge1 (by omega)
      have h1 := pow_le_pow_left₀ (by positivity) hKrad_r (28 + β₂)
      have h2 := pow_le_pow_left₀ (by positivity) hq28_le (4 - β₂)
      have hL : ((g : ℝ) ^ 2 * (radical n : ℝ) ^ 4) ^ (28 + β₂) =
          (g : ℝ) ^ (2 * (28 + β₂)) * (radical n : ℝ) ^ (4 * (28 + β₂)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      have hq_exp : ((q₀ : ℝ) ^ (4 - β₂)) ^ (28 + β₂) = ((q₀ : ℝ) ^ (28 + β₂)) ^ (4 - β₂) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have hcoeff_le : (9 / 2 : ℝ) ^ (28 + β₂) * (32 * C_tv ^ 4) ^ (4 - β₂) ≤ M_const := by
        dsimp only [M_const]
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ?_ (by positivity) (by positivity)
        calc (32 * C_tv ^ 4) ^ (4 - β₂) ≤ (max 1 (32 * C_tv ^ 4)) ^ (4 - β₂) :=
              pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
          _ ≤ (max 1 (32 * C_tv ^ 4)) ^ (3 : ℕ) :=
              pow_le_pow_right₀ (le_max_left _ _) (by omega)
      have hn_comb : ((n : ℝ) ^ (2 + δ)) ^ (4 - β₂) * ((n : ℝ) ^ 2) ^ (28 + β₂) =
          (n : ℝ) ^ ((64 : ℝ) + ((4 - β₂ : ℕ) : ℝ) * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (2 + δ)) (4 - β₂), ← Real.rpow_mul hn_pos.le,
          ← pow_mul, ← Real.rpow_natCast (n : ℝ) (2 * (28 + β₂)), ← Real.rpow_add hn_pos]
        congr 1
        have hnat : 2 * (4 - β₂) + 2 * (28 + β₂) = 64 := by omega
        have hc : ((2 * (4 - β₂) + 2 * (28 + β₂) : ℕ) : ℝ) = (64 : ℝ) := by exact_mod_cast hnat
        push_cast at hc ⊢; linarith
      calc (g : ℝ) ^ (6 * (4 - β₂)) * (radical n : ℝ) ^ (4 * (28 + β₂))
            ≤ (g : ℝ) ^ (2 * (28 + β₂)) * (radical n : ℝ) ^ (4 * (28 + β₂)) :=
              mul_le_mul_of_nonneg_right hg_dom (by positivity)
        _ = ((g : ℝ) ^ 2 * (radical n : ℝ) ^ 4) ^ (28 + β₂) := hL.symm
        _ ≤ ((9 / 2 : ℝ) * (q₀ : ℝ) ^ (4 - β₂) * (n : ℝ) ^ 2) ^ (28 + β₂) := h1
        _ = (9 / 2 : ℝ) ^ (28 + β₂) * ((q₀ : ℝ) ^ (28 + β₂)) ^ (4 - β₂) *
              ((n : ℝ) ^ 2) ^ (28 + β₂) := by rw [mul_pow, mul_pow, hq_exp]
        _ ≤ (9 / 2 : ℝ) ^ (28 + β₂) * (((32 * C_tv ^ 4) * (g : ℝ) ^ 6 * (n : ℝ) ^ (2 + δ)) ^ (4 - β₂)) *
              ((n : ℝ) ^ 2) ^ (28 + β₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
        _ = (g : ℝ) ^ (6 * (4 - β₂)) *
              (((9 / 2 : ℝ) ^ (28 + β₂) * (32 * C_tv ^ 4) ^ (4 - β₂)) *
                (((n : ℝ) ^ (2 + δ)) ^ (4 - β₂) * ((n : ℝ) ^ 2) ^ (28 + β₂))) := by
            rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ ≤ (g : ℝ) ^ (6 * (4 - β₂)) *
              (M_const * (n : ℝ) ^ ((64 : ℝ) + ((4 - β₂ : ℕ) : ℝ) * δ)) := by
            rw [hn_comb]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)) (by positivity)
    have hroot := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by linarith)
      (by omega : 0 < 4 * (28 + β₂)) hpow_rad
    have hM_root : M_const ^ ((1 : ℝ) / ((4 * (28 + β₂) : ℕ) : ℝ)) ≤ M_const := by
      calc M_const ^ ((1 : ℝ) / ((4 * (28 + β₂) : ℕ) : ℝ))
            ≤ M_const ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 4 * (28 + β₂)))
        _ = M_const := Real.rpow_one _
    have hexp_le : ((64 : ℝ) + ((4 - β₂ : ℕ) : ℝ) * δ) / ((4 * (28 + β₂) : ℕ) : ℝ) ≤
        (16 : ℝ) / (28 + (β₂ : ℝ)) + δ := by
      have hden_pos : (0 : ℝ) < 28 + (β₂ : ℝ) := by positivity
      have hden4 : ((4 * (28 + β₂) : ℕ) : ℝ) = 4 * (28 + (β₂ : ℝ)) := by push_cast; ring
      have h4mb : ((4 - β₂ : ℕ) : ℝ) ≤ 4 * (28 + (β₂ : ℝ)) := by
        have hnat : 4 - β₂ ≤ 4 * (28 + β₂) := by omega
        exact_mod_cast hnat
      rw [hden4, add_div, show (64 : ℝ) / (4 * (28 + (β₂ : ℝ))) = (16 : ℝ) / (28 + (β₂ : ℝ)) by
        field_simp; ring]
      have hfrac : ((4 - β₂ : ℕ) : ℝ) * δ / (4 * (28 + (β₂ : ℝ))) ≤ δ := by
        rw [div_le_iff₀ (by positivity), mul_comm δ]
        exact mul_le_mul_of_nonneg_right h4mb hδ.le
      linarith
    exact hroot.trans (mul_le_mul hM_root
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (by positivity) (by linarith))
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Block 3 — Pell-7 `EffectiveABC` Master Inequality (`e₀ = 1, f = 0`) -/

/-- **Theorem 3 (`alpha_one_e1_pell7_effective_abc_master`, Zero-`Poly`, `EffectiveABC` alone)**:
For `P.α = 1`, `e₀ = 1`, `P.p ∣ σ 1 (q₀ ^ 2)`, `¬ (q₀ ∣ P.p + 1)` (`f = 0`), with
`g := eulerGeneratorCofactor P q₀` and `m' := P.m / q₀`, every `ε > 0` satisfies
`(q₀ : ℝ) ^ (1 - ε) < ((42 : ℝ) ^ (1 + ε) / 4) * K ε * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε)`. -/
theorem alpha_one_e1_pell7_effective_abc_master
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (ε : ℝ) (hε : 0 < ε)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ 2))
    (hndvd : ¬ (q₀ ∣ P.p + 1)) :
    let g := eulerGeneratorCofactor P q₀
    let m' := P.m / q₀
    (q₀ : ℝ) ^ (1 - ε) <
      ((42 : ℝ) ^ (1 + ε) / 4) * K ε * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε) := by
  intro g m'
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    rw [he1, mul_one]; exact hp_dvd
  obtain ⟨hq₀_pr, _, hq₀3, _, hm_eq_raw, hm'_pos_raw, hcop_qm'_raw, hσq_raw, hg1_raw, _,
    hcop_qg_raw, _, _, hd_eq_raw, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hg_eq : g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p := rfl
  have hm_eq : P.m = q₀ * m' := by simpa only [he1, pow_one] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he1, pow_one] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he1, pow_one] using hcop_qm'_raw
  have hg1 : 1 ≤ g := by rwa [← hg_eq] at hg1_raw
  have hcop_qg : Nat.Coprime q₀ g := by rwa [← hg_eq] at hcop_qg_raw
  have hd_eq : P.index = g * σ 1 (m' ^ 2) := by
    rw [← hg_eq] at hd_eq_raw; simpa only [he1, pow_one] using hd_eq_raw
  have hgp : g * P.p = q₀ ^ 2 + q₀ + 1 := by
    rw [← hg_eq, he1, mul_one, sigma_prime_pow_two_eq_td hq₀_pr] at hσq_raw
    exact hσq_raw.symm
  -- Core Pell-7 identity: `(2 * q₀ + 1) ^ 2 + (4 * g + 3) = 8 * g * P.s * P.v ^ 2`.
  have hpell_eq : (2 * q₀ + 1) ^ 2 + (4 * g + 3) = 8 * g * P.s * P.v ^ 2 := by
    have hp1 : P.p + 1 = 2 * P.s * P.v ^ 2 := p_add_one_eq_td P hα1
    calc (2 * q₀ + 1) ^ 2 + (4 * g + 3)
          = 4 * (q₀ ^ 2 + q₀ + 1) + 4 * g := by ring
      _ = 4 * (g * P.p) + 4 * g := by rw [← hgp]
      _ = 4 * g * (P.p + 1) := by ring
      _ = 4 * g * (2 * P.s * P.v ^ 2) := by rw [hp1]
      _ = 8 * g * P.s * P.v ^ 2 := by ring
  -- Divide by `d = gcd((2*q₀ + 1)^2, 4*g + 3)`.
  set d := Nat.gcd ((2 * q₀ + 1) ^ 2) (4 * g + 3)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hd_dvd_1 : d ∣ (2 * q₀ + 1) ^ 2 := Nat.gcd_dvd_left _ _
  have hd_dvd_2 : d ∣ 4 * g + 3 := Nat.gcd_dvd_right _ _
  have hd_dvd_3 : d ∣ 8 * g * P.s * P.v ^ 2 := hpell_eq ▸ dvd_add hd_dvd_1 hd_dvd_2
  set A := (2 * q₀ + 1) ^ 2 / d
  set B := (4 * g + 3) / d
  set C := (8 * g * P.s * P.v ^ 2) / d
  have hdA : d * A = (2 * q₀ + 1) ^ 2 := Nat.mul_div_cancel' hd_dvd_1
  have hdB : d * B = 4 * g + 3 := Nat.mul_div_cancel' hd_dvd_2
  have hdC : d * C = 8 * g * P.s * P.v ^ 2 := Nat.mul_div_cancel' hd_dvd_3
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_dvd_1) hd_pos
  have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_2) hd_pos
  have hC_pos : 0 < C := Nat.div_pos
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hg1) P.hs_pos) (pow_pos P.hv_pos 2))
      hd_dvd_3) hd_pos
  have hAB_eq : A + B = C := Nat.mul_left_cancel hd_pos (by rw [mul_add, hdA, hdB, hdC, hpell_eq])
  have hcop_AB : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hd_pos
  -- Bound `radical (A * B * C)` via `radical A ≤ 2*q₀ + 1`, `radical B ≤ B`, `radical C ≤ 2 * rad m'`.
  have hradA : radical A ≤ 2 * q₀ + 1 :=
    radical_le_of_prime_dvd_td (by omega : 0 < 2 * q₀ + 1) fun r hr hrA ↦ by
      have hA_dvd : A ∣ (2 * q₀ + 1) ^ 2 := ⟨d, by rw [mul_comm A d, hdA]⟩
      exact hr.dvd_of_dvd_pow (dvd_trans hrA hA_dvd)
  have hradB : radical B ≤ B := radical_le_self_td hB_pos
  have hradC : radical C ≤ 2 * radical m' :=
    radical_le_of_prime_dvd_td (Nat.mul_pos (by decide) (radical_pos_td m')) fun r hr hrC ↦ by
      have hC_dvd : C ∣ 8 * g * P.s * P.v ^ 2 := ⟨d, by rw [mul_comm C d, hdC]⟩
      have hr8 : r ∣ 8 * g * P.s * P.v ^ 2 := dvd_trans hrC hC_dvd
      have hrm_to_m' : r ∣ P.m → r ≠ q₀ → r ∣ 2 * radical m' := fun hm hne ↦ by
        rw [hm_eq] at hm
        have hrm' : r ∣ m' := ((Nat.coprime_primes hr hq₀_pr).mpr hne).dvd_of_dvd_mul_left hm
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
          (Nat.mem_primeFactors.mpr ⟨hr, hrm', hm'_pos.ne'⟩)) 2
      rcases hr.dvd_mul.mp hr8 with hr8gs | hrv2
      · rcases hr.dvd_mul.mp hr8gs with hr8g | hrs
        · rcases hr.dvd_mul.mp hr8g with hr8' | hrg
          · exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow (by simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using hr8')) _
          · have hne : r ≠ q₀ := fun heq ↦
              (hq₀_pr.coprime_iff_not_dvd.mp hcop_qg) (heq ▸ hrg)
            have hrm2 : r ∣ P.m ^ 2 := by
              have hrd : r ∣ P.index := dvd_trans hrg ⟨σ 1 (m' ^ 2), hd_eq⟩
              exact dvd_trans hrd ⟨P.s * P.v ^ 2, by dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring⟩
            exact hrm_to_m' (hr.dvd_of_dvd_pow hrm2) hne
        · have hne : r ≠ q₀ := fun heq ↦ hndvd (by
            rw [p_add_one_eq_td P hα1]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (heq ▸ hrs) 2) _)
          exact hrm_to_m' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v) hne
      · have hrv : r ∣ P.v := hr.dvd_of_dvd_pow hrv2
        have hne : r ≠ q₀ := fun heq ↦ hndvd (by
          rw [p_add_one_eq_td P hα1]
          exact dvd_mul_of_dvd_right (heq ▸ hrv2) _)
        exact hrm_to_m' (dvd_mul_of_dvd_right hrv (P.s * P.u)) hne
  have hd_rad_le : d * radical (A * B * C) ≤ 42 * q₀ * g * radical m' := by
    have hrad_abc : radical (A * B * C) ≤ (2 * q₀ + 1) * B * (2 * radical m') :=
      calc radical (A * B * C) ≤ radical (A * B) * radical C :=
            radical_mul_le (Nat.mul_pos hA_pos hB_pos).ne' hC_pos.ne'
        _ ≤ (radical A * radical B) * radical C :=
            Nat.mul_le_mul_right _ (radical_mul_le hA_pos.ne' hB_pos.ne')
        _ ≤ ((2 * q₀ + 1) * B) * (2 * radical m') :=
            Nat.mul_le_mul (Nat.mul_le_mul hradA hradB) hradC
    calc d * radical (A * B * C)
          ≤ d * ((2 * q₀ + 1) * B * (2 * radical m')) := Nat.mul_le_mul_left d hrad_abc
      _ = 2 * (2 * q₀ + 1) * (d * B) * radical m' := by ring
      _ = 2 * (2 * q₀ + 1) * (4 * g + 3) * radical m' := by rw [hdB]
      _ ≤ 2 * (3 * q₀) * (7 * g) * radical m' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul_left 2 (by omega : 2 * q₀ + 1 ≤ 3 * q₀))
            (by omega : 4 * g + 3 ≤ 7 * g))
      _ = 42 * q₀ * g * radical m' := by ring
  -- Apply `EffectiveABCConjectureStmt K` and cancel `4 * q₀ ^ (1 + ε)`.
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  have habc := hABC_tri A B C hA_pos hB_pos hAB_eq hcop_AB
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hradm'_pos : (0 : ℝ) < (radical m' : ℝ) := by exact_mod_cast radical_pos_td m'
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have h4q2_lt : 4 * (q₀ : ℝ) ^ 2 < (d : ℝ) * (C : ℝ) := by
    have hnat : 4 * q₀ ^ 2 < d * C := by
      rw [hdC, ← hpell_eq]
      have hid : (2 * q₀ + 1) ^ 2 + (4 * g + 3) = 4 * q₀ ^ 2 + 4 * q₀ + 4 * g + 4 := by ring
      omega
    have hc : ((4 * q₀ ^ 2 : ℕ) : ℝ) < ((d * C : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hd_le_pow : (d : ℝ) ≤ (d : ℝ) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hrad_r : (d : ℝ) * (radical (A * B * C) : ℝ) ≤ 42 * (q₀ : ℝ) * (g : ℝ) * (radical m' : ℝ) := by
    have hc : ((d * radical (A * B * C) : ℕ) : ℝ) ≤ ((42 * q₀ * g * radical m' : ℕ) : ℝ) :=
      Nat.cast_le.mpr hd_rad_le
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
  have hstep : (4 * (q₀ : ℝ) ^ (1 + ε)) * (q₀ : ℝ) ^ (1 - ε) <
      (4 * (q₀ : ℝ) ^ (1 + ε)) *
        (((42 : ℝ) ^ (1 + ε) / 4) * K ε * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε)) := by
    have hq_split : (q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 - ε) = (q₀ : ℝ) ^ 2 := by
      rw [← Real.rpow_add hq₀_pos, show (1 + ε) + (1 - ε) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have h42_split : (42 * (q₀ : ℝ) * (g : ℝ) * (radical m' : ℝ)) ^ (1 + ε) =
        (42 : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ε) * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε) := by
      rw [Real.mul_rpow (by positivity) hradm'_pos.le,
        Real.mul_rpow (by positivity) hg_pos.le,
        Real.mul_rpow (by norm_num) hq₀_pos.le]
    calc (4 * (q₀ : ℝ) ^ (1 + ε)) * (q₀ : ℝ) ^ (1 - ε)
          = 4 * ((q₀ : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 - ε)) := by ring
      _ = 4 * (q₀ : ℝ) ^ 2 := by rw [hq_split]
      _ < (d : ℝ) * (C : ℝ) := h4q2_lt
      _ < (d : ℝ) * (K ε * (radical (A * B * C) : ℝ) ^ (1 + ε)) :=
          mul_lt_mul_of_pos_left habc hd_pos_r
      _ = K ε * ((d : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε)) := by ring
      _ ≤ K ε * ((d : ℝ) ^ (1 + ε) * (radical (A * B * C) : ℝ) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hd_le_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            hK_pos.le
      _ = K ε * ((d : ℝ) * (radical (A * B * C) : ℝ)) ^ (1 + ε) := by
          rw [Real.mul_rpow hd_pos_r.le (Nat.cast_nonneg _)]
      _ ≤ K ε * (42 * (q₀ : ℝ) * (g : ℝ) * (radical m' : ℝ)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hrad_r (by linarith)) hK_pos.le
      _ = (4 * (q₀ : ℝ) ^ (1 + ε)) *
            (((42 : ℝ) ^ (1 + ε) / 4) * K ε * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε)) := by
          rw [h42_split]; ring
  exact lt_of_mul_lt_mul_left hstep (by positivity)

/-! ### Block 4 — Global Zero-`Poly` `q₀ % 3 = 2` `2/7 + δ` & `4/7 + δ` Smash (ALL `e₀ ≥ 1`) -/

/-- Local pure-`ℕ` reproof of `mod3_eq2_radical_m'_bound` from public
`alpha_one_q0_mod3_eq2_unconditional_radical`:
`2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 ∧ k * P.p ^ 3 < 5 * n`. -/
private theorem mod3_eq2_radical_m'_bound_td
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hmod2 : q₀ % 3 = 2) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 ∧
    k * P.p ^ 3 < 5 * n := by
  intro e k m'
  have hm_pos : 0 < P.m := m_pos_td P
  obtain ⟨hq₀_pr, hq₀_odd, hq₀3, _, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n := by
    have h2kp : 2 * (k * P.p) < 3 * q₀ ^ (2 * e) :=
      hσq_eq ▸ two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 (2 * e)
    have hn_eq : n = P.p * q₀ ^ (2 * e) * m' ^ 2 := by
      conv_lhs => rw [n_eq_alpha_one_td P hα1]
      rw [hm_eq]; ring
    calc 2 * k * P.p ^ 2 * m' ^ 2 = (2 * (k * P.p)) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ (2 * e)) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2kp (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p * q₀ ^ (2 * e) * m' ^ 2) := by ring
      _ = 3 * n := by conv_rhs => rw [hn_eq]
  set f := ((P.p + 1) / 2).factorization q₀
  set b := 2 * e - f
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hq2p_lt : (q₀ - 2) * P.p < q₀ * q₀ ^ b := hqb.2.2.1
  have hq₀5 : 5 ≤ q₀ := by have := Nat.odd_iff.mp hq₀_odd; omega
  have hpart1 := (alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd hmod2).1
  set S := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'_fac_eq : ∀ r ∈ m'.primeFactors, r ∈ P.m.primeFactors ∧ r ≠ q₀ ∧
      P.m.factorization r = m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_ne : r ≠ q₀ := fun heq ↦
      (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (by rwa [heq] at hr_dvd_m')
    have hr_m : r ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_pr, hm_eq.symm ▸ dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
    have hfac : P.m.factorization r = m'.factorization r := by
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero e hq₀_pr.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fac0, smul_zero, zero_add]
    exact ⟨hr_m, hr_ne, hfac⟩
  set M_hit := ∏ r ∈ S, r ^ m'.factorization r
  set M_other := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
  have hM_hit_pos : 0 < M_hit :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hr)).pos _
  have hM_other_pos : 0 < M_other :=
    Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  have hm'_split : m' = M_other * M_hit := by
    dsimp only [M_other, M_hit]
    rw [Finset.prod_sdiff hS_sub, ← Nat.support_factorization m']
    exact (Nat.prod_factorization_pow_eq_self hm'_pos.ne').symm
  have hcop_hit_other : Nat.Coprime M_hit M_other :=
    coprime_prod_prime_pow_td S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    sigma_dvd_lt_two_sq_td (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left e).symm (pow_pos hq₀_pr.pos e)
      (sigma_m_sq_lt_two_m_sq_td P)
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    sigma_dvd_lt_two_sq_td (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hqb_dvd_hit : q₀ ^ b ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_td _ _
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
    exact (hcop_q_other.pow_left b).dvd_of_dvd_mul_left (hsplit_σ ▸ hqb_dvd)
  have hqb_lt_2hit2 : q₀ ^ b < 2 * M_hit ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_pos hM_hit_pos 2).ne'⟩) hqb_dvd_hit) hσhit_lt
  have h3p_lt : 3 * P.p < 10 * M_hit ^ 2 := by
    have hmul : q₀ * (3 * P.p) < q₀ * (5 * q₀ ^ b) := by
      calc q₀ * (3 * P.p) = (3 * q₀) * P.p := by ring
        _ ≤ (5 * (q₀ - 2)) * P.p := Nat.mul_le_mul_right P.p (by omega)
        _ = 5 * ((q₀ - 2) * P.p) := by ring
        _ < 5 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q₀ * (5 * q₀ ^ b) := by ring
    have h3p_5qb : 3 * P.p < 5 * q₀ ^ b := Nat.lt_of_mul_lt_mul_left hmul
    calc 3 * P.p < 5 * q₀ ^ b := h3p_5qb
      _ < 5 * (2 * M_hit ^ 2) := Nat.mul_lt_mul_of_pos_left hqb_lt_2hit2 (by decide)
      _ = 10 * M_hit ^ 2 := by ring
  have hkp3_M_other : k * P.p ^ 3 * M_other ^ 2 < 5 * n := by
    have hmul : (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2) < (6 * M_hit ^ 2) * (5 * n) := by
      calc (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2)
            = (3 * P.p) * (2 * k * P.p ^ 2 * (M_other * M_hit) ^ 2) := by ring
        _ = (3 * P.p) * (2 * k * P.p ^ 2 * m' ^ 2) := by rw [← hm'_split]
        _ < (10 * M_hit ^ 2) * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3p_lt h2kp2m'2
        _ = (6 * M_hit ^ 2) * (5 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hkp3_5n : k * P.p ^ 3 < 5 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hM_other_pos 2)) hkp3_M_other
  have hrad_hit_sq : (radical M_hit) ^ 2 ≤ M_hit := by
    have hpf_hit : M_hit.primeFactors ⊆ S := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS, hqr⟩ := prime_dvd_finset_prod_td S _ hr_pr (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hqS)
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)
      exact heq ▸ hqS
    have hrad_le_prod : radical M_hit ≤ ∏ r ∈ S, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_hit fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hr)).one_le
    calc (radical M_hit) ^ 2 ≤ (∏ r ∈ S, r) ^ 2 := Nat.pow_le_pow_left hrad_le_prod 2
      _ = ∏ r ∈ S, r ^ 2 := (Finset.prod_pow S 2 _).symm
      _ ≤ ∏ r ∈ S, r ^ m'.factorization r := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_info := hm'_fac_eq r (hS_sub hr)
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
          have hq_dvd_r : q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [hr_info.2.2]; exact (Finset.mem_filter.mp hr).2
          have hge2 : 2 ≤ m'.factorization r := by
            rw [← hr_info.2.2]; exact hpart1 r hr_info.1 hr_info.2.1 hq_dvd_r
          exact Nat.pow_le_pow_right hr_pr.pos hge2
  have hrad4_le : (radical m') ^ 4 ≤ m' ^ 2 * M_other ^ 2 := by
    have hrad2_le : (radical m') ^ 2 ≤ m' * M_other := by
      have hrad_mul : radical m' ≤ radical M_other * radical M_hit := by
        rw [hm'_split]; exact radical_mul_le hM_other_pos.ne' hM_hit_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_other * radical M_hit) ^ 2 := Nat.pow_le_pow_left hrad_mul 2
        _ = (radical M_other) ^ 2 * (radical M_hit) ^ 2 := by ring
        _ ≤ M_other ^ 2 * M_hit :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (radical_le_self_td hM_other_pos) 2) hrad_hit_sq
        _ = (M_other * M_hit) * M_other := by ring
        _ = m' * M_other := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2_le 2
    simpa only [mul_pow, ← pow_mul] using h
  have hmain : 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    calc 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4
          ≤ 2 * k ^ 2 * P.p ^ 5 * (m' ^ 2 * M_other ^ 2) := Nat.mul_le_mul_left _ hrad4_le
      _ = (2 * k * P.p ^ 2 * m' ^ 2) * (k * P.p ^ 3 * M_other ^ 2) := by ring
      _ < (3 * n) * (5 * n) := Nat.mul_lt_mul_of_lt_of_lt h2kp2m'2 hkp3_M_other
      _ = 15 * n ^ 2 := by ring
  exact ⟨hmain, hkp3_5n⟩

/-- `e₀ = 1, q₀ % 3 = 2` branch of Theorem 4 via Pell-7 `EffectiveABC` master + `mod3_eq2_radical_m'_bound_td`. -/
private theorem q0_mod3_eq2_e1_two_sevenths_td
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 →
        P.p ∣ σ 1 (q₀ ^ 2) → q₀ % 3 = 2 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) := by
  set ε : ℝ := min (1 / 2 : ℝ) δ
  have hε : 0 < ε := lt_min (by norm_num) hδ
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ := min_le_right _ _
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set A₁ : ℝ := ((42 : ℝ) ^ (1 + ε) / 4) * K ε
  set B₁ : ℝ := (3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2) * (5 : ℝ) ^ (2 * ε)
  set C_p : ℝ := B₁ ^ (2 / (7 + 15 * ε))
  set C_r : ℝ := ((10 / 3 : ℝ) * C_p) ^ ((1 : ℝ) / 4)
  set C : ℝ := max C_p C_r
  have hA₁_pos : 0 < A₁ := by positivity
  have hB₁_pos : 0 < B₁ := by positivity
  have hCp_pos : 0 < C_p := by positivity
  have hCr_pos : 0 < C_r := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hCp_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun n q₀ hodd hperf P hα1 hq₀_m he1 hp_dvd hmod2 ↦ ?_⟩
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hp_dvd_poly : P.p ∣ q₀ ^ 2 + q₀ + 1 := sigma_prime_pow_two_eq_td hq₀_pr ▸ hp_dvd
  have hndvd : ¬ (q₀ ∣ P.p + 1) :=
    (alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd_poly).2.2.2.2.2.2.2.2.2.1
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he1, mul_one]; exact hp_dvd
  obtain ⟨_, _, hq₀3, _, _, _, _, hσq_raw, hg1_raw, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  set g := eulerGeneratorCofactor P q₀
  set m' := P.m / q₀
  have hg_eq : g = σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p := rfl
  have hg1 : 1 ≤ g := by rwa [← hg_eq] at hg1_raw
  have hgp : g * P.p = σ 1 (q₀ ^ 2) := by
    rw [← hg_eq, he1, mul_one] at hσq_raw; exact hσq_raw.symm
  have hpell := alpha_one_e1_pell7_effective_abc_master K hABC ε hε hodd hperf P hα1 hq₀_m he1 hp_dvd hndvd
  have hmod_raw := mod3_eq2_radical_m'_bound_td hodd hperf P hα1 hq₀_m hp_dvd_σ hmod2
  have hmod_rad : 2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    have h1 := hmod_raw.1
    rw [← hg_eq] at h1
    simpa only [he1, pow_one] using h1
  have hmod_kp3 : g * P.p ^ 3 < 5 * n := by
    simpa only [← hg_eq] using hmod_raw.2
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  -- Step 1: `(P.p)^(1 - ε) < (3/2)^(1 - ε) * A₁^2 * g^(1 + 3ε) * (rad m')^(2 + 2ε)`.
  have h2gp_lt : (2 / 3 : ℝ) * (g : ℝ) * (P.p : ℝ) < (q₀ : ℝ) ^ 2 := by
    have hnat : 2 * (g * P.p) < 3 * q₀ ^ 2 := hgp.symm ▸ two_mul_sigma_lt_three_mul_td hq₀_pr hq₀3 2
    have hc : ((2 * (g * P.p) : ℕ) : ℝ) < ((3 * q₀ ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    push_cast at hc; linarith
  have hstep1 : (P.p : ℝ) ^ (1 - ε) <
      (3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (g : ℝ) ^ (1 + 3 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε) := by
    have hsq := pow_lt_pow_left₀ hpell (Real.rpow_nonneg hq₀_pos.le _) (by decide : 2 ≠ 0)
    have hL : ((q₀ : ℝ) ^ (1 - ε)) ^ 2 = ((q₀ : ℝ) ^ 2) ^ (1 - ε) := by
      rw [← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq₀_pos.le,
        ← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq₀_pos.le]
      congr 1; push_cast; ring
    have hR : (A₁ * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε)) ^ 2 =
        A₁ ^ 2 * (g : ℝ) ^ (2 + 2 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((g : ℝ) ^ _) 2, ← Real.rpow_mul hg_pos.le,
        ← Real.rpow_natCast ((radical m' : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2 <;> (congr 1; push_cast; ring)
    have hlow : (2 / 3 : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 - ε) * (P.p : ℝ) ^ (1 - ε) <
        ((q₀ : ℝ) ^ 2) ^ (1 - ε) := by
      have h := Real.rpow_lt_rpow (by positivity) h2gp_lt (by linarith : 0 < 1 - ε)
      rwa [Real.mul_rpow (by positivity) hp_pos.le, Real.mul_rpow (by norm_num) hg_pos.le] at h
    have hcomb : (2 / 3 : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 - ε) * (P.p : ℝ) ^ (1 - ε) <
        A₁ ^ 2 * (g : ℝ) ^ (2 + 2 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε) := by
      rw [← hR]; exact lt_trans hlow (hL ▸ hsq)
    have hmul : ((2 / 3 : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 - ε)) * (P.p : ℝ) ^ (1 - ε) <
        ((2 / 3 : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 - ε)) *
          ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (g : ℝ) ^ (1 + 3 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε)) := by
      have h23 : (2 / 3 : ℝ) ^ (1 - ε) * (3 / 2 : ℝ) ^ (1 - ε) = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
          Real.one_rpow]
      have hg_add : (g : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 + 3 * ε) = (g : ℝ) ^ (2 + 2 * ε) := by
        rw [← Real.rpow_add hg_pos]; congr 1; ring
      calc ((2 / 3 : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 - ε)) * (P.p : ℝ) ^ (1 - ε)
            < A₁ ^ 2 * (g : ℝ) ^ (2 + 2 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε) := hcomb
        _ = 1 * A₁ ^ 2 * ((g : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 + 3 * ε)) * (radical m' : ℝ) ^ (2 + 2 * ε) := by
            rw [hg_add, one_mul]
        _ = ((2 / 3 : ℝ) ^ (1 - ε) * (3 / 2 : ℝ) ^ (1 - ε)) * A₁ ^ 2 *
              ((g : ℝ) ^ (1 - ε) * (g : ℝ) ^ (1 + 3 * ε)) * (radical m' : ℝ) ^ (2 + 2 * ε) := by
            rw [h23]
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  -- Step 2: Eliminate `(radical m') ^ (2 + 2 * ε)` and `(g : ℝ) ^ (2 * ε)` to get `P.p ^ ((7 + 15ε)/2) < B₁ * n ^ (1 + 3ε)`.
  have hrad_pow : (g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((5 + 5 * ε) / 2) * (radical m' : ℝ) ^ (2 + 2 * ε) <
      (15 / 2 : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ (1 + ε) := by
    have h4 : (g : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hmod_rad
      push_cast at hc; linarith
    have h := Real.rpow_lt_rpow (by positivity) h4 (by positivity : 0 < (1 + ε) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (sq_nonneg _),
      ← Real.rpow_natCast (g : ℝ) 2, ← Real.rpow_mul hg_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le] at h
    have e1 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
    have e2 : (5 : ℕ) * ((1 + ε) / 2) = (5 + 5 * ε) / 2 := by push_cast; ring
    have e3 : (4 : ℕ) * ((1 + ε) / 2) = 2 + 2 * ε := by push_cast; ring
    rwa [e1, e2, e3] at h
  have hkp3_pow : (g : ℝ) ^ (2 * ε) * (P.p : ℝ) ^ (6 * ε) < (5 : ℝ) ^ (2 * ε) * (n : ℝ) ^ (2 * ε) := by
    have h1 : (g : ℝ) * (P.p : ℝ) ^ 3 < 5 * (n : ℝ) := by
      have hc : ((g * P.p ^ 3 : ℕ) : ℝ) < ((5 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hmod_kp3
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have h := Real.rpow_lt_rpow (by positivity) h1 (by positivity : 0 < 2 * ε)
    rw [Real.mul_rpow hg_pos.le (by positivity), Real.mul_rpow (by norm_num) hn_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 3, ← Real.rpow_mul hp_pos.le] at h
    have e1 : (3 : ℕ) * (2 * ε) = 6 * ε := by push_cast; ring
    rwa [e1] at h
  have hp_pow_lt : (P.p : ℝ) ^ ((7 + 15 * ε) / 2) < B₁ * (n : ℝ) ^ (1 + 3 * ε) := by
    have hstep2 : (P.p : ℝ) ^ ((7 + 3 * ε) / 2) <
        ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2)) *
          (g : ℝ) ^ (2 * ε) * (n : ℝ) ^ (1 + ε) := by
      have hp_add : (P.p : ℝ) ^ (1 - ε) * (P.p : ℝ) ^ ((5 + 5 * ε) / 2) = (P.p : ℝ) ^ ((7 + 3 * ε) / 2) := by
        rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hg_add : (g : ℝ) ^ (1 + ε) * (g : ℝ) ^ (2 * ε) = (g : ℝ) ^ (1 + 3 * ε) := by
        rw [← Real.rpow_add hg_pos]; congr 1; ring
      have hmul : (g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((7 + 3 * ε) / 2) <
          (g : ℝ) ^ (1 + ε) * (((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2)) *
            (g : ℝ) ^ (2 * ε) * (n : ℝ) ^ (1 + ε)) := by
        calc (g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((7 + 3 * ε) / 2)
              = (P.p : ℝ) ^ (1 - ε) * ((g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((5 + 5 * ε) / 2)) := by
                rw [← hp_add]; ring
          _ < ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (g : ℝ) ^ (1 + 3 * ε) * (radical m' : ℝ) ^ (2 + 2 * ε)) *
                ((g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((5 + 5 * ε) / 2)) :=
              mul_lt_mul_of_pos_right hstep1 (by positivity)
          _ = ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (g : ℝ) ^ (1 + 3 * ε)) *
                ((g : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((5 + 5 * ε) / 2) * (radical m' : ℝ) ^ (2 + 2 * ε)) := by ring
          _ < ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (g : ℝ) ^ (1 + 3 * ε)) *
                ((15 / 2 : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ (1 + ε)) :=
              mul_lt_mul_of_pos_left hrad_pow (by positivity)
          _ = (g : ℝ) ^ (1 + ε) * (((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2)) *
                (g : ℝ) ^ (2 * ε) * (n : ℝ) ^ (1 + ε)) := by rw [← hg_add]; ring
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hp_add2 : (P.p : ℝ) ^ ((7 + 3 * ε) / 2) * (P.p : ℝ) ^ (6 * ε) = (P.p : ℝ) ^ ((7 + 15 * ε) / 2) := by
      rw [← Real.rpow_add hp_pos]; congr 1; ring
    have hn_add2 : (n : ℝ) ^ (1 + ε) * (n : ℝ) ^ (2 * ε) = (n : ℝ) ^ (1 + 3 * ε) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc (P.p : ℝ) ^ ((7 + 15 * ε) / 2)
          = (P.p : ℝ) ^ ((7 + 3 * ε) / 2) * (P.p : ℝ) ^ (6 * ε) := hp_add2.symm
      _ < (((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2)) *
            (g : ℝ) ^ (2 * ε) * (n : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (6 * ε) :=
          mul_lt_mul_of_pos_right hstep2 (by positivity)
      _ = ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ (1 + ε)) *
            ((g : ℝ) ^ (2 * ε) * (P.p : ℝ) ^ (6 * ε)) := by ring
      _ < ((3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ (1 + ε)) *
            ((5 : ℝ) ^ (2 * ε) * (n : ℝ) ^ (2 * ε)) :=
          mul_lt_mul_of_pos_left hkp3_pow (by positivity)
      _ = B₁ * ((n : ℝ) ^ (1 + ε) * (n : ℝ) ^ (2 * ε)) := by dsimp only [B₁]; ring
      _ = B₁ * (n : ℝ) ^ (1 + 3 * ε) := by rw [hn_add2]
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_pow_lt
    (by positivity : 0 < 2 / (7 + 15 * ε))
  rw [← Real.rpow_mul hp_pos.le, Real.mul_rpow hB₁_pos.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le] at hroot
  have hden_ne : (7 + 15 * ε : ℝ) ≠ 0 := by linarith
  have h1 : (7 + 15 * ε) / 2 * (2 / (7 + 15 * ε)) = 1 := by field_simp [hden_ne]
  have h2 : (1 + 3 * ε) * (2 / (7 + 15 * ε)) = (2 + 6 * ε) / (7 + 15 * ε) := by ring
  rw [h1, Real.rpow_one, h2] at hroot
  have hexp_p : (2 + 6 * ε) / (7 + 15 * ε) ≤ (2 : ℝ) / 7 + δ := by
    have hstep : (2 + 6 * ε) / (7 + 15 * ε) ≤ (2 : ℝ) / 7 + ε := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : 0 ≤ ε * ε := mul_nonneg hε.le hε.le
      linarith
    linarith
  have hp_bd_Cp : (P.p : ℝ) ≤ C_p * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) :=
    hroot.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_p) hCp_pos.le)
  -- Step 3: Derive `(radical n : ℝ) ≤ C_r * (n : ℝ) ^ (4/7 + δ)` from `3 * rad^4 < 10 * P.p * n^2`.
  have hrad4_nat : 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 :=
    ((alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd_σ hmod2).2.2.2 he1).1
  have hrad4_r : (radical n : ℝ) ^ 4 ≤ ((10 / 3 : ℝ) * C_p) * (n : ℝ) ^ ((16 : ℝ) / 7 + δ) := by
    have hcast : (radical n : ℝ) ^ 4 ≤ (10 / 3 : ℝ) * (P.p : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((3 * (radical n) ^ 4 : ℕ) : ℝ) ≤ ((10 * P.p * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrad4_nat.le
      push_cast at hc; linarith
    have hn_add : (n : ℝ) ^ ((2 : ℝ) / 7 + δ) * (n : ℝ) ^ 2 = (n : ℝ) ^ ((16 : ℝ) / 7 + δ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    calc (radical n : ℝ) ^ 4 ≤ (10 / 3 : ℝ) * (P.p : ℝ) * (n : ℝ) ^ 2 := hcast
      _ ≤ (10 / 3 : ℝ) * (C_p * (n : ℝ) ^ ((2 : ℝ) / 7 + δ)) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_bd_Cp (by norm_num)) (sq_nonneg _)
      _ = ((10 / 3 : ℝ) * C_p) * ((n : ℝ) ^ ((2 : ℝ) / 7 + δ) * (n : ℝ) ^ 2) := by ring
      _ = _ := by rw [hn_add]
  have hrad_root := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by positivity)
    (by decide : 0 < 4) hrad4_r
  have hCr_eq : ((10 / 3 : ℝ) * C_p) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = C_r := by dsimp only [C_r]; norm_num
  have hexp_r : ((16 : ℝ) / 7 + δ) / ((4 : ℕ) : ℝ) ≤ (4 : ℝ) / 7 + δ := by
    push_cast; linarith
  have hrad_bd_Cr : (radical n : ℝ) ≤ C_r * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) := by
    rw [hCr_eq] at hrad_root
    exact hrad_root.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_r) hCr_pos.le)
  exact ⟨hp_bd_Cp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hrad_bd_Cr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- `e₀ = 2, q₀ % 3 = 2` branch of Theorem 4 via `abc_euler_gen_master_ineq` + `mod3_eq2_radical_m'_bound_td`. -/
private theorem q0_mod3_eq2_e2_two_sevenths_td
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 2 →
        P.p ∣ σ 1 (q₀ ^ 4) → q₀ % 3 = 2 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) := by
  set ε : ℝ := min (1 / 2 : ℝ) δ
  have hε : 0 < ε := lt_min (by norm_num) hδ
  have hε_δ : ε ≤ δ := min_le_right _ _
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set B2 : ℝ := 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * K ε
  set C : ℝ := max 2 (B2 ^ (4 / (7 + 17 * ε)))
  have hB2_pos : 0 < B2 := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n q₀ hodd hperf P hα1 hq₀_m he2 hp_dvd hmod2 ↦ ?_⟩
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rw [he2]; exact hp_dvd
  set k := σ 1 (q₀ ^ 4) / P.p
  set m' := P.m / q₀ ^ 2
  obtain ⟨hq₀_pr, _, _, _, _, _, _, hσq_raw, hk1_raw, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hk1 : 1 ≤ k := by simpa only [he2] using hk1_raw
  have hkp : k * P.p = σ 1 (q₀ ^ 4) := by have h := hσq_raw; rw [he2] at h; exact h.symm
  have hmaster_raw := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd_σ
  have hmaster : (P.p : ℝ) < 3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
    simpa only [he2] using hmaster_raw
  have hmod_raw := mod3_eq2_radical_m'_bound_td hodd hperf P hα1 hq₀_m hp_dvd_σ hmod2
  have hmod_bd : 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    simpa only [he2] using hmod_raw.1
  have hkp3_5n : k * P.p ^ 3 < 5 * n := by
    simpa only [he2] using hmod_raw.2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  -- `q₀ ^ (2 + 3ε) < (k * P.p) ^ ((2 + 3ε) / 4)`
  have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
      (k : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) := by
    have hq4 : (q₀ : ℝ) ^ (4 : ℝ) < (k : ℝ) * (P.p : ℝ) := by
      have h4 : q₀ ^ 4 < k * P.p := hkp.symm ▸ prime_pow_lt_sigma_td hq₀_pr (by decide)
      have hc : ((q₀ ^ 4 : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr h4
      simpa only [Nat.cast_pow, Nat.cast_mul, Real.rpow_ofNat] using hc
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq4 (by positivity : 0 < (2 + 3 * ε) / 4)
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at h
    have hexp : (4 : ℝ) * ((2 + 3 * ε) / 4) = 2 + 3 * ε := by ring
    rwa [hexp] at h
  have hk2p5_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 := by positivity
  have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) <
      (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hrad4_lt : (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hmod_bd
      push_cast at hc; linarith
    have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
      rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have h2 : ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
        (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    rw [h1, ← Real.mul_rpow (by positivity) hk2p5_pos.le, ← h2]
    have hcomm : (radical m' : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) =
        (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 := by ring
    rw [hcomm]
    exact Real.rpow_lt_rpow (by positivity) hrad4_lt (by linarith)
  have hkp3_r : (k : ℝ) ^ ((5 / 4 : ℝ) * ε) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) <
      (5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε) := by
    have hc : ((k * P.p ^ 3 : ℕ) : ℝ) < ((5 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hkp3_5n
    push_cast at hc
    have h := Real.rpow_lt_rpow (by positivity) hc (by positivity : 0 < (5 / 4 : ℝ) * ε)
    rw [Real.mul_rpow hk_pos.le (by positivity), Real.mul_rpow (by norm_num) hn_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 3, ← Real.rpow_mul hp_pos.le] at h
    have hexp : (3 : ℕ) * ((5 / 4 : ℝ) * ε) = (15 / 4 : ℝ) * ε := by push_cast; ring
    rwa [hexp] at h
  have hlhs_eq : (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) =
      (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le]
    have hk2 : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) =
        (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
      have h1 : (P.p : ℝ) ^ (1 + (5 : ℕ) * ((1 + ε) / 4)) =
          (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; push_cast; ring
    rw [hk2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) =
        (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) by ring, hp_add]
  have hcomb1 : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) <
      3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
        (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) *
        (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hk_split : (k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / 4) =
        (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
    calc (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4)
          = (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) := hlhs_eq.symm
      _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
            (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) :=
          mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hk2p5_pos _)
      _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
            ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4)) := by ring
      _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
            ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) :=
          mul_lt_mul_of_pos_left hrad_mul (by positivity)
      _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
            ((k : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4))) *
            ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) := by gcongr
      _ = 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
            ((k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / 4)) *
            (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by ring
      _ = _ := by rw [hk_split]; ring
  have hp_pow_lt : (P.p : ℝ) ^ ((7 + 17 * ε) / 4) < B2 * (n : ℝ) ^ ((2 + 7 * ε) / 4) := by
    have hp_split1 : (P.p : ℝ) ^ ((9 + 5 * ε) / 4) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) =
        (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((7 + 17 * ε) / 4) := by
      rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
    have hn_split : (n : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε) =
        (n : ℝ) ^ ((2 + 7 * ε) / 4) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) := by positivity
    have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
        (P.p : ℝ) ^ ((7 + 17 * ε) / 4) <
        ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
          (B2 * (n : ℝ) ^ ((2 + 7 * ε) / 4)) := by
      calc ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) * (P.p : ℝ) ^ ((7 + 17 * ε) / 4)
            = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4)) *
                (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) := by
              rw [show ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
                  (P.p : ℝ) ^ ((7 + 17 * ε) / 4) =
                  (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
                    (P.p : ℝ) ^ ((7 + 17 * ε) / 4)) by ring, ← hp_split1]; ring
        _ < (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
              (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) *
              (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) :=
            mul_lt_mul_of_pos_right hcomb1 (Real.rpow_pos_of_pos hp_pos _)
        _ = (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
              (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
              (n : ℝ) ^ ((1 + ε) / 2)) *
              ((k : ℝ) ^ ((5 / 4 : ℝ) * ε) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
              (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
              (n : ℝ) ^ ((1 + ε) / 2)) *
              ((5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε)) :=
            mul_lt_mul_of_pos_left hkp3_r (by positivity)
        _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
              (B2 * ((n : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε))) := by
            dsimp only [B2]; ring
        _ = _ := by rw [hn_split]
    exact lt_of_mul_lt_mul_left hstep hfac_pos.le
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_pow_lt
    (by positivity : 0 < 4 / (7 + 17 * ε))
  rw [← Real.rpow_mul hp_pos.le, Real.mul_rpow hB2_pos.le (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le] at hroot
  have hden_ne : (7 + 17 * ε : ℝ) ≠ 0 := by linarith
  have hexp1 : (7 + 17 * ε) / 4 * (4 / (7 + 17 * ε)) = 1 := by field_simp [hden_ne]
  have hexp2 : (2 + 7 * ε) / 4 * (4 / (7 + 17 * ε)) = (2 + 7 * ε) / (7 + 17 * ε) := by
    field_simp [hden_ne]
  rw [hexp1, Real.rpow_one, hexp2] at hroot
  have hexp_le : (2 + 7 * ε) / (7 + 17 * ε) ≤ (2 : ℝ) / 7 + δ := by
    have hstep : (2 + 7 * ε) / (7 + 17 * ε) ≤ (2 : ℝ) / 7 + ε := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : 0 ≤ ε * ε := mul_nonneg hε.le hε.le
      linarith
    linarith
  have hp_final : (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) :=
    hroot.le.trans (mul_le_mul (le_max_right 2 _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (by positivity) hC_pos.le)
  -- Unconditional radical bound at `e₀ = 2, q₀ % 3 = 2`: `rad(n) ≤ 2 * n^(1/2) ≤ C * n^(4/7 + δ)`.
  have hrad_e2 := (alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd_σ hmod2).2.2.1 he2
  have hrad_le_2half : (radical n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    by_cases hf0 : ((P.p + 1) / 2).factorization q₀ = 0
    · have h50 : 50 * (radical n) ^ 4 < 121 * n ^ 2 := hrad_e2.2.2 hf0
      have hrad4 : (radical n : ℝ) ^ 4 ≤ (16 : ℝ) * (n : ℝ) ^ ((2 : ℝ)) := by
        have hnat : (radical n) ^ 4 ≤ 16 * n ^ 2 := by omega
        have hc : ((radical n ^ 4 : ℕ) : ℝ) ≤ ((16 * n ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
      have hr := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by norm_num)
        (by decide : 0 < 4) hrad4
      have h16 : (16 : ℝ) ^ ((1 : ℝ) / ((4 : ℕ) : ℝ)) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have h24 : (2 : ℝ) / ((4 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
      rwa [h16, h24] at hr
    · have hrad2 : (radical n) ^ 2 < n := hrad_e2.2.1 (by omega)
      have hsq : (radical n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
        have hc : ((radical n : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hrad2.le
        linarith
      exact le_of_sq_le_sq_real_td (by positivity) hsq
  have hrad_final : (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) :=
    hrad_le_2half.trans (mul_le_mul (le_max_left 2 _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity) hC_pos.le)
  exact ⟨hp_final, hrad_final⟩

/-- **Theorem 4 (`alpha_one_q0_mod3_eq2_two_sevenths_four_sevenths_of_abc`, Zero-`Poly`, `EffectiveABC` alone)**:
For 100% of `P.α = 1` OPNs with `q₀ % 3 = 2` (ALL `e₀ ≥ 1`, BOTH `f = 0` and `f ≥ 1`!),
every `δ > 0` admits `C > 0` such that:
- `(P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ)` (shattering `4/13`!), AND
- `(radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ)` (shattering `15/26`!). -/
theorem alpha_one_q0_mod3_eq2_two_sevenths_four_sevenths_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ % 3 = 2 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) := by
  obtain ⟨C₁, hC1_pos, h_e1⟩ := q0_mod3_eq2_e1_two_sevenths_td K hABC δ hδ
  obtain ⟨C₂, _, h_e2⟩ := q0_mod3_eq2_e2_two_sevenths_td K hABC δ hδ
  obtain ⟨C₃, _, h_e3⟩ :=
    (abc_uniform_global_rupture_e_ge_three_and_mod3_eq2 K hABC).2.2.1 (1 / 20) (by norm_num) (by norm_num)
  set C : ℝ := max (max C₁ C₂) (max C₃ 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have he1 : 1 ≤ P.m.factorization q₀ :=
    ((Nat.prime_of_mem_primeFactors hq₀_m).dvd_iff_one_le_factorization (m_pos_td P).ne').mp
      (Nat.dvd_of_mem_primeFactors hq₀_m)
  rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨ 3 ≤ P.m.factorization q₀)
    with he_eq1 | he_eq2 | he_ge3
  · have hp2 : P.p ∣ σ 1 (q₀ ^ 2) := by simpa only [he_eq1, mul_one] using hp_dvd
    obtain ⟨hp_b, hr_b⟩ := h_e1 n q₀ hodd hperf P hα1 hq₀_m he_eq1 hp2 hmod2
    have hle : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    exact ⟨hp_b.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
      hr_b.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  · have hp4 : P.p ∣ σ 1 (q₀ ^ 4) := by simpa only [he_eq2] using hp_dvd
    obtain ⟨hp_b, hr_b⟩ := h_e2 n q₀ hodd hperf P hα1 hq₀_m he_eq2 hp4 hmod2
    have hle : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    exact ⟨hp_b.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
      hr_b.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  · have hp_e3 := (h_e3 n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he_ge3).1
    set eR : ℝ := (P.m.factorization q₀ : ℝ)
    have heR3 : (3 : ℝ) ≤ eR := by dsimp only [eR]; exact_mod_cast he_ge3
    have hexp_le : (2 * eR * (1 + (1 / 20 : ℝ))) / (9 * eR - 4 + (1 / 20 : ℝ) * (5 * eR - 6)) ≤
        (2 : ℝ) / 7 + δ := by
      have hden_pos : (0 : ℝ) < 9 * eR - 4 + (1 / 20 : ℝ) * (5 * eR - 6) := by linarith
      have h27 : (2 * eR * (1 + (1 / 20 : ℝ))) / (9 * eR - 4 + (1 / 20 : ℝ) * (5 * eR - 6)) ≤
          (2 : ℝ) / 7 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
      linarith
    have hp_final : (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) :=
      hp_e3.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _))
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (by positivity) hC_pos.le)
    have hrad2 : (radical n) ^ 2 < n :=
      (alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd hmod2).2.1 he_ge3
    have hrad_half : (radical n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      refine le_of_sq_le_sq_real_td (by positivity) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
        show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
      exact_mod_cast hrad2.le
    have hrad_final : (radical n : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) := by
      calc (radical n : ℝ) ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [one_mul]; exact hrad_half
        _ ≤ C * (n : ℝ) ^ ((4 : ℝ) / 7 + δ) :=
            mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _))
              (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (by positivity) hC_pos.le
    exact ⟨hp_final, hrad_final⟩

/-! ### Block 5 — Uniform-in-`a_r` `e₀ = 1` Singleton-Preimage `1/2 + δ` Radical Bound -/

/-- **Theorem 5 (`alpha_one_e1_singleton_preimage_rad_half_plus_delta_of_abc`, Zero-`Poly`, `EffectiveABC` alone)**:
For `P.α = 1`, `e₀ = 1`, `P.p ∣ σ 1 (q₀ ^ 2)`, and ANY prime `r ∈ P.m.primeFactors` with
`2 ≤ a_r := P.m.factorization r` and `q₀ ^ 2 ∣ σ 1 (r ^ (2 * a_r))`:
every `δ > 0` admits `C > 0` (**completely independent of `a_r`!**) such that
`(radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)`. -/
theorem alpha_one_e1_singleton_preimage_rad_half_plus_delta_of_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ r : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 →
        q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 1 →
        P.p ∣ σ 1 (q₀ ^ 2) →
        r ∈ P.m.primeFactors →
        2 ≤ P.m.factorization r →
        q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ) := by
  set ε : ℝ := (2 / 3 : ℝ) * δ
  have hε : 0 < ε := by positivity
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  set C : ℝ := (2 * (4 : ℝ) ^ (1 + ε)) ^ ((1 : ℝ) / 2) * K ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n q₀ r _ hperf P hα1 hq₀_m _ hp_dvd hr_m ha2 hq2_dvd ↦ ?_⟩
  set a := P.m.factorization r
  have hm_pos : 0 < P.m := m_pos_td P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  set t := σ 1 (r ^ (2 * a)) / q₀ ^ 2
  have ht_eq : t * q₀ ^ 2 = σ 1 (r ^ (2 * a)) := Nat.div_mul_cancel hq2_dvd
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at ht_eq; exact (sigma_pp_pos_td hr_pr (2 * a)).ne' ht_eq.symm
  -- Apply `EffectiveABC` to `1 + (r - 1) * (t * q₀^2) = r ^ (2 * a + 1)`.
  have hgeom : 1 + (r - 1) * (t * q₀ ^ 2) = r ^ (2 * a + 1) :=
    ht_eq.symm ▸ sigma_one_prime_pow_geom_eq hr_pr (2 * a)
  have hB_pos : 0 < (r - 1) * (t * q₀ ^ 2) :=
    Nat.mul_pos (by have := hr_pr.two_le; omega) (Nat.mul_pos ht_pos (pow_pos hq₀_pr.pos 2))
  have habc := hABC_tri 1 ((r - 1) * (t * q₀ ^ 2)) (r ^ (2 * a + 1)) (by decide) hB_pos hgeom
    (Nat.coprime_one_left _)
  have hrad_le : radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) ≤ r ^ 2 * t * q₀ := by
    have hM_pos : 0 < (r - 1) * t * q₀ * r :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by have := hr_pr.two_le; omega) ht_pos) hq₀_pr.pos) hr_pr.pos
    have hrad_sub : radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) ≤ (r - 1) * t * q₀ * r :=
      radical_le_of_prime_dvd_td hM_pos fun p hp hpdvd ↦ by
        rw [one_mul] at hpdvd
        rcases hp.dvd_mul.mp hpdvd with hp1 | hpr
        · rcases hp.dvd_mul.mp hp1 with hprm1 | hptq
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hprm1 _) _) _
          · rcases hp.dvd_mul.mp hptq with hpt | hpq2
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpt _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpq2) _) _
        · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpr) _
    have hrm1_le : r - 1 ≤ r := Nat.sub_le r 1
    calc radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1))
          ≤ (r - 1) * t * q₀ * r := hrad_sub
      _ ≤ r * t * q₀ * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right t hrm1_le))
      _ = r ^ 2 * t * q₀ := by ring
  have hrad_q_lt : (r ^ 2 * t * q₀) * q₀ < 2 * r ^ (2 * a + 2) := by
    calc (r ^ 2 * t * q₀) * q₀ = r ^ 2 * (t * q₀ ^ 2) := by ring
      _ = r ^ 2 * σ 1 (r ^ (2 * a)) := by rw [ht_eq]
      _ < r ^ 2 * (2 * r ^ (2 * a)) :=
          Nat.mul_lt_mul_of_pos_left (sigma_pp_lt_two_mul_td hr_pr (2 * a)) (pow_pos hr_pr.pos 2)
      _ = 2 * r ^ (2 * a + 2) := by rw [pow_add]; ring
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pr.one_le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  -- Eliminate `t`: `(q₀ : ℝ) ^ (1 + ε) < 2 ^ (1 + ε) * K ε * r * r ^ ((2 * a + 2) * ε)`.
  have hrad_div_lt : (radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) : ℝ) <
      2 * (r : ℝ) ^ (2 * a + 2) / (q₀ : ℝ) := by
    rw [lt_div_iff₀ hq₀_pos]
    have hnat : radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) * q₀ < 2 * r ^ (2 * a + 2) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right q₀ hrad_le) hrad_q_lt
    have hc : ((radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) * q₀ : ℕ) : ℝ) <
        ((2 * r ^ (2 * a + 2) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hq_1pe_lt : (q₀ : ℝ) ^ (1 + ε) <
      (2 : ℝ) ^ (1 + ε) * K ε * (r : ℝ) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε) := by
    have hr_pow_lt : (r : ℝ) ^ (2 * a + 1) <
        K ε * ((2 : ℝ) ^ (1 + ε) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * (1 + ε)) / (q₀ : ℝ) ^ (1 + ε)) := by
      have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg _) hrad_div_lt (by linarith : 0 < 1 + ε)
      rw [Real.div_rpow (by positivity) hq₀_pos.le, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (r : ℝ) (2 * a + 2), ← Real.rpow_mul hr_pos.le] at hpow
      have habc' : (r : ℝ) ^ (2 * a + 1) <
          K ε * (radical (1 * ((r - 1) * (t * q₀ ^ 2)) * r ^ (2 * a + 1)) : ℝ) ^ (1 + ε) := by
        simpa only [Nat.cast_pow] using habc
      exact lt_trans habc' (mul_lt_mul_of_pos_left hpow hK_pos)
    have hmul : (r : ℝ) ^ (2 * a + 1) * (q₀ : ℝ) ^ (1 + ε) <
        (r : ℝ) ^ (2 * a + 1) * ((2 : ℝ) ^ (1 + ε) * K ε * (r : ℝ) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε)) := by
      have hstep := mul_lt_mul_of_pos_right hr_pow_lt (Real.rpow_pos_of_pos hq₀_pos (1 + ε))
      rw [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hq₀_pos (1 + ε)).ne'] at hstep
      have hr_split : (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * (1 + ε)) =
          (r : ℝ) ^ (2 * a + 1) * ((r : ℝ) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε)) := by
        calc (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * (1 + ε))
              = (r : ℝ) ^ (((2 * a + 1 : ℕ) : ℝ) + (1 + ((2 * a + 2 : ℕ) : ℝ) * ε)) := by
                congr 1; push_cast; ring
          _ = (r : ℝ) ^ (2 * a + 1) * ((r : ℝ) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε)) := by
                rw [Real.rpow_add hr_pos, Real.rpow_natCast, Real.rpow_add hr_pos, Real.rpow_one]
      rw [hr_split] at hstep
      linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  -- Uniformly eliminate `a`: `(r ^ (2 * a + 2)) ^ 2 ≤ n ^ 3` (for ALL `a ≥ 2`), so `r ^ ((2a+2) ε) ≤ n ^ δ`.
  have hr_a_le : (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε) ≤ (n : ℝ) ^ δ := by
    have hr2a_le_n : r ^ (2 * a) ≤ n := by
      have hra_dvd : r ^ a ∣ P.m := Nat.ordProj_dvd P.m r
      have hr2a_dvd_m2 : r ^ (2 * a) ∣ P.m ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hra_dvd 2
      have hnat : r ^ (2 * a) ≤ P.m ^ 2 := Nat.le_of_dvd (pow_pos hm_pos 2) hr2a_dvd_m2
      calc r ^ (2 * a) ≤ P.m ^ 2 := hnat
        _ ≤ P.p * P.m ^ 2 := Nat.le_mul_of_pos_left _ P.hp_prime.pos
        _ = n := (n_eq_alpha_one_td P hα1).symm
    have hsq_le : ((r : ℝ) ^ (2 * a + 2)) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hnat : (r ^ (2 * a + 2)) ^ 2 ≤ n ^ 3 := by
        calc (r ^ (2 * a + 2)) ^ 2 = r ^ (4 * a + 4) := by rw [← pow_mul]; congr 1; ring
          _ ≤ r ^ (6 * a) := Nat.pow_le_pow_right hr_pr.pos (by omega)
          _ = (r ^ (2 * a)) ^ 3 := by rw [← pow_mul]; congr 1; ring
          _ ≤ n ^ 3 := Nat.pow_le_pow_left hr2a_le_n 3
      exact_mod_cast hnat
    have h := Real.rpow_le_rpow (by positivity) hsq_le (by positivity : (0 : ℝ) ≤ ε / 2)
    rw [← Real.rpow_natCast ((r : ℝ) ^ (2 * a + 2)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (r : ℝ) (2 * a + 2), ← Real.rpow_mul hr_pos.le,
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le] at h
    have eL : ((2 * a + 2 : ℕ) : ℝ) * ((2 : ℕ) * (ε / 2)) = ((2 * a + 2 : ℕ) : ℝ) * ε := by
      push_cast; ring
    have eR : (3 : ℕ) * (ε / 2) = δ := by dsimp only [ε]; push_cast; ring
    rwa [eL, eR] at h
  have hq_lt : (q₀ : ℝ) < (2 : ℝ) ^ (1 + ε) * K ε * (r : ℝ) * (n : ℝ) ^ δ := by
    have hq_le : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (1 + ε) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
    calc (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (1 + ε) := hq_le
      _ < (2 : ℝ) ^ (1 + ε) * K ε * (r : ℝ) * (r : ℝ) ^ (((2 * a + 2 : ℕ) : ℝ) * ε) := hq_1pe_lt
      _ ≤ (2 : ℝ) ^ (1 + ε) * K ε * (r : ℝ) * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left hr_a_le (by positivity)
  -- Combine with `r ^ 2 * (radical n) ^ 2 < 2 * q₀ ^ 2 * n`.
  have hr2_rad2 : r ^ 2 * (radical n) ^ 2 < 2 * q₀ ^ 2 * n := by
    set K_m := P.m / radical P.m
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_rad : K_m * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
    have hr_le_Km : r ≤ K_m := by
      dsimp only [K_m]; rw [div_radical_eq_prod_sub_one_td hm_pos]
      have hsub : ({r} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hr_m
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (P.m.factorization r - 1) := Nat.pow_le_pow_right hr_pr.pos (by omega)
        _ = ∏ q ∈ ({r} : Finset ℕ), q ^ (P.m.factorization q - 1) := by rw [Finset.prod_singleton]
        _ ≤ ∏ q ∈ P.m.primeFactors, q ^ (P.m.factorization q - 1) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦
              one_le_pow₀ (Nat.prime_of_mem_primeFactors hq).one_le
    have hp_lt : P.p < 2 * q₀ ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (sigma_pp_pos_td hq₀_pr 2) hp_dvd) (sigma_pp_lt_two_mul_td hq₀_pr 2)
    calc r ^ 2 * (radical n) ^ 2 ≤ K_m ^ 2 * (radical n) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_le_Km 2)
      _ = P.p ^ 2 * (K_m * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p * (P.p * P.m ^ 2) := by rw [hK_rad]; ring
      _ = P.p * n := by rw [← n_eq_alpha_one_td P hα1]
      _ < (2 * q₀ ^ 2) * n := Nat.mul_lt_mul_of_pos_right hp_lt hperf.2
      _ = 2 * q₀ ^ 2 * n := by ring
  have hrad_sq : (radical n : ℝ) ^ 2 ≤ (C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 := by
    have hq2_lt : (q₀ : ℝ) ^ 2 < (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ (2 * δ) := by
      have h := pow_lt_pow_left₀ hq_lt hq₀_pos.le (by decide : 2 ≠ 0)
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le] at h
      have h4 : (2 : ℝ) ^ ((1 + ε) * (2 : ℕ)) = (4 : ℝ) ^ (1 + ε) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have h2δ : δ * (2 : ℕ) = 2 * δ := by push_cast; ring
      rwa [h4, h2δ] at h
    have hmul : (r : ℝ) ^ 2 * (radical n : ℝ) ^ 2 ≤
        (r : ℝ) ^ 2 * (C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 := by
      have hC_sq : C ^ 2 = 2 * (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 := by
        dsimp only [C]
        rw [mul_pow, ← Real.rpow_natCast ((2 * (4 : ℝ) ^ (1 + ε)) ^ _) 2,
          ← Real.rpow_mul (by positivity), show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by push_cast; ring,
          Real.rpow_one]
      have hn_sq : ((n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 = (n : ℝ) ^ (2 * δ) * (n : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le,
          show ((1 : ℝ) / 2 + δ) * (2 : ℕ) = 2 * δ + 1 by push_cast; ring,
          Real.rpow_add hn_pos, Real.rpow_one]
      have hr2_r : (r : ℝ) ^ 2 * (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
        exact_mod_cast hr2_rad2.le
      calc (r : ℝ) ^ 2 * (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := hr2_r
        _ ≤ 2 * ((4 : ℝ) ^ (1 + ε) * (K ε) ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ (2 * δ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq2_lt.le (by norm_num)) hn_pos.le
        _ = (r : ℝ) ^ 2 * ((2 * (4 : ℝ) ^ (1 + ε) * (K ε) ^ 2) * ((n : ℝ) ^ (2 * δ) * (n : ℝ))) := by ring
        _ = (r : ℝ) ^ 2 * (C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) ^ 2 := by rw [mul_pow, hC_sq, hn_sq]
    exact le_of_mul_le_mul_left hmul (pow_pos hr_pos 2)
  exact le_of_sq_le_sq_real_td (by positivity) hrad_sq

/-! ### Block 6 — `e₀ = 1` `2/3 + δ` Global Upgrade under `MinimalFourTermExceptionStmt` -/

private theorem odd_sigma_one_prime_pow_even_td {r : ℕ} (hr : r.Prime) (k : ℕ) :
    Odd (σ 1 (r ^ (2 * k))) := by
  rw [sigma_one_prime_pow hr]
  induction k with
  | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    obtain ⟨a, ha⟩ := ih
    rw [add_assoc, ha, show r ^ (2 * k + 1) + r ^ (2 * k + 1 + 1) = r ^ (2 * k) * (r * (r + 1)) by ring]
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨a + r ^ (2 * k) * (t * (r + 1)), by rw [ht]; ring⟩
    · exact ⟨a + r ^ (2 * k) * (r * (t + 1)), by rw [ht]; ring⟩

private theorem odd_of_dvd_odd_td {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a :=
  (Nat.even_or_odd a).resolve_left fun ha ↦
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))

private theorem odd_m_of_params_alpha_one_td {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    Odd P.m := by
  have hσm_odd : Odd (σ 1 (P.m ^ 2)) := by
    have hm_pos := m_pos_td P
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'), Nat.primeFactors_pow P.m (by decide)]
    exact Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun r hr ↦ by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact odd_sigma_one_prime_pow_even_td (Nat.prime_of_mem_primeFactors hr) (P.m.factorization r)
  have hsu : Odd (P.s * P.u ^ 2) :=
    odd_of_dvd_odd_td hσm_odd (by rw [P.hsigma_m]; exact ⟨P.p ^ P.α, by ring⟩)
  have hv : Odd P.v := by
    have hp1' : P.p + 1 = 2 * (P.s * P.v ^ 2) := by rw [p_add_one_eq_td P hα1]; ring
    have hp4 := P.hp4
    have hsv2 : Odd (P.s * P.v ^ 2) := Nat.odd_iff.mpr (by omega)
    exact odd_of_dvd_odd_td hsv2 (dvd_mul_of_dvd_right (dvd_pow_self P.v (by decide)) P.s)
  exact ((odd_of_dvd_odd_td hsu (dvd_mul_right P.s (P.u ^ 2))).mul
    (odd_of_dvd_odd_td hsu (dvd_mul_of_dvd_right (dvd_pow_self P.u (by decide)) P.s))).mul hv

/-- **Theorem 6 (`alpha_one_e1_rad_two_thirds_plus_delta_of_minimal_four_term`)**:
Under `MinimalFourTermExceptionStmt` + `four_term_sigma_pivot_identity_and_coprime`,
for `P.α = 1`, `e₀ = 1`, `¬ (q₀ ∣ P.p + 1)` (`a = 0`), every `δ > 0` admits `P_exc ≠ 0` and
`C > 0` such that off `P_exc(g * q₀ / q₀³, -(g + 1) / q₀³) = 0`:
`(radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + δ)`
(lowering the global all-`e₀` `P.α = 1` radical exponent from `3/4` to `2/3 + δ`!). -/
theorem alpha_one_e1_rad_two_thirds_plus_delta_of_minimal_four_term
    (hM4 : MinimalFourTermExceptionStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ (n q₀ : ℕ) (P : OddPerfectParams n),
        P.α = 1 →
        q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 1 →
        P.p ∣ σ 1 (q₀ ^ 2) →
        ¬ (q₀ ∣ P.p + 1) →
        let g : ℕ := σ 1 (q₀ ^ 2) / P.p
        MvPolynomial.aeval (fun i : Fin 2 ↦
          if i = 0 then ((g : ℚ) * (q₀ : ℚ)) / (q₀ : ℚ) ^ 3
          else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 3) P_exc ≠ 0 →
        (radical n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3 + δ) := by
  set c : ℝ := 1 + δ
  obtain ⟨P_exc, C₀, hP_ne0, hC₀_pos, hM4_bd⟩ := hM4 c (by linarith)
  set C : ℝ := (8 * C₀ ^ 2 * (4 : ℝ) ^ c) ^ ((1 : ℝ) / 6)
  refine ⟨P_exc, C, hP_ne0, by positivity, fun n q₀ P hα1 hq₀_m he1 hp_dvd hndvd hP_nz ↦ ?_⟩
  set g : ℕ := σ 1 (q₀ ^ 2) / P.p
  have hm_pos : 0 < P.m := m_pos_td P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_od : Odd q₀ :=
    odd_of_dvd_odd_td (odd_m_of_params_alpha_one_td P hα1) (Nat.dvd_of_mem_primeFactors hq₀_m)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_od; omega
  have hgp : g * P.p = σ 1 (q₀ ^ 2) := Nat.div_mul_cancel hp_dvd
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hgp; exact (sigma_pp_pos_td hq₀_pr 2).ne' hgp.symm
  set x₀ : ℤ := ((q₀ ^ (2 * 1 + 1) : ℕ) : ℤ)
  set x₁ : ℤ := ((g * q₀ : ℕ) : ℤ)
  set x₂ : ℤ := -((g + 1 : ℕ) : ℤ)
  set x₃ : ℤ := -((g * (q₀ - 1) * (P.p + 1) : ℕ) : ℤ)
  have h4t := four_term_sigma_pivot_identity_and_coprime hq₀_pr hq₀3 le_rfl hg1 P.hp_prime hgp hndvd
  have haeval_eq :
      (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) =
      (fun i : Fin 2 ↦
        if i = 0 then ((g : ℚ) * (q₀ : ℚ)) / (q₀ : ℚ) ^ 3
        else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 3) := by
    funext i
    split_ifs <;> (dsimp only [x₀, x₁, x₂]; push_cast; ring)
  have hbd := hM4_bd x₀ x₁ x₂ x₃ h4t.1 h4t.2.1 h4t.2.2.1 h4t.2.2.2.1
    h4t.2.2.2.2.2.1 h4t.2.2.2.2.1 h4t.2.2.2.2.2.2.1 h4t.2.2.2.2.2.2.2.1
    h4t.2.2.2.2.2.2.2.2 (haeval_eq ▸ hP_nz)
  -- Radical cancellation at `e₀ = 1`: `rad(x₀ x₁ x₂ x₃) < q₀ * (g + 1) * P.m ≤ 2 * q₀ * g * P.m`.
  have hrad_lt : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) < q₀ * (g + 1) * P.m := by
    have hraw := (four_term_sigma_pivot_radical_cancellation P hα1 hq₀_m
      (by rwa [he1, mul_one]) hndvd).1
    have hmul : q₀ * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) <
        q₀ * (q₀ * (g + 1) * P.m) := by
      have h1 : q₀ ^ 1 * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) <
          q₀ ^ 2 * (g + 1) * P.m := by simpa only [he1, g, x₀, x₁, x₂, x₃] using hraw
      rw [pow_one, sq, mul_assoc] at h1
      simpa only [mul_assoc] using h1
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrad_le_2qgm : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
      2 * (q₀ : ℝ) * (g : ℝ) * (P.m : ℝ) := by
    have hnat : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) ≤ 2 * q₀ * g * P.m :=
      le_trans hrad_lt.le (by
        calc q₀ * (g + 1) * P.m ≤ q₀ * (2 * g) * P.m :=
              Nat.mul_le_mul_right P.m (Nat.mul_le_mul_left q₀ (by omega))
          _ = 2 * q₀ * g * P.m := by ring)
    exact_mod_cast hnat
  have hq3_le : (q₀ : ℝ) ^ 3 ≤ C₀ * (2 * (q₀ : ℝ) * (g : ℝ) * (P.m : ℝ)) ^ c := by
    have hx0_le : (q₀ : ℝ) ^ 3 ≤ (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) : ℝ) := by
      have hnat : q₀ ^ 3 ≤ max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) := by
        have hx0_eq : x₀.natAbs = q₀ ^ 3 := by dsimp only [x₀]; exact Int.natAbs_natCast _
        rw [← hx0_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      exact_mod_cast hnat
    exact le_trans hx0_le (le_trans hbd (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_2qgm (by linarith)) hC₀_pos.le))
  -- Eliminate `P.m` using `n = P.p * P.m ^ 2` and `q₀ ^ 2 ≤ g * P.p`: `q₀ ^ 6 ≤ (C₀^2 * 4^c) * g^(3c) * n^c`.
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hm_pos_r : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast hm_pos
  have hn_nat : n = P.p * P.m ^ 2 := n_eq_alpha_one_td P hα1
  have hn_pos_nat : 0 < n := by rw [hn_nat]; exact Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hq6_le : (q₀ : ℝ) ^ 6 ≤ (C₀ ^ 2 * (4 : ℝ) ^ c) * (g : ℝ) ^ (3 * c) * (n : ℝ) ^ c := by
    have hsq := pow_le_pow_left₀ (by positivity) hq3_le 2
    have hsq' : (q₀ : ℝ) ^ 6 ≤
        (C₀ ^ 2 * (4 : ℝ) ^ c) * (q₀ : ℝ) ^ (2 * c) * (g : ℝ) ^ (2 * c) * ((P.m : ℝ) ^ 2) ^ c := by
      have hL : ((q₀ : ℝ) ^ 3) ^ 2 = (q₀ : ℝ) ^ 6 := by ring
      have hR : (C₀ * (2 * (q₀ : ℝ) * (g : ℝ) * (P.m : ℝ)) ^ c) ^ 2 =
          (C₀ ^ 2 * (4 : ℝ) ^ c) * (q₀ : ℝ) ^ (2 * c) * (g : ℝ) ^ (2 * c) * ((P.m : ℝ) ^ 2) ^ c := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * (q₀ : ℝ) * (g : ℝ) * (P.m : ℝ)) ^ c) 2,
          ← Real.rpow_mul (by positivity),
          Real.mul_rpow (by positivity) hm_pos_r.le,
          Real.mul_rpow (by positivity) hg_pos.le,
          Real.mul_rpow (by norm_num) hq₀_pos.le]
        have h4 : (2 : ℝ) ^ (c * (2 : ℕ)) = (4 : ℝ) ^ c := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        have hm2 : ((P.m : ℝ) ^ 2) ^ c = (P.m : ℝ) ^ (c * (2 : ℕ)) := by
          rw [← Real.rpow_natCast (P.m : ℝ) 2, ← Real.rpow_mul hm_pos_r.le]; congr 1; push_cast; ring
        have hq2c : c * (2 : ℕ) = 2 * c := by push_cast; ring
        rw [h4, hm2, hq2c]; ring
      rwa [hL, hR] at hsq
    have hq2c_le : (q₀ : ℝ) ^ (2 * c) ≤ ((g : ℝ) * (P.p : ℝ)) ^ c := by
      have hq2_le : (q₀ : ℝ) ^ 2 ≤ (g : ℝ) * (P.p : ℝ) := by
        have hnat : q₀ ^ 2 ≤ g * P.p := hgp.symm ▸ (prime_pow_lt_sigma_td hq₀_pr (by decide)).le
        exact_mod_cast hnat
      have h := Real.rpow_le_rpow (sq_nonneg _) hq2_le (by linarith : 0 ≤ c)
      rw [← Real.rpow_natCast (q₀ : ℝ) 2, ← Real.rpow_mul hq₀_pos.le] at h
      simpa only [Nat.cast_ofNat] using h
    have hmul : (q₀ : ℝ) ^ (2 * c) * (q₀ : ℝ) ^ 6 ≤
        (q₀ : ℝ) ^ (2 * c) * ((C₀ ^ 2 * (4 : ℝ) ^ c) * (g : ℝ) ^ (3 * c) * (n : ℝ) ^ c) := by
      have hg3c : (g : ℝ) ^ (2 * c) * (g : ℝ) ^ c = (g : ℝ) ^ (3 * c) := by
        rw [← Real.rpow_add hg_pos]; congr 1; ring
      have hn_c : ((P.m : ℝ) ^ 2) ^ c * (P.p : ℝ) ^ c = (n : ℝ) ^ c := by
        rw [← Real.mul_rpow (sq_nonneg _) hp_pos.le, mul_comm ((P.m : ℝ) ^ 2),
          show (P.p : ℝ) * (P.m : ℝ) ^ 2 = (n : ℝ) by exact_mod_cast hn_nat.symm]
      calc (q₀ : ℝ) ^ (2 * c) * (q₀ : ℝ) ^ 6
            ≤ ((g : ℝ) * (P.p : ℝ)) ^ c * (q₀ : ℝ) ^ 6 :=
              mul_le_mul_of_nonneg_right hq2c_le (by positivity)
        _ ≤ ((g : ℝ) * (P.p : ℝ)) ^ c *
              ((C₀ ^ 2 * (4 : ℝ) ^ c) * (q₀ : ℝ) ^ (2 * c) * (g : ℝ) ^ (2 * c) * ((P.m : ℝ) ^ 2) ^ c) :=
            mul_le_mul_of_nonneg_left hsq' (by positivity)
        _ = (q₀ : ℝ) ^ (2 * c) *
              ((C₀ ^ 2 * (4 : ℝ) ^ c) * ((g : ℝ) ^ (2 * c) * (g : ℝ) ^ c) *
                (((P.m : ℝ) ^ 2) ^ c * (P.p : ℝ) ^ c)) := by
            rw [Real.mul_rpow hg_pos.le hp_pos.le]; ring
        _ = _ := by rw [hg3c, hn_c]
    exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hq₀_pos _)
  -- Combine with `g * (radical n) ^ 2 ≤ 2 * q₀ ^ 2 * n` and `g ≤ n`.
  have hg_rad2 : (g : ℝ) * (radical n : ℝ) ^ 2 ≤ 2 * (q₀ : ℝ) ^ 2 * (n : ℝ) := by
    have hnat := two_mul_g_rad_sq_lt_three_q_sq_n_td P hα1 hq₀_m hq₀3 (by rwa [he1, mul_one])
    have hnat' : g * (radical n) ^ 2 ≤ 2 * q₀ ^ 2 * n := by
      have h2 : 2 * g * (radical n) ^ 2 < 3 * q₀ ^ 2 * n := by simpa only [he1, mul_one, g] using hnat
      have hle : 2 * (g * (radical n) ^ 2) ≤ 2 * (2 * q₀ ^ 2 * n) := by
        calc 2 * (g * (radical n) ^ 2) = 2 * g * (radical n) ^ 2 := by ring
          _ ≤ 3 * q₀ ^ 2 * n := h2.le
          _ ≤ 4 * q₀ ^ 2 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (q₀ ^ 2) (by decide))
          _ = 2 * (2 * q₀ ^ 2 * n) := by ring
      exact Nat.le_of_mul_le_mul_left hle (by decide)
    exact_mod_cast hnat'
  have hg_le_n : (g : ℝ) ≤ (n : ℝ) := by
    have hp5 : 5 ≤ P.p := by have := P.hp4; have := P.hp_prime.two_le; omega
    have hg_lt_q2 : g < q₀ ^ 2 := by
      have h1 : 5 * g ≤ g * P.p := by rw [mul_comm]; exact Nat.mul_le_mul_left g hp5
      have h2 : g * P.p < 2 * q₀ ^ 2 := hgp.symm ▸ sigma_pp_lt_two_mul_td hq₀_pr 2
      omega
    have hq2_le_n : q₀ ^ 2 ≤ n := by
      rw [hn_nat]
      exact le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀_m)) 2)
        (Nat.le_mul_of_pos_left _ P.hp_prime.pos)
    exact_mod_cast (le_trans hg_lt_q2.le hq2_le_n)
  have hrad6 : (radical n : ℝ) ^ 6 ≤ (8 * C₀ ^ 2 * (4 : ℝ) ^ c) * (n : ℝ) ^ (4 + 4 * δ) := by
    have hmul : (g : ℝ) ^ 3 * (radical n : ℝ) ^ 6 ≤
        (g : ℝ) ^ 3 * ((8 * C₀ ^ 2 * (4 : ℝ) ^ c) * (n : ℝ) ^ (4 + 4 * δ)) := by
      have hcube := pow_le_pow_left₀ (by positivity) hg_rad2 3
      have hg3c_split : (g : ℝ) ^ (3 * c) = (g : ℝ) ^ 3 * (g : ℝ) ^ (3 * δ) := by
        rw [← Real.rpow_natCast (g : ℝ) 3, ← Real.rpow_add hg_pos]
        congr 1; dsimp only [c]; push_cast; ring
      have hn_comb : (n : ℝ) ^ (3 * δ) * ((n : ℝ) ^ c * (n : ℝ) ^ 3) = (n : ℝ) ^ (4 + 4 * δ) := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; dsimp only [c]; push_cast; ring
      have hg3δ : (g : ℝ) ^ (3 * δ) ≤ (n : ℝ) ^ (3 * δ) :=
        Real.rpow_le_rpow hg_pos.le hg_le_n (by positivity)
      calc (g : ℝ) ^ 3 * (radical n : ℝ) ^ 6 = ((g : ℝ) * (radical n : ℝ) ^ 2) ^ 3 := by ring
        _ ≤ (2 * (q₀ : ℝ) ^ 2 * (n : ℝ)) ^ 3 := hcube
        _ = 8 * (q₀ : ℝ) ^ 6 * (n : ℝ) ^ 3 := by ring
        _ ≤ 8 * ((C₀ ^ 2 * (4 : ℝ) ^ c) * (g : ℝ) ^ (3 * c) * (n : ℝ) ^ c) * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq6_le (by norm_num)) (by positivity)
        _ = (g : ℝ) ^ 3 * ((8 * C₀ ^ 2 * (4 : ℝ) ^ c) *
              ((g : ℝ) ^ (3 * δ) * ((n : ℝ) ^ c * (n : ℝ) ^ 3))) := by rw [hg3c_split]; ring
        _ ≤ (g : ℝ) ^ 3 * ((8 * C₀ ^ 2 * (4 : ℝ) ^ c) *
              ((n : ℝ) ^ (3 * δ) * ((n : ℝ) ^ c * (n : ℝ) ^ 3))) := by gcongr
        _ = _ := by rw [hn_comb]
    exact le_of_mul_le_mul_left hmul (pow_pos hg_pos 3)
  have hroot := rpow_le_from_nat_pow_td (Nat.cast_nonneg _) hn_pos (by positivity)
    (by decide : 0 < 6) hrad6
  have hC_eq : (8 * C₀ ^ 2 * (4 : ℝ) ^ c) ^ ((1 : ℝ) / ((6 : ℕ) : ℝ)) = C := by
    dsimp only [C]; norm_num
  have hexp : (4 + 4 * δ) / ((6 : ℕ) : ℝ) ≤ (2 : ℝ) / 3 + δ := by push_cast; linarith
  rw [hC_eq] at hroot
  exact hroot.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp) (by positivity))

/-! ### Block 7 — Descartes/Voight Anti-Spoof Filter & Rational Comparison Certificates -/

/-- **Theorem 7 (`descartes_and_voight_radical_atlas_pell7_filter`)**:
Pure-`ℕ`/`ℤ`/`ℚ` anti-spoof and rational exponent certificate:
1. Descartes' spoof `N = 198585576189 = 3²·7²·11²·13²·19²·61` has `radical N = 3480477`,
   fails primality at `22021 = 19²·61`, VIOLATES `(radical N) ^ 20 < 2 * N ^ 11`
   (`2 * N ^ 11 < (radical N) ^ 20`), has true top prime `61 ^ 7 < N ^ 2` while its spoof
   Euler prime violates `22021 ^ 7 < N ^ 2` (`N ^ 2 < 22021 ^ 7`);
2. Voight's negative spoof witness (`-127 + 1 < 0`);
3. Exact rational exponent comparisons: `11/20 < 5/9`, `16/29 < 5/9 < 14/25 < 4/7`,
   `2/7 < 4/13`, `4/7 < 15/26`, `29/50 < 7/12`, `2/3 < 3/4`. -/
theorem descartes_and_voight_radical_atlas_pell7_filter :
    let N : ℕ := 198585576189
    (IsSpoofPerfect descartesSpoof ∧
      ¬ Nat.Perfect N ∧
      radical N = 3480477 ∧
      2 * N ^ 11 < (radical N) ^ 20 ∧
      ¬ ((radical N) ^ 20 < 2 * N ^ 11) ∧
      61 ^ 7 < N ^ 2 ∧
      N ^ 2 < 22021 ^ 7 ∧
      22021 = 19 ^ 2 * 61 ∧
      ¬ Nat.Prime 22021) ∧
    ((-127 : ℤ) + 1 < 0 ∧
      (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2) ∧
    ((11 : ℚ) / 20 < 5 / 9 ∧
      (16 : ℚ) / 29 < 5 / 9 ∧ (5 : ℚ) / 9 < 14 / 25 ∧ (14 : ℚ) / 25 < 4 / 7 ∧
      (2 : ℚ) / 7 < 4 / 13 ∧
      (4 : ℚ) / 7 < 15 / 26 ∧
      (29 : ℚ) / 50 < 7 / 12 ∧
      (2 : ℚ) / 3 < 3 / 4) := by
  intro N
  have hrad : radical N = 3480477 := descartesSpoof_tierC_final_three_slices_filter.2.2.1
  have hviol : 2 * N ^ 11 < (radical N) ^ 20 := by
    rw [hrad]; dsimp only [N]; norm_num
  exact ⟨⟨descartesSpoof_isSpoofPerfect,
      descartesSpoof_tierC_final_three_slices_filter.2.1,
      hrad,
      hviol,
      not_lt_of_gt hviol,
      by dsimp only [N]; norm_num,
      by dsimp only [N]; norm_num,
      by decide,
      descartesSpoof_tierC_final_three_slices_filter.2.2.2.2.2.1⟩,
    ⟨by decide, voight_spoof.1⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

end Strategy.Proofs
