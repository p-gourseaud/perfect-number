module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Strategy.CanonicalForm
public import Strategy.Proofs.GlobalHilbertBrauerOPNObstructions
public import Strategy.Proofs.PrimalityAblation

import Assumptions.Proofs.AcquaahKonyagin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.TargetDRadicalAtlasAndPell7
import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
import Strategy.Proofs.TopPrimesEngine

/-!
# Target D: Global Unconditional Radical `39/62`, Squarefree-Hit `8/31` & `EffectiveABC`-Only `2/7 + δ` for ALL `e₀ = 1`

Formalizes completely in Lean `v4.37.0` + Mathlib `v4.37.0` using only standard foundations
(`[propext, Classical.choice, Quot.sound]`, strictly `IMP-06`-clean):

1. **`alpha_one_e1_prime_sq_dvd_half_succ_le_71`** (100% Unconditional Pure-`ℕ` `r² ∣ h` Annihilation):
   For `P.α = 1`, `e₀ = 1`, `P.p ∣ q₀^2 + q₀ + 1`, `q₀ < P.p`, and any odd prime `r` with
   `r^2 + r + 1 = t_r * q₀` and `r^2 ∣ (P.p + 1) / 2`, we have `r ≤ 71`, `q₀ ≤ 5113`, and
   `P.p ≤ 26147883`.
2. **`odd_perfect_unconditional_radical_thirtynine_sixtyseconds`** (100% Unconditional Pure-`ℕ`):
   `∃ C : ℕ, 0 < C ∧ ∀ n, Odd n → Nat.Perfect n → (radical n) ^ 62 < C * n ^ 39`
   (pure elementary proof, zero `OchemRao`, zero `10^17 ≤ n`).
3. **`odd_perfect_unconditional_radical_39_62_real_and_e1_sqfree_8_31`** (100% Unconditional):
   Real-power `radical n ≤ C * n ^ (39 / 62)` for ALL OPNs AND unconditional `8/31` largest-prime
   bound `P.p ^ 31 < C * n ^ 8 ∧ (nthLargestPrimeFactor n 1) ^ 31 < C * n ^ 8` for all
   squarefree-hit `e₀ = 1` OPNs.
4. **`alpha_one_e1_all_top_prime_two_sevenths_of_effective_abc`** (`EffectiveABC` ALONE, 0-`Poly`,
   0-`M4`, 0-`hTV`):
   For ALL `e₀ = 1` OPNs and every `δ > 0`, `P.p ≤ C * n ^ (2 / 7 + δ)` and
   `nthLargestPrimeFactor n 1 ≤ C * n ^ (2 / 7 + δ)`.
5. **`descartes_and_voight_unconditional_radical_39_62_filter`**:
   Pure-`ℕ`/`ℤ`/`ℚ` anti-spoof certification on Descartes' and Voight's spoofs and the full
   rational exponent dominance chains.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Pure-`ℕ`, Real-Power Helpers & L1 (`e1_master_elim_gt`) -/

private theorem m_pos_g39 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_eq_alpha_one_g39 {n : ℕ} (P : OddPerfectParams n) (hα : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq
  rwa [hα, pow_one] at h

private theorem odd_of_dvd_odd_g39 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_g39 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem prime_pow_lt_sigma_g39 {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem sigma_prime_pow_two_eq_g39 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem two_mul_quad_lt_three_sq_g39 {x : ℕ} (hx : 3 ≤ x) :
    2 * (x ^ 2 + x + 1) < 3 * x ^ 2 := by
  have h1 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  rw [sq]
  omega

private theorem two_mul_sigma_lt_three_mul_g39 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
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

private theorem radical_pos_g39 (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

private theorem radical_le_self_g39 {m : ℕ} (hm : 0 < m) : radical m ≤ m :=
  Nat.le_of_dvd hm (radical_dvd_self hm.ne').1

private theorem radical_sq_le_p_mul_n_g39 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (radical n) ^ 2 ≤ P.p * n := by
  have hm_pos : 0 < P.m := m_pos_g39 P
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hle : radical n ≤ P.p * P.m := by
    rw [hrad_n]
    exact Nat.mul_le_mul_left P.p (radical_le_self_g39 hm_pos)
  calc (radical n) ^ 2 ≤ (P.p * P.m) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = P.p * (P.p * P.m ^ 2) := by ring
    _ = P.p * n := by rw [← n_eq_alpha_one_g39 P hα1]

private theorem sigma_m_sq_lt_two_m_sq_g39 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_g39 P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc P.p ^ P.α * σ 1 (P.m ^ 2)
          < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by dsimp only [OddPerfectParams.m]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_dvd_lt_two_sq_g39 {M A B : ℕ} (hM : M = A * B) (hcop : Nat.Coprime A B)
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

private theorem prime_dvd_finset_prod_g39 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem coprime_prod_prime_pow_g39 (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_g39 (T : Finset ℕ) (f : ℕ → ℕ)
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

private theorem sigma_sq_eq_prod_components_g39 {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ r ∈ M.primeFactors, σ 1 (r ^ (2 * M.factorization r)) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [sigma_one_eq_prod_primeFactors hM2, Nat.primeFactors_pow M (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem div_radical_eq_prod_sub_one_g39 {M : ℕ} (hM : 0 < M) :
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

private theorem pow_target_of_pow_lt_g39 {x n A P Q a b m : ℕ}
    (h : x ^ Q < A * n ^ P) (hA : 1 ≤ A) (hn : 1 ≤ n) (ha : a ≠ 0)
    (hexp : a * P ≤ b * Q) (hm : a ≤ m * Q) :
    x ^ a < A ^ m * n ^ b := by
  have hpow : (x ^ a) ^ Q < (A ^ m * n ^ b) ^ Q := by
    have h1 := Nat.pow_lt_pow_left h ha
    have hA_le : A ^ a ≤ (A ^ m) ^ Q := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hA hm
    have hn_le : n ^ (a * P) ≤ n ^ (b * Q) := Nat.pow_le_pow_right hn hexp
    calc (x ^ a) ^ Q = (x ^ Q) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (A * n ^ P) ^ a := h1
      _ = A ^ a * n ^ (a * P) := by rw [mul_pow, ← pow_mul, mul_comm P a]
      _ ≤ (A ^ m) ^ Q * n ^ (b * Q) := Nat.mul_le_mul hA_le hn_le
      _ = (A ^ m * n ^ b) ^ Q := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact lt_of_pow_lt_pow_left₀ Q (Nat.zero_le _) hpow

private theorem rad_pow_of_p_pow_lt_g39 {n A c d : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hn : 1 ≤ n) (h : P.p ^ d < A * n ^ c) :
    (radical n) ^ (2 * d) < A * n ^ (c + d) := by
  have hsq : (radical n) ^ 2 ≤ P.p * n := radical_sq_le_p_mul_n_g39 P hα1
  calc (radical n) ^ (2 * d) = ((radical n) ^ 2) ^ d := by rw [pow_mul]
    _ ≤ (P.p * n) ^ d := Nat.pow_le_pow_left hsq d
    _ = P.p ^ d * n ^ d := mul_pow P.p n d
    _ < (A * n ^ c) * n ^ d := Nat.mul_lt_mul_of_pos_right h (pow_pos hn d)
    _ = A * n ^ (c + d) := by rw [mul_assoc, ← pow_add]

private theorem rpow_le_from_nat_pow_g39 {x y A : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 < y)
    (hA : 0 < A) (hk : 0 < k) {α : ℝ} (hpow : x ^ k ≤ A * y ^ α) :
    x ≤ A ^ ((1 : ℝ) / (k : ℝ)) * y ^ (α / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hroot := Real.rpow_le_rpow (pow_nonneg hx k) hpow (div_nonneg zero_le_one hk_pos.le)
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_one_div_cancel hk_pos.ne', Real.rpow_one,
    Real.mul_rpow hA.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le,
    mul_one_div] at hroot
  exact hroot

/-- **L1 (`e1_master_elim_gt`)**: Pure-`ℕ` master elimination lemma for `e₀ = 1` Euler generators.
Handles all `A, B, D : ℕ` (including `B = 0` and `D = 0`) cleanly without case splits. -/
private theorem e1_master_elim_gt {g p q₀ t n C₁ C₂ A B D : ℕ}
    (hg : 1 ≤ g) (hp : 1 ≤ p) (hq₀ : 1 ≤ q₀)
    (hH1 : g * p ^ 2 * q₀ ^ 2 * t < 2 * n)
    (hH2 : 2 * g * p < 3 * q₀ ^ 2)
    (hH3 : C₁ * q₀ ^ D < C₂ * g ^ A * t ^ B)
    (hexp : 2 * A ≤ 4 * B + D) :
    C₁ ^ 2 * 2 ^ D * p ^ (6 * B + D) < C₂ ^ 2 * 3 ^ (2 * B + D) * n ^ (2 * B) := by
  have hH3_sq : C₁ ^ 2 * q₀ ^ (2 * D) < C₂ ^ 2 * g ^ (2 * A) * t ^ (2 * B) := by
    have h := Nat.pow_lt_pow_left hH3 (by decide : 2 ≠ 0)
    have hlhs : (C₁ * q₀ ^ D) ^ 2 = C₁ ^ 2 * q₀ ^ (2 * D) := by
      rw [mul_pow, ← pow_mul, mul_comm D 2]
    have hrhs : (C₂ * g ^ A * t ^ B) ^ 2 = C₂ ^ 2 * g ^ (2 * A) * t ^ (2 * B) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm A 2, mul_comm B 2]
    rwa [hlhs, hrhs] at h
  have hH1_pow : g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B) ≤
      2 ^ (2 * B) * n ^ (2 * B) := by
    have h := Nat.pow_le_pow_left hH1.le (2 * B)
    have hlhs : (g * p ^ 2 * q₀ ^ 2 * t) ^ (2 * B) =
        g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
    have hrhs : (2 * n) ^ (2 * B) = 2 ^ (2 * B) * n ^ (2 * B) := mul_pow 2 n (2 * B)
    rwa [hlhs, hrhs] at h
  have hH2_pow : 2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D) ≤
      3 ^ (2 * B + D) * q₀ ^ (4 * B + 2 * D) := by
    have h := Nat.pow_le_pow_left hH2.le (2 * B + D)
    have hlhs : (2 * g * p) ^ (2 * B + D) =
        2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D) := by
      rw [mul_pow, mul_pow]
    have hrhs : (3 * q₀ ^ 2) ^ (2 * B + D) = 3 ^ (2 * B + D) * q₀ ^ (4 * B + 2 * D) := by
      rw [mul_pow, ← pow_mul]
      congr 2; ring
    rwa [hlhs, hrhs] at h
  have hpos_mid : 0 < 3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) := by
    positivity
  have hg_le : g ^ (2 * A) ≤ g ^ (4 * B + D) := Nat.pow_le_pow_right hg hexp
  have hchain : (2 ^ (2 * B) * g ^ (2 * A)) * (C₁ ^ 2 * 2 ^ D * p ^ (6 * B + D)) <
      (2 ^ (2 * B) * g ^ (2 * A)) * (C₂ ^ 2 * 3 ^ (2 * B + D) * n ^ (2 * B)) := by
    have hstep0 : (2 ^ (2 * B) * g ^ (2 * A)) * (C₁ ^ 2 * 2 ^ D * p ^ (6 * B + D)) ≤
        C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
          (2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D)) := by
      have heq : C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
          (2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D)) =
          (2 ^ (2 * B) * g ^ (4 * B + D)) * (C₁ ^ 2 * 2 ^ D * p ^ (6 * B + D)) := by
        have h2 : 2 ^ (2 * B + D) = 2 ^ (2 * B) * 2 ^ D := pow_add 2 (2 * B) D
        have hg_add : g ^ (2 * B) * g ^ (2 * B + D) = g ^ (4 * B + D) := by
          rw [← pow_add]; congr 1; ring
        have hp_add : p ^ (4 * B) * p ^ (2 * B + D) = p ^ (6 * B + D) := by
          rw [← pow_add]; congr 1; ring
        calc C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
              (2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D))
            = 2 ^ (2 * B + D) * (g ^ (2 * B) * g ^ (2 * B + D)) *
                (p ^ (4 * B) * p ^ (2 * B + D)) * C₁ ^ 2 := by ring
          _ = (2 ^ (2 * B) * 2 ^ D) * g ^ (4 * B + D) * p ^ (6 * B + D) * C₁ ^ 2 := by
              rw [h2, hg_add, hp_add]
          _ = (2 ^ (2 * B) * g ^ (4 * B + D)) * (C₁ ^ 2 * 2 ^ D * p ^ (6 * B + D)) := by ring
      rw [heq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_le)
    have hstep1 : C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
          (2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D)) ≤
        (3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B)) *
          (C₁ ^ 2 * q₀ ^ (2 * D)) := by
      have hmul := Nat.mul_le_mul_left (C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B)) hH2_pow
      have hq_add : q₀ ^ (4 * B + 2 * D) = q₀ ^ (4 * B) * q₀ ^ (2 * D) := pow_add q₀ (4 * B) (2 * D)
      calc C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
            (2 ^ (2 * B + D) * g ^ (2 * B + D) * p ^ (2 * B + D))
          ≤ C₁ ^ 2 * g ^ (2 * B) * p ^ (4 * B) *
              (3 ^ (2 * B + D) * q₀ ^ (4 * B + 2 * D)) := hmul
        _ = (3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B)) *
              (C₁ ^ 2 * q₀ ^ (2 * D)) := by rw [hq_add]; ring
    have hstep2 : (3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B)) *
          (C₁ ^ 2 * q₀ ^ (2 * D)) <
        (C₂ ^ 2 * 3 ^ (2 * B + D) * g ^ (2 * A)) *
          (g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B)) := by
      calc (3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B)) *
            (C₁ ^ 2 * q₀ ^ (2 * D))
          < (3 ^ (2 * B + D) * g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B)) *
              (C₂ ^ 2 * g ^ (2 * A) * t ^ (2 * B)) :=
              Nat.mul_lt_mul_of_pos_left hH3_sq hpos_mid
        _ = (C₂ ^ 2 * 3 ^ (2 * B + D) * g ^ (2 * A)) *
              (g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B)) := by ring
    have hstep3 : (C₂ ^ 2 * 3 ^ (2 * B + D) * g ^ (2 * A)) *
          (g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B)) ≤
        (2 ^ (2 * B) * g ^ (2 * A)) * (C₂ ^ 2 * 3 ^ (2 * B + D) * n ^ (2 * B)) := by
      calc (C₂ ^ 2 * 3 ^ (2 * B + D) * g ^ (2 * A)) *
            (g ^ (2 * B) * p ^ (4 * B) * q₀ ^ (4 * B) * t ^ (2 * B))
          ≤ (C₂ ^ 2 * 3 ^ (2 * B + D) * g ^ (2 * A)) * (2 ^ (2 * B) * n ^ (2 * B)) :=
            Nat.mul_le_mul_left _ hH1_pow
        _ = (2 ^ (2 * B) * g ^ (2 * A)) * (C₂ ^ 2 * 3 ^ (2 * B + D) * n ^ (2 * B)) := by ring
    exact lt_of_le_of_lt (le_trans hstep0 hstep1) (lt_of_lt_of_le hstep2 hstep3)
  exact Nat.lt_of_mul_lt_mul_left hchain

/-! ### Block 1 — L2: 100% Unconditional Pure-`ℕ` `r² ∣ h` Annihilation -/

/-- Pure-`ℕ` arithmetic core of L2: from `2 * g * w * r^2 = q₀^2 + q₀ + 1 + g`,
`r^2 + r + 1 = t_r * q₀`, `g < q₀`, and parity of `r, g, w`, forces `r ≤ 71`. -/
private theorem r_sq_dvd_h_bound_core_g39 {q₀ r g w t_r : ℕ}
    (hr_odd : Odd r) (hr3 : 3 ≤ r) (hg_odd : Odd g) (hg1 : 1 ≤ g)
    (hw_odd : Odd w) (hw1 : 1 ≤ w) (hg_lt : g < q₀)
    (h2gh : 2 * g * w * r ^ 2 = q₀ ^ 2 + q₀ + 1 + g)
    (hr_phi3 : r ^ 2 + r + 1 = t_r * q₀) :
    r ≤ 71 := by
  by_contra hgt
  have hr73 : 73 ≤ r := by
    have := Nat.odd_iff.mp hr_odd
    omega
  set M : ℕ := (t_r + 2) * r + t_r ^ 2 * (g + 1) + t_r + 1
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hident : 2 * g * t_r ^ 2 * (w * r ^ 2) = r ^ 2 * (r ^ 2 + 2 * r + t_r + 3) + M := by
    have hstep : 2 * g * t_r ^ 2 * (w * r ^ 2) = t_r ^ 2 * (2 * g * w * r ^ 2) := by ring
    rw [hstep, h2gh]
    have hq_sub : t_r ^ 2 * (q₀ ^ 2 + q₀ + 1 + g) =
        (t_r * q₀) ^ 2 + t_r * (t_r * q₀) + t_r ^ 2 * (g + 1) := by ring
    rw [hq_sub, ← hr_phi3]
    dsimp only [M]
    ring
  have hr2_dvd_M : r ^ 2 ∣ M := by
    have hlhs : r ^ 2 ∣ 2 * g * t_r ^ 2 * (w * r ^ 2) :=
      ⟨2 * g * t_r ^ 2 * w, by ring⟩
    rw [hident] at hlhs
    exact (Nat.dvd_add_right (dvd_mul_right (r ^ 2) _)).mp hlhs
  have h2gw_lt : 2 * g * w * r ^ 2 < (q₀ + 1) ^ 2 := by
    rw [h2gh]; nlinarith
  have hno_between : ¬ (r ^ 2 < M ∧ M < 2 * r ^ 2) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := hr2_dvd_M
    have hk_ge2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · rw [mul_zero] at hk; omega
      · simp only [zero_add, mul_one] at hk; omega
      · omega
    have hge : 2 * r ^ 2 ≤ M := by
      rw [hk, mul_comm (r ^ 2) k]; exact Nat.mul_le_mul_right (r ^ 2) hk_ge2
    omega
  have hno_below : ¬ (M < r ^ 2) := fun hlt ↦
    not_le_of_gt hlt (Nat.le_of_dvd hM_pos hr2_dvd_M)
  by_cases hg1_eq : g = 1
  · subst hg1_eq
    by_cases hw1_eq : w = 1
    · subst hw1_eq
      -- Subcase `(g = 1, w = 1)`: `r^2 < M < 2 * r^2`.
      have h2t2_gt : r ^ 2 < 2 * t_r ^ 2 := by
        have hr4_lt : r ^ 2 * r ^ 2 < r ^ 2 * (2 * t_r ^ 2) := by
          have : r ^ 2 * (2 * t_r ^ 2) = 2 * 1 * t_r ^ 2 * (1 * r ^ 2) := by ring
          rw [this, hident]
          have : 0 < r ^ 2 := pow_pos (by omega) 2
          nlinarith
        exact Nat.lt_of_mul_lt_mul_left hr4_lt
      have hM_gt : r ^ 2 < M := by dsimp only [M]; nlinarith
      have hq_lt_2r : q₀ < 2 * r := by
        have hsq : q₀ ^ 2 < (2 * r) ^ 2 := by nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have h4tr_le : 4 * t_r ≤ 3 * r := by
        have hq2_ge : 2 * r ^ 2 ≤ q₀ ^ 2 + 2 * r + 2 := by linarith
        have hpoly : 16 * (r ^ 2 + r + 1) ^ 2 + 9 * r ^ 2 * (2 * r + 2) ≤ 18 * r ^ 4 := by
          have h1 : 50 * r ^ 3 + 66 * r ^ 2 + 32 * r + 16 ≤ 2 * r ^ 4 := by
            have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
              rw [show r ^ 4 = r * r ^ 3 by ring]
              exact Nat.mul_le_mul_right (r ^ 3) hr73
            have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
              rw [show r ^ 3 = r * r ^ 2 by ring]
              exact Nat.mul_le_mul_right (r ^ 2) hr73
            have h73_1 : 73 * r ≤ r ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul_right r hr73
            nlinarith
          nlinarith
        have hsq_le : (4 * t_r * q₀) ^ 2 ≤ (3 * r * q₀) ^ 2 := by
          calc (4 * t_r * q₀) ^ 2 = 16 * (t_r * q₀) ^ 2 := by ring
            _ = 16 * (r ^ 2 + r + 1) ^ 2 := by rw [← hr_phi3]
            _ ≤ 9 * r ^ 2 * q₀ ^ 2 := by nlinarith
            _ = (3 * r * q₀) ^ 2 := by ring
        have hmul : 4 * t_r * q₀ ≤ 3 * r * q₀ := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq_le
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hM_lt : M < 2 * r ^ 2 := by
        have h16M : 16 * M < 32 * r ^ 2 := by
          have h1 : 16 * t_r ^ 2 ≤ 9 * r ^ 2 := by
            have h := Nat.pow_le_pow_left h4tr_le 2; linarith
          have h2 : 4 * t_r * r ≤ 3 * r ^ 2 := by
            have h := Nat.mul_le_mul_right r h4tr_le; linarith
          dsimp only [M]; nlinarith
        omega
      exact hno_between ⟨hM_gt, hM_lt⟩
    · -- Subcase `(g = 1, w ≥ 3)`: `M < r^2`.
      have hw3 : 3 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
      have h6r2_lt : 6 * r ^ 2 < (q₀ + 1) ^ 2 := by
        have : 6 * r ^ 2 ≤ 2 * 1 * w * r ^ 2 := by
          have := Nat.mul_le_mul_right (r ^ 2) (by omega : 6 ≤ 2 * 1 * w); linarith
        exact lt_of_le_of_lt this h2gw_lt
      have h9tr_le : 9 * t_r ≤ 4 * r := by
        have hpoly : (9 * r ^ 2 + 13 * r + 9) ^ 2 ≤ 96 * r ^ 4 := by
          have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
            rw [show r ^ 4 = r * r ^ 3 by ring]; exact Nat.mul_le_mul_right (r ^ 3) hr73
          have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
            rw [show r ^ 3 = r * r ^ 2 by ring]; exact Nat.mul_le_mul_right (r ^ 2) hr73
          have h73_1 : 73 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr73
          nlinarith
        have hsq_lt : (9 * (r ^ 2 + r + 1) + 4 * r) ^ 2 < (4 * r * (q₀ + 1)) ^ 2 := by
          calc (9 * (r ^ 2 + r + 1) + 4 * r) ^ 2 = (9 * r ^ 2 + 13 * r + 9) ^ 2 := by ring
            _ ≤ 96 * r ^ 4 := hpoly
            _ = 16 * r ^ 2 * (6 * r ^ 2) := by ring
            _ < 16 * r ^ 2 * (q₀ + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left h6r2_lt (by positivity)
            _ = (4 * r * (q₀ + 1)) ^ 2 := by ring
        have hlin : 9 * (r ^ 2 + r + 1) + 4 * r < 4 * r * (q₀ + 1) :=
          lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
        have hmul : 9 * t_r * q₀ ≤ 4 * r * q₀ := by
          rw [show 9 * t_r * q₀ = 9 * (t_r * q₀) by ring, ← hr_phi3]; linarith
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hM_lt : M < r ^ 2 := by
        have h81M : 81 * M < 81 * r ^ 2 := by
          have h1 : 81 * t_r ^ 2 ≤ 16 * r ^ 2 := by
            have h := Nat.pow_le_pow_left h9tr_le 2; linarith
          have h2 : 9 * t_r * r ≤ 4 * r ^ 2 := by
            have h := Nat.mul_le_mul_right r h9tr_le; linarith
          dsimp only [M]; nlinarith
        omega
      exact hno_below hM_lt
  · by_cases hg3_eq : g = 3
    · subst hg3_eq
      by_cases hw1_eq : w = 1
      · subst hw1_eq
        -- Subcase `(g = 3, w = 1)` (PROBER CATCH #1): `r^2 < M < 2 * r^2`.
        have h6t2_gt : r ^ 2 < 6 * t_r ^ 2 := by
          have hr4_lt : r ^ 2 * r ^ 2 < r ^ 2 * (6 * t_r ^ 2) := by
            have : r ^ 2 * (6 * t_r ^ 2) = 2 * 3 * t_r ^ 2 * (1 * r ^ 2) := by ring
            rw [this, hident]
            have : 0 < r ^ 2 := pow_pos (by omega) 2
            nlinarith
          exact Nat.lt_of_mul_lt_mul_left hr4_lt
        have h3tr_gt : r < 3 * t_r := by
          have hsq : (2 * r) ^ 2 < (6 * t_r) ^ 2 := by nlinarith
          have h2 : 2 * r < 6 * t_r := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
          omega
        have hM_gt : r ^ 2 < M := by
          have h6M : 6 * r ^ 2 < 6 * M := by dsimp only [M]; nlinarith
          omega
        have hq_lt_3r : q₀ < 3 * r := by
          have hsq : q₀ ^ 2 < (3 * r) ^ 2 := by nlinarith
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
        have h2tr_le : 2 * t_r ≤ r := by
          have hpoly : 4 * (r ^ 2 + r + 1) ^ 2 + r ^ 2 * (3 * r + 4) ≤ 6 * r ^ 4 := by
            have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
              rw [show r ^ 4 = r * r ^ 3 by ring]; exact Nat.mul_le_mul_right (r ^ 3) hr73
            have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
              rw [show r ^ 3 = r * r ^ 2 by ring]; exact Nat.mul_le_mul_right (r ^ 2) hr73
            have h73_1 : 73 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr73
            nlinarith
          have hsq_le : (2 * t_r * q₀) ^ 2 ≤ (r * q₀) ^ 2 := by
            calc (2 * t_r * q₀) ^ 2 = 4 * (t_r * q₀) ^ 2 := by ring
              _ = 4 * (r ^ 2 + r + 1) ^ 2 := by rw [← hr_phi3]
              _ ≤ r ^ 2 * q₀ ^ 2 := by nlinarith
              _ = (r * q₀) ^ 2 := by ring
          have hmul : 2 * t_r * q₀ ≤ r * q₀ :=
            le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq_le
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have hM_lt : M < 2 * r ^ 2 := by
          have h2M : 2 * M < 4 * r ^ 2 := by
            have h1 : 4 * t_r ^ 2 ≤ r ^ 2 := by
              have h := Nat.pow_le_pow_left h2tr_le 2; linarith
            have h2 : 2 * t_r * r ≤ r ^ 2 := by
              have h := Nat.mul_le_mul_right r h2tr_le; linarith
            dsimp only [M]; nlinarith
          omega
        exact hno_between ⟨hM_gt, hM_lt⟩
      · -- Subcase `(g = 3, w ≥ 3)`: `M < r^2`.
        have hw3 : 3 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
        have h18r2_lt : 18 * r ^ 2 < (q₀ + 1) ^ 2 := by
          have : 18 * r ^ 2 ≤ 2 * 3 * w * r ^ 2 := by
            have := Nat.mul_le_mul_right (r ^ 2) (by omega : 18 ≤ 2 * 3 * w); linarith
          exact lt_of_le_of_lt this h2gw_lt
        have h4tr_le : 4 * t_r ≤ r := by
          have hpoly : (4 * r ^ 2 + 5 * r + 4) ^ 2 ≤ 18 * r ^ 4 := by
            have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
              rw [show r ^ 4 = r * r ^ 3 by ring]; exact Nat.mul_le_mul_right (r ^ 3) hr73
            have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
              rw [show r ^ 3 = r * r ^ 2 by ring]; exact Nat.mul_le_mul_right (r ^ 2) hr73
            have h73_1 : 73 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr73
            nlinarith
          have hsq_lt : (4 * (r ^ 2 + r + 1) + r) ^ 2 < (r * (q₀ + 1)) ^ 2 := by
            calc (4 * (r ^ 2 + r + 1) + r) ^ 2 = (4 * r ^ 2 + 5 * r + 4) ^ 2 := by ring
              _ ≤ 18 * r ^ 4 := hpoly
              _ = r ^ 2 * (18 * r ^ 2) := by ring
              _ < r ^ 2 * (q₀ + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left h18r2_lt (by positivity)
              _ = (r * (q₀ + 1)) ^ 2 := by ring
          have hlin : 4 * (r ^ 2 + r + 1) + r < r * (q₀ + 1) :=
            lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
          have hmul : 4 * t_r * q₀ ≤ r * q₀ := by
            rw [show 4 * t_r * q₀ = 4 * (t_r * q₀) by ring, ← hr_phi3]; linarith
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        have hM_lt : M < r ^ 2 := by
          have h4M : 4 * M < 4 * r ^ 2 := by
            have h1 : 16 * t_r ^ 2 ≤ r ^ 2 := by
              have h := Nat.pow_le_pow_left h4tr_le 2; linarith
            have h2 : 4 * t_r * r ≤ r ^ 2 := by
              have h := Nat.mul_le_mul_right r h4tr_le; linarith
            dsimp only [M]; nlinarith
          omega
        exact hno_below hM_lt
    · -- Subcase `(g ≥ 5, w ≥ 1)`: `3 * t_r ≤ r` and `45 * M * r^2 < 45 * r^4` (`M < r^2`).
      have hg5 : 5 ≤ g := by have := Nat.odd_iff.mp hg_odd; omega
      have h10r2_lt : 10 * r ^ 2 < (q₀ + 1) ^ 2 := by
        have hgw5 : 5 ≤ g * w := le_trans hg5 (Nat.le_mul_of_pos_right g hw1)
        have : 10 * r ^ 2 ≤ 2 * g * w * r ^ 2 := by
          calc 10 * r ^ 2 = (2 * 5) * r ^ 2 := by ring
            _ ≤ (2 * (g * w)) * r ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hgw5)
            _ = 2 * g * w * r ^ 2 := by ring
        exact lt_of_le_of_lt this h2gw_lt
      have h3tr_le : 3 * t_r ≤ r := by
        have hpoly : (3 * r ^ 2 + 4 * r + 3) ^ 2 ≤ 10 * r ^ 4 := by
          have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
            rw [show r ^ 4 = r * r ^ 3 by ring]; exact Nat.mul_le_mul_right (r ^ 3) hr73
          have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
            rw [show r ^ 3 = r * r ^ 2 by ring]; exact Nat.mul_le_mul_right (r ^ 2) hr73
          have h73_1 : 73 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr73
          nlinarith
        have hsq_lt : (3 * (r ^ 2 + r + 1) + r) ^ 2 < (r * (q₀ + 1)) ^ 2 := by
          calc (3 * (r ^ 2 + r + 1) + r) ^ 2 = (3 * r ^ 2 + 4 * r + 3) ^ 2 := by ring
            _ ≤ 10 * r ^ 4 := hpoly
            _ = r ^ 2 * (10 * r ^ 2) := by ring
            _ < r ^ 2 * (q₀ + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left h10r2_lt (by positivity)
            _ = (r * (q₀ + 1)) ^ 2 := by ring
        have hlin : 3 * (r ^ 2 + r + 1) + r < r * (q₀ + 1) :=
          lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt
        have hmul : 3 * t_r * q₀ ≤ r * q₀ := by
          rw [show 3 * t_r * q₀ = 3 * (t_r * q₀) by ring, ← hr_phi3]; linarith
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have htr_pos : 0 < t_r := by
        rcases Nat.eq_zero_or_pos t_r with h0 | hpos
        · rw [h0, zero_mul] at hr_phi3; omega
        · exact hpos
      have hg_term_lt : 45 * ((g + 1) * t_r ^ 2) * r ^ 2 < 3 * (3 * r ^ 2 + 4 * r + 3) ^ 2 := by
        have h2gr2 : 2 * g * r ^ 2 < (q₀ + 1) ^ 2 :=
          lt_of_le_of_lt (by
            have : 2 * g * r ^ 2 * 1 ≤ 2 * g * r ^ 2 * w := Nat.mul_le_mul_left _ hw1
            linarith) h2gw_lt
        have h3tq : 3 * (t_r * (q₀ + 1)) ≤ 3 * r ^ 2 + 4 * r + 3 := by
          have : t_r * (q₀ + 1) = r ^ 2 + r + 1 + t_r := by rw [mul_add, mul_one, ← hr_phi3]
          omega
        have hmul2 : 2 * (45 * ((g + 1) * t_r ^ 2) * r ^ 2) < 2 * (3 * (3 * r ^ 2 + 4 * r + 3) ^ 2) := by
          calc 2 * (45 * ((g + 1) * t_r ^ 2) * r ^ 2)
                = 9 * (5 * (g + 1)) * (2 * r ^ 2) * t_r ^ 2 := by ring
            _ ≤ 9 * (6 * g) * (2 * r ^ 2) * t_r ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left 9 (by omega : 5 * (g + 1) ≤ 6 * g)))
            _ = (54 * t_r ^ 2) * (2 * g * r ^ 2) := by ring
            _ < (54 * t_r ^ 2) * (q₀ + 1) ^ 2 :=
                Nat.mul_lt_mul_of_pos_left h2gr2 (Nat.mul_pos (by decide) (pow_pos htr_pos 2))
            _ = 6 * (3 * (t_r * (q₀ + 1))) ^ 2 := by ring
            _ ≤ 6 * (3 * r ^ 2 + 4 * r + 3) ^ 2 :=
                Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h3tq 2)
            _ = 2 * (3 * (3 * r ^ 2 + 4 * r + 3) ^ 2) := by ring
        omega
      have h45M : 45 * M * r ^ 2 < 45 * r ^ 4 := by
        have hlin_coef : 45 * ((t_r + 2) * r + t_r + 1) ≤ 15 * r ^ 2 + 105 * r + 45 := by
          have h1 : 45 * t_r * r ≤ 15 * r ^ 2 := by
            calc 45 * t_r * r = 15 * (3 * t_r) * r := by ring
              _ ≤ 15 * r * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 15 h3tr_le)
              _ = 15 * r ^ 2 := by ring
          have h2 : 45 * t_r ≤ 15 * r := by omega
          calc 45 * ((t_r + 2) * r + t_r + 1) = 45 * t_r * r + 90 * r + 45 * t_r + 45 := by ring
            _ ≤ 15 * r ^ 2 + 90 * r + 15 * r + 45 := by omega
            _ = 15 * r ^ 2 + 105 * r + 45 := by ring
        have hlin_part : 45 * ((t_r + 2) * r + t_r + 1) * r ^ 2 ≤
            15 * r ^ 4 + 105 * r ^ 3 + 45 * r ^ 2 := by
          calc 45 * ((t_r + 2) * r + t_r + 1) * r ^ 2
                ≤ (15 * r ^ 2 + 105 * r + 45) * r ^ 2 := Nat.mul_le_mul_right (r ^ 2) hlin_coef
            _ = 15 * r ^ 4 + 105 * r ^ 3 + 45 * r ^ 2 := by ring
        have hpoly_gap : (15 * r ^ 4 + 105 * r ^ 3 + 45 * r ^ 2) +
            3 * (3 * r ^ 2 + 4 * r + 3) ^ 2 ≤ 45 * r ^ 4 := by
          have h73 : 73 * r ^ 3 ≤ r ^ 4 := by
            rw [show r ^ 4 = r * r ^ 3 by ring]; exact Nat.mul_le_mul_right (r ^ 3) hr73
          have h73_2 : 73 * r ^ 2 ≤ r ^ 3 := by
            rw [show r ^ 3 = r * r ^ 2 by ring]; exact Nat.mul_le_mul_right (r ^ 2) hr73
          have h73_1 : 73 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr73
          have hexp_lhs : (15 * r ^ 4 + 105 * r ^ 3 + 45 * r ^ 2) +
              3 * (3 * r ^ 2 + 4 * r + 3) ^ 2 =
              42 * r ^ 4 + 177 * r ^ 3 + 147 * r ^ 2 + 72 * r + 27 := by ring
          rw [hexp_lhs]
          have hlow : 177 * r ^ 3 + 147 * r ^ 2 + 72 * r + 27 ≤ 3 * r ^ 4 := by
            have ha : 147 * r ^ 2 + 72 * r + 27 ≤ 3 * r ^ 3 := by
              have hb : 72 * r + 27 ≤ 2 * r ^ 2 := by omega
              omega
            omega
          omega
        have hM_split : 45 * M * r ^ 2 =
            45 * ((t_r + 2) * r + t_r + 1) * r ^ 2 + 45 * ((g + 1) * t_r ^ 2) * r ^ 2 := by
          dsimp only [M]; ring
        rw [hM_split]
        exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hlin_part hg_term_lt) hpoly_gap
      have hM_lt : M < r ^ 2 := by
        have hmul : (45 * r ^ 2) * M < (45 * r ^ 2) * r ^ 2 := by
          calc (45 * r ^ 2) * M = 45 * M * r ^ 2 := by ring
            _ < 45 * r ^ 4 := h45M
            _ = (45 * r ^ 2) * r ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact hno_below hM_lt

/-- **Public Theorem 1 (L2 — 100% Unconditional Pure-`ℕ` `r² ∣ h` Annihilation)**:
If `P.α = 1`, `P.m.factorization q₀ = 1`, `P.p ∣ q₀^2 + q₀ + 1`, `q₀ < P.p`, and `r` is an odd
prime with `r^2 + r + 1 = t_r * q₀` and `r^2 ∣ (P.p + 1) / 2`, then
`r ≤ 71 ∧ q₀ ≤ 5113 ∧ P.p ≤ 26147883`. -/
theorem alpha_one_e1_prime_sq_dvd_half_succ_le_71
    {n q₀ r t_r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) (hq_lt_p : q₀ < P.p)
    (hr_pr : r.Prime) (hr_odd : Odd r) (hr_phi3 : r ^ 2 + r + 1 = t_r * q₀)
    (hr2_h : r ^ 2 ∣ (P.p + 1) / 2) :
    r ≤ 71 ∧ q₀ ≤ 5113 ∧ P.p ≤ 26147883 := by
  obtain ⟨_, _, _, _, _, hpg, hg1, hg_odd, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set h : ℕ := (P.p + 1) / 2
  set w : ℕ := h / r ^ 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := by
    have hq_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _
    exact odd_of_dvd_odd_g39 hodd hq_dvd_n
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hh_odd : Odd h := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hh_eq : h = w * r ^ 2 := (Nat.div_mul_cancel hr2_h).symm
  have hw_odd : Odd w := odd_of_dvd_odd_g39 hh_odd ⟨r ^ 2, hh_eq⟩
  have hw1 : 1 ≤ w := by rcases hw_odd with ⟨u, hu⟩; omega
  have hg_lt_q₀ : g < q₀ := by
    have hp_ge : q₀ + 2 ≤ P.p := by
      have := Nat.odd_iff.mp hq₀_odd
      have := P.hp4
      omega
    have hmul : g * (q₀ + 2) < q₀ * (q₀ + 2) := by
      calc g * (q₀ + 2) ≤ g * P.p := Nat.mul_le_mul_left g hp_ge
        _ = P.p * g := mul_comm g P.p
        _ = q₀ ^ 2 + q₀ + 1 := hpg
        _ < q₀ * (q₀ + 2) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2gh : 2 * g * w * r ^ 2 = q₀ ^ 2 + q₀ + 1 + g := by
    calc 2 * g * w * r ^ 2 = g * (2 * (w * r ^ 2)) := by ring
      _ = g * (2 * h) := by rw [← hh_eq]
      _ = g * (P.p + 1) := by rw [h2h]
      _ = P.p * g + g := by ring
      _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg]
  have hr71 : r ≤ 71 :=
    r_sq_dvd_h_bound_core_g39 hr_odd hr3 hg_odd hg1 hw_odd hw1 hg_lt_q₀ h2gh hr_phi3
  have htr1 : 1 ≤ t_r := by
    rcases Nat.eq_zero_or_pos t_r with h0 | hpos
    · rw [h0, zero_mul] at hr_phi3; omega
    · exact hpos
  have hq5113 : q₀ ≤ 5113 := by
    have h1 : q₀ ≤ r ^ 2 + r + 1 := by
      rw [hr_phi3]
      simpa only [one_mul] using Nat.mul_le_mul_right q₀ htr1
    nlinarith
  have hp26 : P.p ≤ 26147883 := by
    have h1 : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
      rw [← hpg]
      simpa only [mul_one] using Nat.mul_le_mul_left P.p hg1
    nlinarith
  exact ⟨hr71, hq5113, hp26⟩

/-! ### Block 2 — L3: Exact `r ∣ g` and `r ∣ h` Diophantine Bounds -/

/-- **L3(a)**: If `r ∣ g`, `r^2 + r + 1 = t_r * q₀`, and `t_r ∣ t`, then
`P.p ^ 17 < 2 ^ 5 * 3 ^ 20 * n ^ 4`. -/
private theorem e1_prime_dvd_g_bound {g p q₀ t n r t_r : ℕ}
    (hg1 : 1 ≤ g) (ht1 : 1 ≤ t) (hn1 : 1 ≤ n)
    (hr3 : 3 ≤ r) (htr1 : 1 ≤ t_r)
    (hgp : g * p = q₀ ^ 2 + q₀ + 1)
    (hH1 : g * p ^ 2 * q₀ ^ 2 * t < 2 * n)
    (hH2 : 2 * g * p < 3 * q₀ ^ 2)
    (hr_g : r ∣ g) (hr_phi3 : r ^ 2 + r + 1 = t_r * q₀) (htr_t : t_r ∣ t) :
    p ^ 17 < 2 ^ 5 * 3 ^ 20 * n ^ 4 := by
  have hr_dvd_tr : r ∣ t_r ^ 2 + t_r + 1 := by
    have hr_q : r ∣ q₀ ^ 2 + q₀ + 1 := dvd_trans hr_g ⟨p, hgp.symm⟩
    have hr_mul : r ∣ t_r ^ 2 * (q₀ ^ 2 + q₀ + 1) := dvd_mul_of_dvd_right hr_q (t_r ^ 2)
    have hid : t_r ^ 2 * (q₀ ^ 2 + q₀ + 1) =
        r * (r ^ 3 + 2 * r ^ 2 + (t_r + 3) * r + (t_r + 2)) + (t_r ^ 2 + t_r + 1) := by
      have h1 : t_r ^ 2 * (q₀ ^ 2 + q₀ + 1) = (t_r * q₀) ^ 2 + t_r * (t_r * q₀) + t_r ^ 2 := by ring
      rw [h1, ← hr_phi3]; ring
    rw [hid] at hr_mul
    exact (Nat.dvd_add_right (dvd_mul_right r _)).mp hr_mul
  have hr_le_3tr2 : r ≤ 3 * t_r ^ 2 := by
    have h1 : r ≤ t_r ^ 2 + t_r + 1 := Nat.le_of_dvd (by omega) hr_dvd_tr
    have h2 : t_r ^ 2 + t_r + 1 ≤ 3 * t_r ^ 2 := by nlinarith
    exact le_trans h1 h2
  have hr_le_g : r ≤ g := Nat.le_of_dvd hg1 hr_g
  have htr_le_t : t_r ≤ t := Nat.le_of_dvd ht1 htr_t
  have h2qtr : 2 * t_r * q₀ < 3 * r ^ 2 := by
    rw [show 2 * t_r * q₀ = 2 * (t_r * q₀) by ring, ← hr_phi3]
    exact two_mul_quad_lt_three_sq_g39 hr3
  have hq10 : 2 ^ 10 * q₀ ^ 10 < 3 ^ 17 * g ^ 13 * t ^ 4 := by
    have hpow10 : 2 ^ 10 * t_r ^ 10 * q₀ ^ 10 < 3 ^ 10 * r ^ 20 := by
      have h := Nat.pow_lt_pow_left h2qtr (by decide : 10 ≠ 0)
      have hlhs : (2 * t_r * q₀) ^ 10 = 2 ^ 10 * t_r ^ 10 * q₀ ^ 10 := by ring
      have hrhs : (3 * r ^ 2) ^ 10 = 3 ^ 10 * r ^ 20 := by ring
      rwa [hlhs, hrhs] at h
    have hr20 : r ^ 20 ≤ 3 ^ 7 * g ^ 13 * t_r ^ 14 := by
      calc r ^ 20 = r ^ 13 * r ^ 7 := by ring
        _ ≤ g ^ 13 * (3 * t_r ^ 2) ^ 7 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_le_g 13) (Nat.pow_le_pow_left hr_le_3tr2 7)
        _ = 3 ^ 7 * g ^ 13 * t_r ^ 14 := by ring
    have hmul : t_r ^ 10 * (2 ^ 10 * q₀ ^ 10) < t_r ^ 10 * (3 ^ 17 * g ^ 13 * t ^ 4) := by
      calc t_r ^ 10 * (2 ^ 10 * q₀ ^ 10) = 2 ^ 10 * t_r ^ 10 * q₀ ^ 10 := by ring
        _ < 3 ^ 10 * r ^ 20 := hpow10
        _ ≤ 3 ^ 10 * (3 ^ 7 * g ^ 13 * t_r ^ 14) := Nat.mul_le_mul_left _ hr20
        _ = t_r ^ 10 * (3 ^ 17 * g ^ 13 * t_r ^ 4) := by ring
        _ ≤ t_r ^ 10 * (3 ^ 17 * g ^ 13 * t ^ 4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htr_le_t 4))
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hH1_4 : g ^ 4 * p ^ 8 * q₀ ^ 8 * t ^ 4 < 2 ^ 4 * n ^ 4 := by
    have h := Nat.pow_lt_pow_left hH1 (by decide : 4 ≠ 0)
    have hlhs : (g * p ^ 2 * q₀ ^ 2 * t) ^ 4 = g ^ 4 * p ^ 8 * q₀ ^ 8 * t ^ 4 := by ring
    have hrhs : (2 * n) ^ 4 = 2 ^ 4 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  have hH2_9 : 2 ^ 9 * g ^ 9 * p ^ 9 < 3 ^ 9 * q₀ ^ 18 := by
    have h := Nat.pow_lt_pow_left hH2 (by decide : 9 ≠ 0)
    have hlhs : (2 * g * p) ^ 9 = 2 ^ 9 * g ^ 9 * p ^ 9 := by ring
    have hrhs : (3 * q₀ ^ 2) ^ 9 = 3 ^ 9 * q₀ ^ 18 := by ring
    rwa [hlhs, hrhs] at h
  have h215 : 2 ^ 15 * p ^ 17 < 3 ^ 26 * n ^ 4 := by
    have hmul : (2 ^ 4 * g ^ 13 * q₀ ^ 18 * t ^ 4) * (2 ^ 15 * p ^ 17) <
        (2 ^ 4 * g ^ 13 * q₀ ^ 18 * t ^ 4) * (3 ^ 26 * n ^ 4) := by
      calc (2 ^ 4 * g ^ 13 * q₀ ^ 18 * t ^ 4) * (2 ^ 15 * p ^ 17)
            = (g ^ 4 * p ^ 8 * q₀ ^ 8 * t ^ 4) * (2 ^ 9 * g ^ 9 * p ^ 9) * (2 ^ 10 * q₀ ^ 10) := by
              ring
        _ < (2 ^ 4 * n ^ 4) * (3 ^ 9 * q₀ ^ 18) * (3 ^ 17 * g ^ 13 * t ^ 4) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hH1_4 hH2_9) hq10
        _ = (2 ^ 4 * g ^ 13 * q₀ ^ 18 * t ^ 4) * (3 ^ 26 * n ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hconst : 3 ^ 6 < 2 ^ 20 := by decide
  have hmul2 : 2 ^ 15 * p ^ 17 < 2 ^ 15 * (2 ^ 5 * 3 ^ 20 * n ^ 4) := by
    calc 2 ^ 15 * p ^ 17 < 3 ^ 26 * n ^ 4 := h215
      _ = 3 ^ 6 * (3 ^ 20 * n ^ 4) := by ring
      _ < 2 ^ 20 * (3 ^ 20 * n ^ 4) := Nat.mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 2 ^ 15 * (2 ^ 5 * 3 ^ 20 * n ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul2

/-- **L3(b)**: If `r ∣ h` and `r^2 + r + 1 = t_r * q₀` (with `2 * g * h = q₀^2 + q₀ + 1 + g`),
then `r ≤ 4 * g * t_r ^ 2 ∧ q₀ < 6 * g * r * t_r`. -/
private theorem e1_prime_dvd_h_linear_bound {g h q₀ r t_r : ℕ}
    (hg1 : 1 ≤ g) (hr3 : 3 ≤ r) (htr1 : 1 ≤ t_r)
    (h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g)
    (hr_phi3 : r ^ 2 + r + 1 = t_r * q₀) (hr_h : r ∣ h) :
    r ≤ 4 * g * t_r ^ 2 ∧ q₀ < 6 * g * r * t_r := by
  have hr_dvd : r ∣ t_r ^ 2 * (g + 1) + t_r + 1 := by
    have hmul : r ∣ 2 * g * t_r ^ 2 * h := dvd_mul_of_dvd_right hr_h _
    have hid : 2 * g * t_r ^ 2 * h =
        r * (r ^ 3 + 2 * r ^ 2 + (t_r + 3) * r + (t_r + 2)) +
          (t_r ^ 2 * (g + 1) + t_r + 1) := by
      have h1 : 2 * g * t_r ^ 2 * h = t_r ^ 2 * (2 * g * h) := by ring
      rw [h1, h2gh]
      have h2 : t_r ^ 2 * (q₀ ^ 2 + q₀ + 1 + g) =
          (t_r * q₀) ^ 2 + t_r * (t_r * q₀) + t_r ^ 2 * (g + 1) := by ring
      rw [h2, ← hr_phi3]; ring
    rw [hid] at hmul
    exact (Nat.dvd_add_right (dvd_mul_right r _)).mp hmul
  have hr_le : r ≤ 4 * g * t_r ^ 2 := by
    have h1 : r ≤ t_r ^ 2 * (g + 1) + t_r + 1 := Nat.le_of_dvd (by omega) hr_dvd
    have h2 : t_r ^ 2 * (g + 1) + t_r + 1 ≤ 4 * g * t_r ^ 2 := by nlinarith
    exact le_trans h1 h2
  have hq_lt : q₀ < 6 * g * r * t_r := by
    have hmul : (2 * t_r) * q₀ < (2 * t_r) * (6 * g * r * t_r) := by
      calc (2 * t_r) * q₀ = 2 * (t_r * q₀) := by ring
        _ = 2 * (r ^ 2 + r + 1) := by rw [hr_phi3]
        _ < 3 * r ^ 2 := two_mul_quad_lt_three_sq_g39 hr3
        _ = 3 * r * r := by ring
        _ ≤ 3 * r * (4 * g * t_r ^ 2) := Nat.mul_le_mul_left (3 * r) hr_le
        _ = (2 * t_r) * (6 * g * r * t_r) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hr_le, hq_lt⟩

/-- **L3(c)**: If `r ∣ h` and `r^2 + r + 1 = t_r * q₀^2` (with `2 * g * h = q₀^2 + q₀ + 1 + g`),
then `r < 9 * g^2 * t_r^2 ∧ 2 * q₀^2 < 27 * g^2 * r * t_r`, proved with ZERO `ℕ`-subtraction via
`U^2 + V^2 = (t_r * q₀)^2 + 2 * U * V`. -/
private theorem e1_prime_dvd_h_sq_bound {g h q₀ r t_r : ℕ}
    (hg1 : 1 ≤ g) (hr3 : 3 ≤ r) (htr1 : 1 ≤ t_r)
    (h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g)
    (hr_phi3 : r ^ 2 + r + 1 = t_r * q₀ ^ 2) (hr_h : r ∣ h) :
    r < 9 * g ^ 2 * t_r ^ 2 ∧ 2 * q₀ ^ 2 < 27 * g ^ 2 * r * t_r := by
  set U : ℕ := 2 * g * t_r * h
  set V : ℕ := r ^ 2 + r + 1 + t_r * (g + 1)
  set W : ℕ := t_r * (g + 1) + 1
  have hU_eq : U = V + t_r * q₀ := by
    dsimp only [U, V]
    have h1 : 2 * g * t_r * h = t_r * (2 * g * h) := by ring
    rw [h1, h2gh]
    have h2 : t_r * (q₀ ^ 2 + q₀ + 1 + g) = t_r * q₀ ^ 2 + t_r * (g + 1) + t_r * q₀ := by ring
    rw [h2, ← hr_phi3]
  have hsq_id : U ^ 2 + V ^ 2 = (t_r * q₀) ^ 2 + 2 * U * V := by
    rw [hU_eq]; ring
  have htq_sq : (t_r * q₀) ^ 2 = r * (t_r * (r + 1)) + t_r := by
    calc (t_r * q₀) ^ 2 = t_r * (t_r * q₀ ^ 2) := by ring
      _ = t_r * (r ^ 2 + r + 1) := by rw [← hr_phi3]
      _ = r * (t_r * (r + 1)) + t_r := by ring
  have hW_ge : 2 * t_r + 1 ≤ W := by dsimp only [W]; nlinarith
  have htr_lt_W2 : t_r < W ^ 2 := by nlinarith
  set D : ℕ := W ^ 2 - t_r
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hW2_eq : W ^ 2 = t_r + D := by dsimp only [D]; omega
  have hV_sq : V ^ 2 = r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W) + t_r + D := by
    have hV_split : V = r * (r + 1) + W := by dsimp only [V, W]; ring
    rw [hV_split]
    calc (r * (r + 1) + W) ^ 2 = r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W) + W ^ 2 := by ring
      _ = r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W) + (t_r + D) := by rw [hW2_eq]
      _ = r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W) + t_r + D := by ring
  have hcancel : (U ^ 2 + r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W)) + D =
      r * (t_r * (r + 1)) + 2 * U * V := by
    have h1 := hsq_id
    rw [hV_sq, htq_sq] at h1
    omega
  have hr_U : r ∣ U := dvd_mul_of_dvd_right hr_h _
  have hr_dvd_D : r ∣ D := by
    have hr_rhs : r ∣ r * (t_r * (r + 1)) + 2 * U * V :=
      dvd_add (dvd_mul_right r _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_U 2) V)
    rw [← hcancel] at hr_rhs
    have hr_lhs1 : r ∣ U ^ 2 + r * ((r + 1) ^ 2 * r + 2 * (r + 1) * W) :=
      dvd_add (dvd_pow hr_U (by decide : 2 ≠ 0)) (dvd_mul_right r _)
    exact (Nat.dvd_add_right hr_lhs1).mp hr_rhs
  have hW_le : W ≤ 3 * g * t_r := by dsimp only [W]; nlinarith
  have hr_lt : r < 9 * g ^ 2 * t_r ^ 2 := by
    have hr_le_D : r ≤ D := Nat.le_of_dvd hD_pos hr_dvd_D
    have hD_lt_W2 : D < W ^ 2 := by omega
    have hW2_le : W ^ 2 ≤ 9 * g ^ 2 * t_r ^ 2 := by
      have h := Nat.pow_le_pow_left hW_le 2
      have hrhs : (3 * g * t_r) ^ 2 = 9 * g ^ 2 * t_r ^ 2 := by ring
      rwa [hrhs] at h
    exact lt_of_le_of_lt hr_le_D (lt_of_lt_of_le hD_lt_W2 hW2_le)
  have h2q2_lt : 2 * q₀ ^ 2 < 27 * g ^ 2 * r * t_r := by
    have hmul : t_r * (2 * q₀ ^ 2) < t_r * (27 * g ^ 2 * r * t_r) := by
      calc t_r * (2 * q₀ ^ 2) = 2 * (t_r * q₀ ^ 2) := by ring
        _ = 2 * (r ^ 2 + r + 1) := by rw [hr_phi3]
        _ < 3 * r ^ 2 := two_mul_quad_lt_three_sq_g39 hr3
        _ = 3 * r * r := by ring
        _ < 3 * r * (9 * g ^ 2 * t_r ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hr_lt (by omega)
        _ = t_r * (27 * g ^ 2 * r * t_r) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hr_lt, h2q2_lt⟩

/-! ### Block 3 — L4 & L5: Radical Preimage Lemmas and Branches A2/B1, A3, B4, & B3 -/

/-- **L4(i)**: If at least one preimage prime `r ∈ (P.m / q₀).primeFactors` has `2 ≤ a_r` and
`q₀ ∣ σ 1 (r ^ (2 * a_r))`, then `8 * (radical n) ^ 8 < 27 * P.p ^ 3 * n ^ 4`. -/
private theorem e1_single_ge2_rad8_bound_g39 {n q₀ r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1)
    (hr_m' : r ∈ (P.m / q₀).primeFactors)
    (ha2 : 2 ≤ (P.m / q₀).factorization r)
    (hq_dvd_σr : q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀).factorization r))) :
    8 * (radical n) ^ 8 < 27 * P.p ^ 3 * n ^ 4 := by
  obtain ⟨hm_eq, hm'_pos, hcop_qm', _, _, hpg, hg1, _, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  set a_r : ℕ := m'.factorization r
  have hm_pos : 0 < P.m := m_pos_g39 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
  have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr_m'
  have hr_ne : r ≠ q₀ := fun heq ↦
    (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ hr_dvd_m')
  have hr_m : r ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_pr, hm_eq.symm ▸ dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
  have hr_odd : Odd r := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_m) (by decide)) _)
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have hfac_eq : P.m.factorization r = a_r := by
    conv_lhs => rw [hm_eq]
    rw [Nat.factorization_mul hq₀_pr.ne_zero hm'_pos.ne', add_apply]
    have hq0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
    rw [hq0, zero_add]
  have hr_rad_le : r ^ (a_r - 1) * radical P.m ≤ P.m := by
    have hK := div_radical_eq_prod_sub_one_g39 hm_pos
    obtain ⟨hdvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hle_K : r ^ (a_r - 1) ≤ P.m / radical P.m := by
      rw [hK]
      have hsub : ({r} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hr_m
      calc r ^ (a_r - 1) = ∏ s ∈ ({r} : Finset ℕ), s ^ (P.m.factorization s - 1) := by
            rw [Finset.prod_singleton, hfac_eq]
        _ ≤ ∏ s ∈ P.m.primeFactors, s ^ (P.m.factorization s - 1) :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun s hs _ ↦
              one_le_pow₀ (Nat.prime_of_mem_primeFactors hs).one_le
    calc r ^ (a_r - 1) * radical P.m ≤ (P.m / radical P.m) * radical P.m :=
          Nat.mul_le_mul_right _ hle_K
      _ = P.m := Nat.div_mul_cancel hdvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn_eq : n = P.p * P.m ^ 2 := n_eq_alpha_one_g39 P hα1
  have hr2a_rad4 : r ^ (2 * a_r) * (radical n) ^ 4 ≤ P.p ^ 2 * n ^ 2 := by
    have hpow_le : r ^ (2 * a_r) ≤ r ^ (4 * (a_r - 1)) :=
      Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hstep : r ^ (a_r - 1) * radical n ≤ P.p * P.m := by
      rw [hrad_n]
      calc r ^ (a_r - 1) * (P.p * radical P.m) = P.p * (r ^ (a_r - 1) * radical P.m) := by ring
        _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hr_rad_le
    calc r ^ (2 * a_r) * (radical n) ^ 4
          ≤ r ^ (4 * (a_r - 1)) * (radical n) ^ 4 := Nat.mul_le_mul_right _ hpow_le
      _ = (r ^ (a_r - 1) * radical n) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm (a_r - 1) 4]
      _ ≤ (P.p * P.m) ^ 4 := Nat.pow_le_pow_left hstep 4
      _ = P.p ^ 2 * (P.p * P.m ^ 2) ^ 2 := by ring
      _ = P.p ^ 2 * n ^ 2 := by rw [← hn_eq]
  have h2q_lt_3r : 2 * q₀ < 3 * r ^ (2 * a_r) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (sigma_pp_pos_g39 hr_pr _) hq_dvd_σr))
      (two_mul_sigma_lt_three_mul_g39 hr_pr hr3 (2 * a_r))
  have h2q_rad4 : 2 * q₀ * (radical n) ^ 4 < 3 * P.p ^ 2 * n ^ 2 := by
    calc 2 * q₀ * (radical n) ^ 4
          < (3 * r ^ (2 * a_r)) * (radical n) ^ 4 :=
            Nat.mul_lt_mul_of_pos_right h2q_lt_3r (pow_pos (radical_pos_g39 n) 4)
      _ = 3 * (r ^ (2 * a_r) * (radical n) ^ 4) := by ring
      _ ≤ 3 * (P.p ^ 2 * n ^ 2) := Nat.mul_le_mul_left 3 hr2a_rad4
      _ = 3 * P.p ^ 2 * n ^ 2 := by ring
  have h4q2_rad8 : 4 * q₀ ^ 2 * (radical n) ^ 8 < 9 * P.p ^ 4 * n ^ 4 := by
    have h := Nat.pow_lt_pow_left h2q_rad4 (by decide : 2 ≠ 0)
    have hlhs : (2 * q₀ * (radical n) ^ 4) ^ 2 = 4 * q₀ ^ 2 * (radical n) ^ 8 := by ring
    have hrhs : (3 * P.p ^ 2 * n ^ 2) ^ 2 = 9 * P.p ^ 4 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  have h2p_lt : 2 * P.p < 3 * q₀ ^ 2 := by
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
      rw [← hpg]; simpa only [mul_one] using Nat.mul_le_mul_left P.p hg1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_quad_lt_three_sq_g39 hq₀3)
  have hmul : (P.p * q₀ ^ 2) * (8 * (radical n) ^ 8) < (P.p * q₀ ^ 2) * (27 * P.p ^ 3 * n ^ 4) := by
    calc (P.p * q₀ ^ 2) * (8 * (radical n) ^ 8)
          = (2 * P.p) * (4 * q₀ ^ 2 * (radical n) ^ 8) := by ring
      _ < (3 * q₀ ^ 2) * (9 * P.p ^ 4 * n ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h2p_lt h4q2_rad8
      _ = (P.p * q₀ ^ 2) * (27 * P.p ^ 3 * n ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- **L4(ii)**: If every preimage prime `r ∈ S` has `2 ≤ a_r`, then
`(radical n) ^ 4 < 3 * P.p * n ^ 2` and `(radical n) ^ 52 < 3 ^ 21 * n ^ 30` (`15/26`). -/
private theorem e1_all_ge2_rad52_bound_g39 {n q₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1)
    (hall_ge2 : ∀ r ∈ (P.m / q₀).primeFactors,
      q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀).factorization r)) → 2 ≤ (P.m / q₀).factorization r) :
    (radical n) ^ 4 < 3 * P.p * n ^ 2 ∧ (radical n) ^ 52 < 3 ^ 21 * n ^ 30 := by
  obtain ⟨hm_eq, hm'_pos, hcop_qm', _, _, hpg, hg1, _, _, _, hσm'_eq, _, _, hσm'_lt, _, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  set M_hit : ℕ := ∏ r ∈ S, r ^ m'.factorization r
  set M_other : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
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
    coprime_prod_prime_pow_g39 S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    sigma_dvd_lt_two_sq_g39 (M := m') (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hq2_dvd_hit : q₀ ^ 2 ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_g39 _ _
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
    exact (hcop_q_other.pow_left 2).dvd_of_dvd_mul_left
      (hsplit_σ ▸ ⟨σ 1 (m' ^ 2) / q₀ ^ 2, by rw [mul_comm, ← hσm'_eq]⟩)
  have hq2_lt_2hit2 : q₀ ^ 2 < 2 * M_hit ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_pos hM_hit_pos 2).ne'⟩) hq2_dvd_hit) hσhit_lt
  have hrad_hit_sq : (radical M_hit) ^ 2 ≤ M_hit := by
    have hpf_hit : M_hit.primeFactors ⊆ S := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS, hqr⟩ := prime_dvd_finset_prod_g39 S _ hr_pr (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hqS)
      exact ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)) ▸ hqS
    have hrad_le_prod : radical M_hit ≤ ∏ r ∈ S, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_hit fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hr)).one_le
    calc (radical M_hit) ^ 2 ≤ (∏ r ∈ S, r) ^ 2 := Nat.pow_le_pow_left hrad_le_prod 2
      _ = ∏ r ∈ S, r ^ 2 := (Finset.prod_pow S 2 _).symm
      _ ≤ ∏ r ∈ S, r ^ m'.factorization r := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
          exact Nat.pow_le_pow_right hr_pr.pos (hall_ge2 r (hS_sub hr) (Finset.mem_filter.mp hr).2)
  have hrad_m_le : M_hit * (radical P.m) ^ 2 ≤ P.m ^ 2 := by
    have hrad_m : radical P.m ≤ q₀ * M_other * radical M_hit := by
      calc radical P.m ≤ radical q₀ * radical m' := by
            rw [hm_eq]; exact radical_mul_le hq₀_pr.ne_zero hm'_pos.ne'
        _ ≤ q₀ * (radical M_other * radical M_hit) :=
            Nat.mul_le_mul (radical_le_self_g39 hq₀_pr.pos)
              (by rw [hm'_split]; exact radical_mul_le hM_other_pos.ne' hM_hit_pos.ne')
        _ ≤ q₀ * (M_other * radical M_hit) :=
            Nat.mul_le_mul_left q₀ (Nat.mul_le_mul_right _ (radical_le_self_g39 hM_other_pos))
        _ = q₀ * M_other * radical M_hit := by ring
    calc M_hit * (radical P.m) ^ 2
          ≤ M_hit * (q₀ * M_other * radical M_hit) ^ 2 :=
            Nat.mul_le_mul_left M_hit (Nat.pow_le_pow_left hrad_m 2)
      _ = q₀ ^ 2 * M_other ^ 2 * M_hit * (radical M_hit) ^ 2 := by ring
      _ ≤ q₀ ^ 2 * M_other ^ 2 * M_hit * M_hit := Nat.mul_le_mul_left _ hrad_hit_sq
      _ = (q₀ * (M_other * M_hit)) ^ 2 := by ring
      _ = P.m ^ 2 := by rw [← hm'_split, ← hm_eq]
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn_eq : n = P.p * P.m ^ 2 := n_eq_alpha_one_g39 P hα1
  have hq2_rad4 : q₀ ^ 2 * (radical n) ^ 4 < 2 * P.p ^ 2 * n ^ 2 := by
    have hsq : M_hit ^ 2 * (radical P.m) ^ 4 ≤ P.m ^ 4 := by
      have h := Nat.pow_le_pow_left hrad_m_le 2
      simpa only [mul_pow, ← pow_mul] using h
    calc q₀ ^ 2 * (radical n) ^ 4 = q₀ ^ 2 * P.p ^ 4 * (radical P.m) ^ 4 := by rw [hrad_n]; ring
      _ < (2 * M_hit ^ 2) * P.p ^ 4 * (radical P.m) ^ 4 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hq2_lt_2hit2 (pow_pos P.hp_prime.pos 4))
            (pow_pos (radical_pos_g39 P.m) 4)
      _ = 2 * P.p ^ 4 * (M_hit ^ 2 * (radical P.m) ^ 4) := by ring
      _ ≤ 2 * P.p ^ 4 * P.m ^ 4 := Nat.mul_le_mul_left _ hsq
      _ = 2 * P.p ^ 2 * (P.p * P.m ^ 2) ^ 2 := by ring
      _ = 2 * P.p ^ 2 * n ^ 2 := by rw [← hn_eq]
  have h2p_lt : 2 * P.p < 3 * q₀ ^ 2 := by
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
      rw [← hpg]; simpa only [mul_one] using Nat.mul_le_mul_left P.p hg1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_quad_lt_three_sq_g39 hq₀3)
  have hrad4 : (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
    have hmul : (2 * P.p * q₀ ^ 2) * (radical n) ^ 4 < (2 * P.p * q₀ ^ 2) * (3 * P.p * n ^ 2) := by
      calc (2 * P.p * q₀ ^ 2) * (radical n) ^ 4
            = (2 * P.p) * (q₀ ^ 2 * (radical n) ^ 4) := by ring
        _ < (3 * q₀ ^ 2) * (2 * P.p ^ 2 * n ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2p_lt hq2_rad4
        _ = (2 * P.p * q₀ ^ 2) * (3 * P.p * n ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hp13 : P.p ^ 13 < 6561 * n ^ 4 :=
    (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
      hodd hperf P hα1 hq₀_m he1 hp_dvd).1
  have hrad52 : (radical n) ^ 52 < 3 ^ 21 * n ^ 30 := by
    have hpow13 : (radical n) ^ 52 < 3 ^ 13 * P.p ^ 13 * n ^ 26 := by
      have h := Nat.pow_lt_pow_left hrad4 (by decide : 13 ≠ 0)
      have hlhs : ((radical n) ^ 4) ^ 13 = (radical n) ^ 52 := by ring
      have hrhs : (3 * P.p * n ^ 2) ^ 13 = 3 ^ 13 * P.p ^ 13 * n ^ 26 := by ring
      rwa [hlhs, hrhs] at h
    calc (radical n) ^ 52 < 3 ^ 13 * P.p ^ 13 * n ^ 26 := hpow13
      _ < 3 ^ 13 * (6561 * n ^ 4) * n ^ 26 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp13 (by positivity))
            (pow_pos hperf.2 26)
      _ = 3 ^ 21 * n ^ 30 := by ring
  exact ⟨hrad4, hrad52⟩

/-- **Unified Branches A2 & B1**: If `q₀ < P.p` and some prime `r ∈ (P.m / q₀).primeFactors`
has `a_r = 1` and `q₀ ^ 2 ∣ r ^ 2 + r + 1`, then `4 * P.p ^ 4 < 243 * n`. -/
private theorem e1_prime_sq_hit_four_p4_bound_g39 {n q₀ r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) (hq_lt_p : q₀ < P.p)
    (hr_m' : r ∈ (P.m / q₀).primeFactors) (har1 : (P.m / q₀).factorization r = 1)
    (hq2_dvd : q₀ ^ 2 ∣ r ^ 2 + r + 1) :
    4 * P.p ^ 4 < 243 * n := by
  obtain ⟨hm_eq, hm'_pos, hcop_qm', _, _, hpg, hg1, _, _, _, hσm'_eq, ht3, _, _, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  set h : ℕ := (P.p + 1) / 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
  have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr_m'
  have hr_ne : r ≠ q₀ := fun heq ↦
    (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ hr_dvd_m')
  have hr_odd : Odd r := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _
    exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide : 2 ≠ 0)) _)
  have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm'2_eq : m' ^ 2 = g * t * h := by
    have hmul : 2 * m' ^ 2 = 2 * (g * t * h) := by
      calc 2 * m' ^ 2 = g * t * (P.p + 1) := h2m'2
        _ = g * t * (2 * h) := by rw [← h2h]
        _ = 2 * (g * t * h) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul
  have hq_lt_r : q₀ < r := by
    have hle : q₀ ^ 2 ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by omega) hq2_dvd
    by_contra hge
    have hr_lt_q : r < q₀ := lt_of_le_of_ne (Nat.le_of_not_lt hge) hr_ne
    have hsq : r ^ 2 + r + 1 < q₀ ^ 2 := by nlinarith
    omega
  have hg_lt_q : g < q₀ := by
    have hp_ge : q₀ + 2 ≤ P.p := by
      have := Nat.odd_iff.mp hq₀_odd; have := P.hp4; omega
    have hmul : g * (q₀ + 2) < q₀ * (q₀ + 2) := by
      calc g * (q₀ + 2) ≤ g * P.p := Nat.mul_le_mul_left g hp_ge
        _ = P.p * g := mul_comm g P.p
        _ = q₀ ^ 2 + q₀ + 1 := hpg
        _ < q₀ * (q₀ + 2) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g := by
    calc 2 * g * h = g * (2 * h) := by ring
      _ = g * (P.p + 1) := by rw [h2h]
      _ = P.p * g + g := by ring
      _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg]
  have hr_ndvd_g : ¬ (r ∣ g) := fun hd ↦ not_lt_of_ge (Nat.le_of_dvd hg1 hd) (lt_trans hg_lt_q hq_lt_r)
  have hr2_ndvd_h : ¬ (r ^ 2 ∣ h) := fun hd ↦ by
    have hle : r ^ 2 ≤ h := Nat.le_of_dvd (by omega) hd
    have h1 : 2 * r ^ 2 ≤ 2 * g * h := by
      calc 2 * r ^ 2 ≤ 2 * h := Nat.mul_le_mul_left 2 hle
        _ ≤ g * (2 * h) := Nat.le_mul_of_pos_left _ hg1
        _ = 2 * g * h := by ring
    have h2 : 2 * g * h < 2 * r ^ 2 := by rw [h2gh]; nlinarith
    omega
  have hr2_dvd_gth : r ^ 2 ∣ g * t * h := hm'2_eq ▸ pow_dvd_pow_of_dvd hr_dvd_m' 2
  have hH1 : g * P.p ^ 2 * q₀ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpg]
    have hp_lt : P.p < P.p + 1 := Nat.lt_succ_self _
    have hpos_lhs : 0 < q₀ ^ 2 * (P.p * g) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hg1)) (by omega)
    calc g * P.p ^ 2 * q₀ ^ 2 * t = (q₀ ^ 2 * (P.p * g) * t) * P.p := by ring
      _ < (q₀ ^ 2 * (P.p * g) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left hp_lt hpos_lhs
      _ = q₀ ^ 2 * (P.p * g) * t * (P.p + 1) := by ring
  have hH2 : 2 * g * P.p < 3 * q₀ ^ 2 := by
    rw [show 2 * g * P.p = 2 * (P.p * g) by ring, hpg]
    exact two_mul_quad_lt_three_sq_g39 hq₀3
  have h2q2_lt : 2 * q₀ ^ 2 < 27 * g ^ 2 * t := by
    by_cases hr_h : r ∣ h
    · set t_r : ℕ := (r ^ 2 + r + 1) / q₀ ^ 2
      have hphi : r ^ 2 + r + 1 = t_r * q₀ ^ 2 := (Nat.div_mul_cancel hq2_dvd).symm
      have htr1 : 1 ≤ t_r := by
        rcases Nat.eq_zero_or_pos t_r with h0 | hpos
        · rw [h0, zero_mul] at hphi; omega
        · exact hpos
      have hr_t : r ∣ t := by
        have hcop_g : Nat.Coprime (r ^ 2) g := (hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_g).pow_left 2
        have hr2_th : r ^ 2 ∣ t * h := hcop_g.dvd_of_dvd_mul_left (by rwa [mul_assoc] at hr2_dvd_gth)
        obtain ⟨u, hu⟩ := hr_h
        have hru : ¬ (r ∣ u) := fun hd ↦ hr2_ndvd_h (by rw [sq, hu]; exact mul_dvd_mul_left r hd)
        have hr_tu : r ∣ t * u := (Nat.mul_dvd_mul_iff_left hr_pr.pos).mp (by
          calc r * r = r ^ 2 := by ring
            _ ∣ t * h := hr2_th
            _ = r * (t * u) := by rw [hu]; ring)
        exact (hr_pr.coprime_iff_not_dvd.mpr hru).dvd_of_dvd_mul_right hr_tu
      have htr_t : t_r ∣ t := by
        have hσ_dvd : r ^ 2 + r + 1 ∣ σ 1 (m' ^ 2) := by
          rw [sigma_sq_eq_prod_components_g39 hm'_pos]
          have hterm : σ 1 (r ^ (2 * m'.factorization r)) = r ^ 2 + r + 1 := by
            rw [har1, mul_one]; exact sigma_prime_pow_two_eq_g39 hr_pr
          rw [← hterm]
          exact Finset.dvd_prod_of_mem _ hr_m'
        rw [hphi, hσm'_eq] at hσ_dvd
        exact (Nat.mul_dvd_mul_iff_right (pow_pos hq₀_pr.pos 2)).mp hσ_dvd
      have hcop_r_tr : Nat.Coprime r t_r :=
        (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
          have hr1 : r ∣ r ^ 2 + r + 1 := hphi.symm ▸ dvd_mul_of_dvd_left hd (q₀ ^ 2)
          have h1 : r ∣ 1 := (Nat.dvd_add_right (by exact ⟨r + 1, by ring⟩ : r ∣ r ^ 2 + r)).mp
            (by simpa only [add_assoc] using hr1)
          exact hr_pr.not_dvd_one h1)
      have hrtr_le : r * t_r ≤ t :=
        Nat.le_of_dvd (by omega) (hcop_r_tr.mul_dvd_of_dvd_of_dvd hr_t htr_t)
      have hL3c := (e1_prime_dvd_h_sq_bound hg1 hr3 htr1 h2gh hphi hr_h).2
      calc 2 * q₀ ^ 2 < 27 * g ^ 2 * r * t_r := hL3c
        _ = 27 * g ^ 2 * (r * t_r) := by ring
        _ ≤ 27 * g ^ 2 * t := Nat.mul_le_mul_left _ hrtr_le
    · have hcop_gh : Nat.Coprime (r ^ 2) (g * h) :=
        ((hr_pr.coprime_iff_not_dvd.mpr hr_ndvd_g).mul_right
          (hr_pr.coprime_iff_not_dvd.mpr hr_h)).pow_left 2
      have hr2_t : r ^ 2 ∣ t := hcop_gh.dvd_of_dvd_mul_left (by
        rw [show g * t * h = g * h * t by ring] at hr2_dvd_gth; exact hr2_dvd_gth)
      have hr2_le : r ^ 2 ≤ t := Nat.le_of_dvd (by omega) hr2_t
      have hq2_le : q₀ ^ 2 ≤ r ^ 2 + r + 1 := Nat.le_of_dvd (by omega) hq2_dvd
      have h2q2_3r2 : 2 * q₀ ^ 2 < 3 * r ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq2_le) (two_mul_quad_lt_three_sq_g39 hr3)
      have hg2 : 1 ≤ g ^ 2 := Nat.one_le_pow 2 g hg1
      calc 2 * q₀ ^ 2 < 3 * r ^ 2 := h2q2_3r2
        _ ≤ 3 * t := Nat.mul_le_mul_left 3 hr2_le
        _ ≤ 27 * g ^ 2 * t := by nlinarith
  have helim := e1_master_elim_gt (C₁ := 2) (C₂ := 27) (A := 2) (B := 1) (D := 2)
    hg1 P.hp_prime.pos hq₀_pr.pos hH1 hH2 (by simpa only [pow_one] using h2q2_lt) (by decide)
  have hsq : (4 * P.p ^ 4) ^ 2 < (243 * n) ^ 2 := by
    calc (4 * P.p ^ 4) ^ 2 = 2 ^ 2 * 2 ^ 2 * P.p ^ (6 * 1 + 2) := by ring
      _ < 27 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
      _ = (243 * n) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq

/-- **Branch A3**: `q₀ ∣ t`, `∀ r ∈ S, a_r = 1`, `∀ r ∈ S, ¬ q₀^2 ∣ r^2 + r + 1`, giving
`P.p ^ 31 < 26147884 ^ 31 * n ^ 8`. -/
private theorem e1_branch_A3_bound_g39 {n q₀ r₁ r₂ r₃ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) (hq_lt_p : q₀ < P.p)
    (hq_dvd_t : q₀ ∣ σ 1 ((P.m / q₀) ^ 2) / q₀ ^ 2)
    (hr1_m' : r₁ ∈ (P.m / q₀).primeFactors) (hr2_m' : r₂ ∈ (P.m / q₀).primeFactors)
    (hr3_m' : r₃ ∈ (P.m / q₀).primeFactors)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (ha1 : (P.m / q₀).factorization r₁ = 1) (ha2 : (P.m / q₀).factorization r₂ = 1)
    (ha3 : (P.m / q₀).factorization r₃ = 1)
    (hd1 : q₀ ∣ r₁ ^ 2 + r₁ + 1) (hd2 : q₀ ∣ r₂ ^ 2 + r₂ + 1) (hd3 : q₀ ∣ r₃ ^ 2 + r₃ + 1) :
    P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := by
  obtain ⟨hm_eq, hm'_pos, hcop_qm', _, _, hpg, hg1, _, _, _, hσm'_eq, ht3, _, _, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  set h : ℕ := (P.p + 1) / 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm'2_eq : m' ^ 2 = g * t * h :=
    Nat.mul_left_cancel (by decide : 0 < 2) (by rw [h2m'2, ← h2h]; ring)
  have hH1 : g * P.p ^ 2 * q₀ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpg]
    have hpos_lhs : 0 < q₀ ^ 2 * (P.p * g) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hg1)) (by omega)
    calc g * P.p ^ 2 * q₀ ^ 2 * t = (q₀ ^ 2 * (P.p * g) * t) * P.p := by ring
      _ < (q₀ ^ 2 * (P.p * g) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_lhs
      _ = q₀ ^ 2 * (P.p * g) * t * (P.p + 1) := by ring
  have hH2 : 2 * g * P.p < 3 * q₀ ^ 2 := by
    rw [show 2 * g * P.p = 2 * (P.p * g) by ring, hpg]
    exact two_mul_quad_lt_three_sq_g39 hq₀3
  have hr1_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr1_m'
  have hr2_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr2_m'
  have hr3_pr : r₃.Prime := Nat.prime_of_mem_primeFactors hr3_m'
  have mk_odd : ∀ r ∈ m'.primeFactors, Odd r ∧ 3 ≤ r ∧ r ≠ q₀ := fun r hr ↦ by
    have hpr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hod : Odd r := odd_of_dvd_odd_g39 hodd (by
      conv_rhs => rw [P.hn_eq]
      have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
      exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide : 2 ≠ 0)) _)
    have h3 : 3 ≤ r := by have := hpr.two_le; have := Nat.odd_iff.mp hod; omega
    have hne : r ≠ q₀ := fun heq ↦
      (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ Nat.dvd_of_mem_primeFactors hr)
    exact ⟨hod, h3, hne⟩
  obtain ⟨hr1_od, hr1_3, hr1_neq⟩ := mk_odd r₁ hr1_m'
  obtain ⟨hr2_od, hr2_3, hr2_neq⟩ := mk_odd r₂ hr2_m'
  obtain ⟨hr3_od, hr3_3, hr3_neq⟩ := mk_odd r₃ hr3_m'
  set t₁ : ℕ := (r₁ ^ 2 + r₁ + 1) / q₀
  set t₂ : ℕ := (r₂ ^ 2 + r₂ + 1) / q₀
  set t₃ : ℕ := (r₃ ^ 2 + r₃ + 1) / q₀
  have hphi1 : r₁ ^ 2 + r₁ + 1 = t₁ * q₀ := (Nat.div_mul_cancel hd1).symm
  have hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀ := (Nat.div_mul_cancel hd2).symm
  have hphi3 : r₃ ^ 2 + r₃ + 1 = t₃ * q₀ := (Nat.div_mul_cancel hd3).symm
  have ht1_1 : 1 ≤ t₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi1; omega
  have ht2_1 : 1 ≤ t₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi2; omega
  have ht3_1 : 1 ≤ t₃ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi3; omega
  have hprod_dvd_t : t₁ * t₂ * t₃ ∣ t := by
    have hsub : ({r₁, r₂, r₃} : Finset ℕ) ⊆ m'.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hdvd_σ : (∏ r ∈ ({r₁, r₂, r₃} : Finset ℕ), σ 1 (r ^ (2 * m'.factorization r))) ∣
        σ 1 (m' ^ 2) := by
      rw [sigma_sq_eq_prod_components_g39 hm'_pos]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hne1 : r₁ ∉ ({r₂, r₃} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hne2 : r₂ ∉ ({r₃} : Finset ℕ) := by simp only [Finset.mem_singleton]; exact h23
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_singleton] at hdvd_σ
    simp only [ha1, ha2, ha3, mul_one] at hdvd_σ
    rw [sigma_prime_pow_two_eq_g39 hr1_pr, sigma_prime_pow_two_eq_g39 hr2_pr,
      sigma_prime_pow_two_eq_g39 hr3_pr, hphi1, hphi2, hphi3, hσm'_eq] at hdvd_σ
    have hq_prod : (q₀ * (t₁ * t₂ * t₃)) * q₀ ^ 2 ∣ t * q₀ ^ 2 := by
      have : t₁ * q₀ * (t₂ * q₀ * (t₃ * q₀)) = (q₀ * (t₁ * t₂ * t₃)) * q₀ ^ 2 := by ring
      rwa [← this]
    exact dvd_trans (dvd_mul_left _ q₀) ((Nat.mul_dvd_mul_iff_right (pow_pos hq₀_pr.pos 2)).mp hq_prod)
  have hup17 : ∀ A : ℕ, 1 ≤ A → A ^ 2 ≤ 26147884 ^ 31 → P.p ^ 17 < A * n ^ 4 →
      P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun A hA1 hAle h17 ↦
    lt_of_lt_of_le (pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 2)
      h17 hA1 hperf.2 (by decide) (by decide) (by decide))
      (Nat.mul_le_mul_right (n ^ 8) hAle)
  have hL3a_const : (2 ^ 5 * 3 ^ 20) ^ 2 ≤ 26147884 ^ 31 := by
    have h1 : 2 ^ 5 * 3 ^ 20 ≤ 26147884 ^ 11 := by
      calc 2 ^ 5 * 3 ^ 20 = 32 * (3 ^ 2) ^ 10 := by ring
        _ ≤ 26147884 * 26147884 ^ 10 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) 10)
        _ = 26147884 ^ 11 := by ring
    calc (2 ^ 5 * 3 ^ 20) ^ 2 ≤ (26147884 ^ 11) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 26147884 ^ 22 := by ring
      _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)
  have hL2_to_31 : P.p ≤ 26147883 → P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun hle ↦ by
    have h1 : P.p ^ 31 < 26147884 ^ 31 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (pow_pos hperf.2 8))
  -- Check L3a (`r_i ∣ g`) and L2 (`r_i ^ 2 ∣ h`) escape hatches for `r₁, r₂, r₃`.
  by_cases hg_or : r₁ ∣ g ∨ r₂ ∣ g ∨ r₃ ∣ g
  · rcases hg_or with h1 | h2 | h3
    · exact hup17 _ (by norm_num) hL3a_const (e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr1_3 ht1_1
        (by rw [mul_comm, hpg]) hH1 hH2 h1 hphi1 (dvd_trans (dvd_trans (dvd_mul_right t₁ t₂) (dvd_mul_right _ t₃)) hprod_dvd_t))
    · exact hup17 _ (by norm_num) hL3a_const (e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr2_3 ht2_1
        (by rw [mul_comm, hpg]) hH1 hH2 h2 hphi2 (dvd_trans (dvd_trans (dvd_mul_left t₂ t₁) (dvd_mul_right _ t₃)) hprod_dvd_t))
    · exact hup17 _ (by norm_num) hL3a_const (e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr3_3 ht3_1
        (by rw [mul_comm, hpg]) hH1 hH2 h3 hphi3 (dvd_trans (dvd_mul_left t₃ _) hprod_dvd_t))
  · push Not at hg_or
    obtain ⟨h1g, h2g, h3g⟩ := hg_or
    by_cases hh_or : r₁ ^ 2 ∣ h ∨ r₂ ^ 2 ∣ h ∨ r₃ ^ 2 ∣ h
    · rcases hh_or with h1 | h2 | h3
      · exact hL2_to_31 (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
          hp_dvd hq_lt_p hr1_pr hr1_od hphi1 h1).2.2
      · exact hL2_to_31 (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
          hp_dvd hq_lt_p hr2_pr hr2_od hphi2 h2).2.2
      · exact hL2_to_31 (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
          hp_dvd hq_lt_p hr3_pr hr3_od hphi3 h3).2.2
    · push Not at hh_or
      obtain ⟨h1h, h2h', h3h⟩ := hh_or
      have dvd_t_of : ∀ r ∈ m'.primeFactors, r.Prime → ¬ (r ∣ g) → ¬ (r ^ 2 ∣ h) → r ∣ t :=
        fun r hrm' hrpr hng hnh2 ↦ by
          have hr2 : r ^ 2 ∣ g * (t * h) := by
            rw [← mul_assoc, ← hm'2_eq]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hrm') 2
          have hr2_th : r ^ 2 ∣ t * h := ((hrpr.coprime_iff_not_dvd.mpr hng).pow_left 2).dvd_of_dvd_mul_left hr2
          by_contra hnt
          exact hnh2 (((hrpr.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_left hr2_th)
      have hr1_t : r₁ ∣ t := dvd_t_of r₁ hr1_m' hr1_pr h1g h1h
      have hr2_t : r₂ ∣ t := dvd_t_of r₂ hr2_m' hr2_pr h2g h2h'
      have hr3_t : r₃ ∣ t := dvd_t_of r₃ hr3_m' hr3_pr h3g h3h
      have hcop12 : Nat.Coprime r₁ r₂ := (Nat.coprime_primes hr1_pr hr2_pr).mpr h12
      have hcop13 : Nat.Coprime r₁ r₃ := (Nat.coprime_primes hr1_pr hr3_pr).mpr h13
      have hcop23 : Nat.Coprime r₂ r₃ := (Nat.coprime_primes hr2_pr hr3_pr).mpr h23
      have hcop_q123 : Nat.Coprime q₀ (r₁ * r₂ * r₃) :=
        (((Nat.coprime_primes hq₀_pr hr1_pr).mpr hr1_neq.symm).mul_right
          ((Nat.coprime_primes hq₀_pr hr2_pr).mpr hr2_neq.symm)).mul_right
          ((Nat.coprime_primes hq₀_pr hr3_pr).mpr hr3_neq.symm)
      have hr123_t : r₁ * r₂ * r₃ ∣ t :=
        (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hr1_t hr2_t) hr3_t
      have hqr123_le : q₀ * r₁ * r₂ * r₃ ≤ t := by
        have hd : q₀ * (r₁ * r₂ * r₃) ∣ t := hcop_q123.mul_dvd_of_dvd_of_dvd hq_dvd_t hr123_t
        have hle := Nat.le_of_dvd (by omega) hd
        linarith
      have h2q1 : 2 * q₀ < 3 * r₁ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi1]; exact Nat.le_mul_of_pos_left q₀ ht1_1))
          (two_mul_quad_lt_three_sq_g39 hr1_3)
      have h2q2 : 2 * q₀ < 3 * r₂ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi2]; exact Nat.le_mul_of_pos_left q₀ ht2_1))
          (two_mul_quad_lt_three_sq_g39 hr2_3)
      have h2q3 : 2 * q₀ < 3 * r₃ ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi3]; exact Nat.le_mul_of_pos_left q₀ ht3_1))
          (two_mul_quad_lt_three_sq_g39 hr3_3)
      have h8q5 : 8 * q₀ ^ 5 < 27 * t ^ 2 := by
        have hprod3 : 8 * q₀ ^ 3 < 27 * (r₁ * r₂ * r₃) ^ 2 := by
          calc 8 * q₀ ^ 3 = (2 * q₀) * (2 * q₀) * (2 * q₀) := by ring
            _ < (3 * r₁ ^ 2) * (3 * r₂ ^ 2) * (3 * r₃ ^ 2) :=
                Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h2q1 h2q2) h2q3
            _ = 27 * (r₁ * r₂ * r₃) ^ 2 := by ring
        calc 8 * q₀ ^ 5 = q₀ ^ 2 * (8 * q₀ ^ 3) := by ring
          _ < q₀ ^ 2 * (27 * (r₁ * r₂ * r₃) ^ 2) :=
              Nat.mul_lt_mul_of_pos_left hprod3 (pow_pos hq₀_pr.pos 2)
          _ = 27 * (q₀ * r₁ * r₂ * r₃) ^ 2 := by ring
          _ ≤ 27 * t ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hqr123_le 2)
      have helim := e1_master_elim_gt (C₁ := 8) (C₂ := 27) (A := 0) (B := 2) (D := 5)
        hg1 P.hp_prime.pos hq₀_pr.pos hH1 hH2 (by simpa only [pow_zero, mul_one] using h8q5) (by decide)
      have hp17 : P.p ^ 17 < 3 ^ 15 * n ^ 4 := by
        have h1 : 2 ^ 11 * P.p ^ 17 < 3 ^ 15 * n ^ 4 := by
          calc 2 ^ 11 * P.p ^ 17 = 8 ^ 2 * 2 ^ 5 * P.p ^ (6 * 2 + 5) := by ring
            _ < 27 ^ 2 * 3 ^ (2 * 2 + 5) * n ^ (2 * 2) := helim
            _ = 3 ^ 15 * n ^ 4 := by ring
        exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h1
      have hA3_const : (3 ^ 15) ^ 2 ≤ 26147884 ^ 31 := by
        calc (3 ^ 15) ^ 2 = 3 ^ 30 := by ring
          _ ≤ 26147884 ^ 30 := Nat.pow_le_pow_left (by decide) 30
          _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)
      exact hup17 (3 ^ 15) (by norm_num) hA3_const hp17

/-- **Branch B4**: If `q₀ < P.p` and `r₂ ∈ (P.m / q₀).primeFactors` has `a₂ = 1`,
`r₂^2 + r₂ + 1 = t₂ * q₀`, and `t₂ ∣ t`, then `P.p ^ 7 < 26147884 ^ 7 * n ^ 2`. -/
private theorem e1_branch_B4_bound_g39 {n q₀ r₂ t₂ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) (hq_lt_p : q₀ < P.p)
    (hr2_m' : r₂ ∈ (P.m / q₀).primeFactors)
    (hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀) (ht2_t : t₂ ∣ σ 1 ((P.m / q₀) ^ 2) / q₀ ^ 2) :
    P.p ^ 7 < 26147884 ^ 7 * n ^ 2 := by
  obtain ⟨hm_eq, _, _, _, _, hpg, hg1, _, _, _, _, ht3, _, _, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  set h : ℕ := (P.p + 1) / 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr2_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr2_m'
  have hr2_od : Odd r₂ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    have hr_m : r₂ ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr2_m') _
    exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide : 2 ≠ 0)) _)
  have hr2_3 : 3 ≤ r₂ := by have := hr2_pr.two_le; have := Nat.odd_iff.mp hr2_od; omega
  have ht2_1 : 1 ≤ t₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi2; omega
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm'2_eq : m' ^ 2 = g * t * h :=
    Nat.mul_left_cancel (by decide : 0 < 2) (by rw [h2m'2, ← h2h]; ring)
  have h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g := by
    calc 2 * g * h = g * (2 * h) := by ring
      _ = g * (P.p + 1) := by rw [h2h]
      _ = P.p * g + g := by ring
      _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg]
  have hH1 : g * P.p ^ 2 * q₀ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpg]
    have hpos_lhs : 0 < q₀ ^ 2 * (P.p * g) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hg1)) (by omega)
    calc g * P.p ^ 2 * q₀ ^ 2 * t = (q₀ ^ 2 * (P.p * g) * t) * P.p := by ring
      _ < (q₀ ^ 2 * (P.p * g) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_lhs
      _ = q₀ ^ 2 * (P.p * g) * t * (P.p + 1) := by ring
  have hH2 : 2 * g * P.p < 3 * q₀ ^ 2 := by
    rw [show 2 * g * P.p = 2 * (P.p * g) by ring, hpg]
    exact two_mul_quad_lt_three_sq_g39 hq₀3
  by_cases hr2_g : r₂ ∣ g
  · have hp17 := e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr2_3 ht2_1
      (by rw [mul_comm, hpg]) hH1 hH2 hr2_g hphi2 ht2_t
    have hp7 := pow_target_of_pow_lt_g39 (a := 7) (b := 2) (m := 1)
      hp17 (by norm_num) hperf.2 (by decide) (by decide) (by decide)
    have hconst : (2 ^ 5 * 3 ^ 20) ^ 1 ≤ 26147884 ^ 7 := by
      calc (2 ^ 5 * 3 ^ 20) ^ 1 = 32 * (3 ^ 5) ^ 4 := by ring
        _ ≤ 26147884 * 26147884 ^ 4 :=
            Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) 4)
        _ = 26147884 ^ 5 := by ring
        _ ≤ 26147884 ^ 7 := Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le hp7 (Nat.mul_le_mul_right (n ^ 2) hconst)
  · by_cases hr2_h2 : r₂ ^ 2 ∣ h
    · have hp26 := (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
        hp_dvd hq_lt_p hr2_pr hr2_od hphi2 hr2_h2).2.2
      exact lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : P.p < 26147884) (by decide))
        (Nat.le_mul_of_pos_right _ (pow_pos hperf.2 2))
    · have hr2_sq_th : r₂ ^ 2 ∣ t * h := by
        have hr2 : r₂ ^ 2 ∣ g * (t * h) := by
          rw [← mul_assoc, ← hm'2_eq]
          exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr2_m') 2
        exact ((hr2_pr.coprime_iff_not_dvd.mpr hr2_g).pow_left 2).dvd_of_dvd_mul_left hr2
      have hcop_r2_t2 : Nat.Coprime r₂ t₂ :=
        hr2_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
          have hr1 : r₂ ∣ r₂ ^ 2 + r₂ + 1 := hphi2.symm ▸ dvd_mul_of_dvd_left hd q₀
          exact hr2_pr.not_dvd_one ((Nat.dvd_add_right
            (⟨r₂ + 1, by ring⟩ : r₂ ∣ r₂ ^ 2 + r₂)).mp (by simpa only [add_assoc] using hr1))
      have hq_lt : q₀ < 6 * g * t := by
        by_cases hr2_h : r₂ ∣ h
        · have hr2_t : r₂ ∣ t := by
            by_contra hnt
            exact hr2_h2 (((hr2_pr.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_left hr2_sq_th)
          have hr2t2_le : r₂ * t₂ ≤ t :=
            Nat.le_of_dvd (by omega) (hcop_r2_t2.mul_dvd_of_dvd_of_dvd hr2_t ht2_t)
          calc q₀ < 6 * g * r₂ * t₂ := (e1_prime_dvd_h_linear_bound hg1 hr2_3 ht2_1 h2gh hphi2 hr2_h).2
            _ = 6 * g * (r₂ * t₂) := by ring
            _ ≤ 6 * g * t := Nat.mul_le_mul_left _ hr2t2_le
        · have hr2_sq_t : r₂ ^ 2 ∣ t :=
            ((hr2_pr.coprime_iff_not_dvd.mpr hr2_h).pow_left 2).dvd_of_dvd_mul_right hr2_sq_th
          have hr2_le : r₂ ^ 2 ≤ t := Nat.le_of_dvd (by omega) hr2_sq_t
          have h2q : 2 * q₀ < 3 * r₂ ^ 2 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi2]; exact Nat.le_mul_of_pos_left q₀ ht2_1))
              (two_mul_quad_lt_three_sq_g39 hr2_3)
          calc q₀ < 3 * r₂ ^ 2 := by omega
            _ ≤ 3 * t := Nat.mul_le_mul_left 3 hr2_le
            _ ≤ 6 * g * t := by nlinarith
      have helim := e1_master_elim_gt (C₁ := 1) (C₂ := 6) (A := 1) (B := 1) (D := 1)
        hg1 P.hp_prime.pos hq₀_pr.pos hH1 hH2 (by simpa only [one_mul, pow_one] using hq_lt) (by decide)
      have hp7 : P.p ^ 7 < 486 * n ^ 2 := by
        have h2 : 2 * P.p ^ 7 < 2 * (486 * n ^ 2) := by
          calc 2 * P.p ^ 7 = 1 ^ 2 * 2 ^ 1 * P.p ^ (6 * 1 + 1) := by ring
            _ < 6 ^ 2 * 3 ^ (2 * 1 + 1) * n ^ (2 * 1) := helim
            _ = 2 * (486 * n ^ 2) := by ring
        omega
      exact lt_of_lt_of_le hp7 (Nat.mul_le_mul_right (n ^ 2) (by
        calc 486 ≤ 26147884 ^ 1 := by decide
          _ ≤ 26147884 ^ 7 := Nat.pow_le_pow_right (by decide) (by decide)))

/-- **Branch B3.2 (ordered `v_t = (2, 1)`)**: `r₁ ^ 2 ∣ t`, `r₂ ∣ t`, `r₂ ∣ h` ⇒
`P.p ^ 31 < 26147884 ^ 31 * n ^ 8` (covers B3.2a `6/25`, B3.2b1 `8/31` with
`2^21 * P.p^31 < 3^29 * n^8`, B3.2b2 `1/4`, and B3.2c `1/4`). -/
private theorem e1_branch_B3_v21_bound_g39 {g p q₀ t n h r₁ r₂ t₁ t₂ : ℕ}
    (hg1 : 1 ≤ g) (hp1 : 1 ≤ p) (hq₀1 : 1 ≤ q₀) (ht1 : 1 ≤ t) (hn1 : 1 ≤ n)
    (hr1_pr : r₁.Prime) (hr2_pr : r₂.Prime) (hr1_3 : 3 ≤ r₁) (hr2_3 : 3 ≤ r₂) (hr_ne : r₁ ≠ r₂)
    (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g)
    (hH1 : g * p ^ 2 * q₀ ^ 2 * t < 2 * n) (hH2 : 2 * g * p < 3 * q₀ ^ 2)
    (hphi1 : r₁ ^ 2 + r₁ + 1 = t₁ * q₀) (hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀)
    (hr1_sq_t : r₁ ^ 2 ∣ t) (hr2_t : r₂ ∣ t) (hr2_h : r₂ ∣ h) (ht12_t : t₁ * t₂ ∣ t) :
    p ^ 31 < 26147884 ^ 31 * n ^ 8 := by
  have h2qt1 : 2 * q₀ * t₁ < 3 * r₁ ^ 2 := by
    rw [show 2 * q₀ * t₁ = 2 * (t₁ * q₀) by ring, ← hphi1]; exact two_mul_quad_lt_three_sq_g39 hr1_3
  have h2qt2 : 2 * q₀ * t₂ < 3 * r₂ ^ 2 := by
    rw [show 2 * q₀ * t₂ = 2 * (t₂ * q₀) by ring, ← hphi2]; exact two_mul_quad_lt_three_sq_g39 hr2_3
  have hL3b2 : q₀ < 6 * g * r₂ * t₂ :=
    (e1_prime_dvd_h_linear_bound hg1 hr2_3 ht2_1 h2gh hphi2 hr2_h).2
  have hcop_r1_t1 : Nat.Coprime r₁ t₁ := hr1_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hr1 : r₁ ∣ r₁ ^ 2 + r₁ + 1 := hphi1.symm ▸ dvd_mul_of_dvd_left hd q₀
    exact hr1_pr.not_dvd_one ((Nat.dvd_add_right
      (⟨r₁ + 1, by ring⟩ : r₁ ∣ r₁ ^ 2 + r₁)).mp (by simpa only [add_assoc] using hr1))
  have hcop_r2_t2 : Nat.Coprime r₂ t₂ := hr2_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hr2 : r₂ ∣ r₂ ^ 2 + r₂ + 1 := hphi2.symm ▸ dvd_mul_of_dvd_left hd q₀
    exact hr2_pr.not_dvd_one ((Nat.dvd_add_right
      (⟨r₂ + 1, by ring⟩ : r₂ ∣ r₂ ^ 2 + r₂)).mp (by simpa only [add_assoc] using hr2))
  have hp4_to_31 : p ^ 4 < 243 * n → p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun hp4 ↦ by
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 8)
      (by simpa only [pow_one] using hp4 : p ^ 4 < 243 * n ^ 1) (by decide) hn1 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      calc 243 ^ 8 ≤ 26147884 ^ 8 := Nat.pow_le_pow_left (by decide) 8
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
  by_cases hr2_t1 : r₂ ∣ t₁
  · -- **B3.2a (`r₂ ∣ t₁`)**: `8 * q₀ ^ 7 < 2187 * g ^ 2 * t ^ 3` ⇒ `2^13 * p^25 < 3^27 * n^6`.
    have hr2_le_t1 : r₂ ≤ t₁ := Nat.le_of_dvd ht1_1 hr2_t1
    have hr12_r2_le : r₁ ^ 2 * r₂ ≤ t :=
      Nat.le_of_dvd ht1 (((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow_left 2
        |>.mul_dvd_of_dvd_of_dvd hr1_sq_t hr2_t)
    have h8q7 : 8 * q₀ ^ 7 < 2187 * g ^ 2 * t ^ 3 := by
      have h1 : q₀ ^ 2 < 36 * g ^ 2 * r₂ ^ 2 * t₂ ^ 2 := by
        have h := Nat.pow_lt_pow_left hL3b2 (by decide : 2 ≠ 0)
        have hrhs : (6 * g * r₂ * t₂) ^ 2 = 36 * g ^ 2 * r₂ ^ 2 * t₂ ^ 2 := by ring
        rwa [hrhs] at h
      have h2 : 8 * q₀ ^ 3 * t₁ ^ 3 < 27 * r₁ ^ 6 := by
        have h := Nat.pow_lt_pow_left h2qt1 (by decide : 3 ≠ 0)
        have hlhs : (2 * q₀ * t₁) ^ 3 = 8 * q₀ ^ 3 * t₁ ^ 3 := by ring
        have hrhs : (3 * r₁ ^ 2) ^ 3 = 27 * r₁ ^ 6 := by ring
        rwa [hlhs, hrhs] at h
      have h3 : 4 * q₀ ^ 2 * t₂ ^ 2 < 9 * r₂ ^ 4 := by
        have h := Nat.pow_lt_pow_left h2qt2 (by decide : 2 ≠ 0)
        have hlhs : (2 * q₀ * t₂) ^ 2 = 4 * q₀ ^ 2 * t₂ ^ 2 := by ring
        have hrhs : (3 * r₂ ^ 2) ^ 2 = 9 * r₂ ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have h4 : r₁ ^ 6 * r₂ ^ 6 ≤ t ^ 3 * t₁ ^ 3 := by
        calc r₁ ^ 6 * r₂ ^ 6 = (r₁ ^ 2 * r₂) ^ 3 * r₂ ^ 3 := by ring
          _ ≤ t ^ 3 * t₁ ^ 3 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hr12_r2_le 3) (Nat.pow_le_pow_left hr2_le_t1 3)
      have hmul : (4 * r₁ ^ 6 * r₂ ^ 6 * t₁ ^ 3 * t₂ ^ 2) * (8 * q₀ ^ 7) <
          (4 * r₁ ^ 6 * r₂ ^ 6 * t₁ ^ 3 * t₂ ^ 2) * (2187 * g ^ 2 * t ^ 3) := by
        calc (4 * r₁ ^ 6 * r₂ ^ 6 * t₁ ^ 3 * t₂ ^ 2) * (8 * q₀ ^ 7)
              = q₀ ^ 2 * (8 * q₀ ^ 3 * t₁ ^ 3) * (4 * q₀ ^ 2 * t₂ ^ 2) * (r₁ ^ 6 * r₂ ^ 6) := by ring
          _ < (36 * g ^ 2 * r₂ ^ 2 * t₂ ^ 2) * (27 * r₁ ^ 6) * (9 * r₂ ^ 4) * (r₁ ^ 6 * r₂ ^ 6) :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) (by positivity)
          _ = (4 * r₁ ^ 6 * r₂ ^ 6 * t₂ ^ 2) * (2187 * g ^ 2) * (r₁ ^ 6 * r₂ ^ 6) := by ring
          _ ≤ (4 * r₁ ^ 6 * r₂ ^ 6 * t₂ ^ 2) * (2187 * g ^ 2) * (t ^ 3 * t₁ ^ 3) :=
              Nat.mul_le_mul_left _ h4
          _ = (4 * r₁ ^ 6 * r₂ ^ 6 * t₁ ^ 3 * t₂ ^ 2) * (2187 * g ^ 2 * t ^ 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have helim := e1_master_elim_gt (C₁ := 8) (C₂ := 2187) (A := 2) (B := 3) (D := 7)
      hg1 hp1 hq₀1 hH1 hH2 h8q7 (by decide)
    have hp25 : p ^ 25 < 3 ^ 27 * n ^ 6 := by
      have h1 : 2 ^ 13 * p ^ 25 < 3 ^ 27 * n ^ 6 := by
        calc 2 ^ 13 * p ^ 25 = 8 ^ 2 * 2 ^ 7 * p ^ (6 * 3 + 7) := by ring
          _ < 2187 ^ 2 * 3 ^ (2 * 3 + 7) * n ^ (2 * 3) := helim
          _ = 3 ^ 27 * n ^ 6 := by ring
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h1
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 2)
      hp25 (by norm_num) hn1 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      calc (3 ^ 27) ^ 2 = (3 ^ 2) ^ 27 := by ring
        _ ≤ 26147884 ^ 27 := Nat.pow_le_pow_left (by decide) 27
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
  · by_cases hr1_t2 : r₁ ∣ t₂
    · by_cases hr1_sq_t2 : r₁ ^ 2 ∣ t₂
      · -- **B3.2b2 (`¬ r₂ ∣ t₁ ∧ r₁ ^ 2 ∣ t₂`)**: `4 * q₀ ^ 2 < 9 * t` ⇒ `8 * p ^ 4 < 81 * n`.
        have hr1_sq_le : r₁ ^ 2 ≤ t₂ := Nat.le_of_dvd ht2_1 hr1_sq_t2
        have hcop_r2_t12 : Nat.Coprime r₂ (t₁ * t₂) :=
          (hr2_pr.coprime_iff_not_dvd.mpr hr2_t1).mul_right hcop_r2_t2
        have hr2t12_le : r₂ * t₁ * t₂ ≤ t := by
          have hle := Nat.le_of_dvd ht1 (hcop_r2_t12.mul_dvd_of_dvd_of_dvd hr2_t ht12_t)
          linarith
        have h4q2 : 4 * q₀ ^ 2 < 9 * t := by
          have h1 : 8 * q₀ ^ 3 * t₁ ^ 3 < 27 * r₁ ^ 6 := by
            have h := Nat.pow_lt_pow_left h2qt1 (by decide : 3 ≠ 0)
            have hlhs : (2 * q₀ * t₁) ^ 3 = 8 * q₀ ^ 3 * t₁ ^ 3 := by ring
            have hrhs : (3 * r₁ ^ 2) ^ 3 = 27 * r₁ ^ 6 := by ring
            rwa [hlhs, hrhs] at h
          have h16q4 : 16 * q₀ ^ 4 < 81 * t ^ 2 := by
            have hmul : (r₁ ^ 6 * r₂ ^ 2 * t₂ ^ 3) * (16 * q₀ ^ 4) <
                (r₁ ^ 6 * r₂ ^ 2 * t₂ ^ 3) * (81 * t ^ 2) := by
              have ht1_5 : 1 ≤ t₁ ^ 5 := Nat.one_le_pow 5 t₁ ht1_1
              calc (r₁ ^ 6 * r₂ ^ 2 * t₂ ^ 3) * (16 * q₀ ^ 4)
                    ≤ (r₁ ^ 6 * r₂ ^ 2 * t₂ ^ 3) * (16 * q₀ ^ 4) * t₁ ^ 5 :=
                      Nat.le_mul_of_pos_right _ (by omega)
                _ = (8 * q₀ ^ 3 * t₁ ^ 3) * (2 * q₀ * t₂) * (r₂ * t₁ * t₂) ^ 2 * r₁ ^ 6 := by ring
                _ < (27 * r₁ ^ 6) * (3 * r₂ ^ 2) * (r₂ * t₁ * t₂) ^ 2 * r₁ ^ 6 :=
                    Nat.mul_lt_mul_of_pos_right
                      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h1 h2qt2) (by positivity))
                      (by positivity)
                _ = (r₁ ^ 6 * r₂ ^ 2) * 81 * (r₁ ^ 2) ^ 3 * (r₂ * t₁ * t₂) ^ 2 := by ring
                _ ≤ (r₁ ^ 6 * r₂ ^ 2) * 81 * t₂ ^ 3 * t ^ 2 :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1_sq_le 3))
                      (Nat.pow_le_pow_left hr2t12_le 2)
                _ = (r₁ ^ 6 * r₂ ^ 2 * t₂ ^ 3) * (81 * t ^ 2) := by ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
            calc (4 * q₀ ^ 2) ^ 2 = 16 * q₀ ^ 4 := by ring
              _ < 81 * t ^ 2 := h16q4
              _ = (9 * t) ^ 2 := by ring)
        have helim := e1_master_elim_gt (C₁ := 4) (C₂ := 9) (A := 0) (B := 1) (D := 2)
          hg1 hp1 hq₀1 hH1 hH2 (by simpa only [pow_zero, mul_one, pow_one] using h4q2) (by decide)
        have hp4 : 8 * p ^ 4 < 81 * n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
          calc (8 * p ^ 4) ^ 2 = 4 ^ 2 * 2 ^ 2 * p ^ (6 * 1 + 2) := by ring
            _ < 9 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
            _ = (81 * n) ^ 2 := by ring)
        exact hp4_to_31 (by omega)
      · -- **B3.2b1 (`¬ r₂ ∣ t₁ ∧ v_{r₁}(t₂) = 1`) — THE `8/31` & `39/62` RECORD CASE!**
        have hv1 : t₂.factorization r₁ = 1 := by
          have hge1 : 1 ≤ t₂.factorization r₁ :=
            (hr1_pr.dvd_iff_one_le_factorization (by omega)).mp hr1_t2
          have hlt2 : ¬ (2 ≤ t₂.factorization r₁) := fun hge2 ↦
            hr1_sq_t2 ((hr1_pr.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
          omega
        have hdvd_t : r₁ * r₂ * t₁ * t₂ ∣ t := by
          rw [← Nat.factorization_le_iff_dvd (by positivity) (by omega)]
          intro ℓ
          rw [Nat.factorization_mul (by positivity) (by omega),
            Nat.factorization_mul (by positivity) (by omega),
            Nat.factorization_mul (by positivity) (by omega)]
          simp only [add_apply]
          by_cases h1 : ℓ = r₁
          · rw [h1]
            have hfa1 : r₁.factorization r₁ = 1 := hr1_pr.factorization_self
            have hfa2 : r₂.factorization r₁ = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd ↦
                hr_ne ((Nat.prime_dvd_prime_iff_eq hr1_pr hr2_pr).mp hd)
            have hft1 : t₁.factorization r₁ = 0 :=
              Nat.factorization_eq_zero_of_not_dvd (hr1_pr.coprime_iff_not_dvd.mp hcop_r1_t1)
            have hft : 2 ≤ t.factorization r₁ :=
              (hr1_pr.pow_dvd_iff_le_factorization (by omega)).mp hr1_sq_t
            omega
          · by_cases h2 : ℓ = r₂
            · rw [h2]
              have hfa1 : r₁.factorization r₂ = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hd ↦
                  hr_ne ((Nat.prime_dvd_prime_iff_eq hr2_pr hr1_pr).mp hd).symm
              have hfa2 : r₂.factorization r₂ = 1 := hr2_pr.factorization_self
              have hft1 : t₁.factorization r₂ = 0 :=
                Nat.factorization_eq_zero_of_not_dvd hr2_t1
              have hft2 : t₂.factorization r₂ = 0 :=
                Nat.factorization_eq_zero_of_not_dvd (hr2_pr.coprime_iff_not_dvd.mp hcop_r2_t2)
              have hft : 1 ≤ t.factorization r₂ :=
                (hr2_pr.dvd_iff_one_le_factorization (by omega)).mp hr2_t
              omega
            · have hfa1 : r₁.factorization ℓ = 0 := by
                rw [hr1_pr.factorization]; exact Finsupp.single_eq_of_ne h1
              have hfa2 : r₂.factorization ℓ = 0 := by
                rw [hr2_pr.factorization]; exact Finsupp.single_eq_of_ne h2
              have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega)).mpr ht12_t ℓ
              rw [Nat.factorization_mul (by omega) (by omega), add_apply] at hle
              omega
        have hr1_le_t2 : r₁ ≤ t₂ := Nat.le_of_dvd ht2_1 hr1_t2
        have hprod_le_t : r₁ * r₂ * t₁ * t₂ ≤ t := Nat.le_of_dvd ht1 hdvd_t
        have h128q7 : 128 * q₀ ^ 7 < 2187 * t ^ 4 := by
          have h1 : 32 * q₀ ^ 5 * t₁ ^ 5 < 243 * r₁ ^ 10 := by
            have h := Nat.pow_lt_pow_left h2qt1 (by decide : 5 ≠ 0)
            have hlhs : (2 * q₀ * t₁) ^ 5 = 32 * q₀ ^ 5 * t₁ ^ 5 := by ring
            have hrhs : (3 * r₁ ^ 2) ^ 5 = 243 * r₁ ^ 10 := by ring
            rwa [hlhs, hrhs] at h
          have h2 : 4 * q₀ ^ 2 * t₂ ^ 2 < 9 * r₂ ^ 4 := by
            have h := Nat.pow_lt_pow_left h2qt2 (by decide : 2 ≠ 0)
            have hlhs : (2 * q₀ * t₂) ^ 2 = 4 * q₀ ^ 2 * t₂ ^ 2 := by ring
            have hrhs : (3 * r₂ ^ 2) ^ 2 = 9 * r₂ ^ 4 := by ring
            rwa [hlhs, hrhs] at h
          have hmul : (r₁ ^ 10 * r₂ ^ 4 * t₂ ^ 6) * (128 * q₀ ^ 7) <
              (r₁ ^ 10 * r₂ ^ 4 * t₂ ^ 6) * (2187 * t ^ 4) := by
            have ht1_9 : 1 ≤ t₁ ^ 9 := Nat.one_le_pow 9 t₁ ht1_1
            calc (r₁ ^ 10 * r₂ ^ 4 * t₂ ^ 6) * (128 * q₀ ^ 7)
                  ≤ (r₁ ^ 10 * r₂ ^ 4 * t₂ ^ 6) * (128 * q₀ ^ 7) * t₁ ^ 9 :=
                    Nat.le_mul_of_pos_right _ (by omega)
              _ = (32 * q₀ ^ 5 * t₁ ^ 5) * (4 * q₀ ^ 2 * t₂ ^ 2) *
                    (r₁ * r₂ * t₁ * t₂) ^ 4 * r₁ ^ 6 := by ring
              _ < (243 * r₁ ^ 10) * (9 * r₂ ^ 4) * (r₁ * r₂ * t₁ * t₂) ^ 4 * r₁ ^ 6 :=
                  Nat.mul_lt_mul_of_pos_right
                    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (by positivity))
                    (by positivity)
              _ = (r₁ ^ 10 * r₂ ^ 4) * 2187 * r₁ ^ 6 * (r₁ * r₂ * t₁ * t₂) ^ 4 := by ring
              _ ≤ (r₁ ^ 10 * r₂ ^ 4) * 2187 * t₂ ^ 6 * t ^ 4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1_le_t2 6))
                    (Nat.pow_le_pow_left hprod_le_t 4)
              _ = (r₁ ^ 10 * r₂ ^ 4 * t₂ ^ 6) * (2187 * t ^ 4) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have helim := e1_master_elim_gt (C₁ := 128) (C₂ := 2187) (A := 0) (B := 4) (D := 7)
          hg1 hp1 hq₀1 hH1 hH2 (by simpa only [pow_zero, mul_one] using h128q7) (by decide)
        have h221 : 2 ^ 21 * p ^ 31 < 3 ^ 29 * n ^ 8 := by
          calc 2 ^ 21 * p ^ 31 = 128 ^ 2 * 2 ^ 7 * p ^ (6 * 4 + 7) := by ring
            _ < 2187 ^ 2 * 3 ^ (2 * 4 + 7) * n ^ (2 * 4) := helim
            _ = 3 ^ 29 * n ^ 8 := by ring
        have hp31 : p ^ 31 < 3 ^ 29 * n ^ 8 :=
          lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h221
        exact lt_of_lt_of_le hp31 (Nat.mul_le_mul_right (n ^ 8) (by
          calc 3 ^ 29 ≤ 26147884 ^ 29 := Nat.pow_le_pow_left (by decide) 29
            _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
    · -- **B3.2c (`¬ r₂ ∣ t₁ ∧ ¬ r₁ ∣ t₂`)**: `q₀ ^ 2 < 9 * g * t` ⇒ `2 * p ^ 4 < 81 * n`.
      have hcop_r1_t12 : Nat.Coprime (r₁ ^ 2) (t₁ * t₂) :=
        (hcop_r1_t1.mul_right (hr1_pr.coprime_iff_not_dvd.mpr hr1_t2)).pow_left 2
      have hcop_r2_t12 : Nat.Coprime r₂ (t₁ * t₂) :=
        (hr2_pr.coprime_iff_not_dvd.mpr hr2_t1).mul_right hcop_r2_t2
      have hcop_r12 : Nat.Coprime (r₁ ^ 2) r₂ :=
        ((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow_left 2
      have hprod_le : r₁ ^ 2 * r₂ * t₁ * t₂ ≤ t := by
        have hd : r₁ ^ 2 * r₂ * (t₁ * t₂) ∣ t :=
          (hcop_r1_t12.mul_left hcop_r2_t12).mul_dvd_of_dvd_of_dvd
            (hcop_r12.mul_dvd_of_dvd_of_dvd hr1_sq_t hr2_t) ht12_t
        have hle := Nat.le_of_dvd ht1 hd
        linarith
      have hq2 : q₀ ^ 2 < 9 * g * t := by
        have hmul : (2 * r₁ ^ 2 * r₂ * t₁ * t₂) * q₀ ^ 2 <
            (2 * r₁ ^ 2 * r₂ * t₁ * t₂) * (9 * g * t) := by
          calc (2 * r₁ ^ 2 * r₂ * t₁ * t₂) * q₀ ^ 2
                = q₀ * (2 * q₀ * t₁) * (r₁ ^ 2 * r₂ * t₂) := by ring
            _ < (6 * g * r₂ * t₂) * (3 * r₁ ^ 2) * (r₁ ^ 2 * r₂ * t₂) :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hL3b2 h2qt1) (by positivity)
            _ = (2 * r₁ ^ 2 * r₂ * t₂) * (9 * g) * (r₁ ^ 2 * r₂ * t₂) := by ring
            _ ≤ (2 * r₁ ^ 2 * r₂ * t₂) * (9 * g) * (r₁ ^ 2 * r₂ * t₁ * t₂) := by
                have : r₁ ^ 2 * r₂ * t₂ ≤ r₁ ^ 2 * r₂ * t₁ * t₂ := by
                  calc r₁ ^ 2 * r₂ * t₂ = (r₁ ^ 2 * r₂ * t₂) * 1 := by ring
                    _ ≤ (r₁ ^ 2 * r₂ * t₂) * t₁ := Nat.mul_le_mul_left _ ht1_1
                    _ = r₁ ^ 2 * r₂ * t₁ * t₂ := by ring
                exact Nat.mul_le_mul_left _ this
            _ ≤ (2 * r₁ ^ 2 * r₂ * t₂) * (9 * g) * t := Nat.mul_le_mul_left _ hprod_le
            _ ≤ (2 * r₁ ^ 2 * r₂ * t₂) * (9 * g) * t * t₁ := Nat.le_mul_of_pos_right _ ht1_1
            _ = (2 * r₁ ^ 2 * r₂ * t₁ * t₂) * (9 * g * t) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have helim := e1_master_elim_gt (C₁ := 1) (C₂ := 9) (A := 1) (B := 1) (D := 2)
        hg1 hp1 hq₀1 hH1 hH2 (by simpa only [one_mul, pow_one] using hq2) (by decide)
      have hp4 : 2 * p ^ 4 < 81 * n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
        calc (2 * p ^ 4) ^ 2 = 1 ^ 2 * 2 ^ 2 * p ^ (6 * 1 + 2) := by ring
          _ < 9 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
          _ = (81 * n) ^ 2 := by ring)
      exact hp4_to_31 (by omega)

/-- **Branch B3.3 (`v_t = (1, 1)`)**: `r₁ ∣ t`, `r₂ ∣ t`, `r₁ ∣ h`, `r₂ ∣ h` ⇒
`P.p ^ 31 < 26147884 ^ 31 * n ^ 8` (covers B3.3a `1/4`, B3.3b `12/47` via LP `(7,1,3,9,6)`,
and B3.3c `1/4`). -/
private theorem e1_branch_B3_v11_bound_g39 {g p q₀ t n h r₁ r₂ t₁ t₂ : ℕ}
    (hg1 : 1 ≤ g) (hp1 : 1 ≤ p) (hq₀1 : 1 ≤ q₀) (ht1 : 1 ≤ t) (hn1 : 1 ≤ n)
    (hr1_pr : r₁.Prime) (hr2_pr : r₂.Prime) (hr1_3 : 3 ≤ r₁) (hr2_3 : 3 ≤ r₂) (hr_ne : r₁ ≠ r₂)
    (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g)
    (hH1 : g * p ^ 2 * q₀ ^ 2 * t < 2 * n) (hH2 : 2 * g * p < 3 * q₀ ^ 2)
    (hphi1 : r₁ ^ 2 + r₁ + 1 = t₁ * q₀) (hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀)
    (hr1_t : r₁ ∣ t) (hr2_t : r₂ ∣ t) (hr1_h : r₁ ∣ h) (hr2_h : r₂ ∣ h) (ht12_t : t₁ * t₂ ∣ t) :
    p ^ 31 < 26147884 ^ 31 * n ^ 8 := by
  have h2qt1 : 2 * q₀ * t₁ < 3 * r₁ ^ 2 := by
    rw [show 2 * q₀ * t₁ = 2 * (t₁ * q₀) by ring, ← hphi1]; exact two_mul_quad_lt_three_sq_g39 hr1_3
  have h2qt2 : 2 * q₀ * t₂ < 3 * r₂ ^ 2 := by
    rw [show 2 * q₀ * t₂ = 2 * (t₂ * q₀) by ring, ← hphi2]; exact two_mul_quad_lt_three_sq_g39 hr2_3
  have hL3b1 : q₀ < 6 * g * r₁ * t₁ :=
    (e1_prime_dvd_h_linear_bound hg1 hr1_3 ht1_1 h2gh hphi1 hr1_h).2
  have hL3b2 : q₀ < 6 * g * r₂ * t₂ :=
    (e1_prime_dvd_h_linear_bound hg1 hr2_3 ht2_1 h2gh hphi2 hr2_h).2
  have hcop_r1_t1 : Nat.Coprime r₁ t₁ := hr1_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hr1 : r₁ ∣ r₁ ^ 2 + r₁ + 1 := hphi1.symm ▸ dvd_mul_of_dvd_left hd q₀
    exact hr1_pr.not_dvd_one ((Nat.dvd_add_right
      (⟨r₁ + 1, by ring⟩ : r₁ ∣ r₁ ^ 2 + r₁)).mp (by simpa only [add_assoc] using hr1))
  have hcop_r2_t2 : Nat.Coprime r₂ t₂ := hr2_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hr2 : r₂ ∣ r₂ ^ 2 + r₂ + 1 := hphi2.symm ▸ dvd_mul_of_dvd_left hd q₀
    exact hr2_pr.not_dvd_one ((Nat.dvd_add_right
      (⟨r₂ + 1, by ring⟩ : r₂ ∣ r₂ ^ 2 + r₂)).mp (by simpa only [add_assoc] using hr2))
  have hp4_to_31 : p ^ 4 < 243 * n → p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun hp4 ↦ by
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 8)
      (by simpa only [pow_one] using hp4 : p ^ 4 < 243 * n ^ 1) (by decide) hn1 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      calc 243 ^ 8 ≤ 26147884 ^ 8 := Nat.pow_le_pow_left (by decide) 8
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
  have hLP_asym : ∀ (a₁ a₂ s₁ s₂ : ℕ), 1 ≤ s₁ → 1 ≤ s₂ → 0 < a₁ → 0 < a₂ →
      2 * q₀ * s₁ < 3 * a₁ ^ 2 → 2 * q₀ * s₂ < 3 * a₂ ^ 2 →
      q₀ < 6 * g * a₁ * s₁ → a₁ ≤ s₂ → a₂ * s₁ * s₂ ≤ t →
      p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun a₁ a₂ s₁ s₂ hs1 hs2 ha1 ha2 hq1 hq2 hL1 ha1_s2 hle_t ↦ by
    have hq11 : q₀ ^ 11 < 8 * 3 ^ 11 * g ^ 7 * t ^ 6 := by
      have h1 : q₀ ^ 7 < 6 ^ 7 * g ^ 7 * a₁ ^ 7 * s₁ ^ 7 := by
        have h := Nat.pow_lt_pow_left hL1 (by decide : 7 ≠ 0)
        have hrhs : (6 * g * a₁ * s₁) ^ 7 = 6 ^ 7 * g ^ 7 * a₁ ^ 7 * s₁ ^ 7 := by ring
        rwa [hrhs] at h
      have h3 : 8 * q₀ ^ 3 * s₂ ^ 3 < 27 * a₂ ^ 6 := by
        have h := Nat.pow_lt_pow_left hq2 (by decide : 3 ≠ 0)
        have hlhs : (2 * q₀ * s₂) ^ 3 = 8 * q₀ ^ 3 * s₂ ^ 3 := by ring
        have hrhs : (3 * a₂ ^ 2) ^ 3 = 27 * a₂ ^ 6 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7 * s₂ ^ 9) * q₀ ^ 11 <
          (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7 * s₂ ^ 9) * (8 * 3 ^ 11 * g ^ 7 * t ^ 6) := by
        calc (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7 * s₂ ^ 9) * q₀ ^ 11
              = q₀ ^ 7 * (2 * q₀ * s₁) * (8 * q₀ ^ 3 * s₂ ^ 3) * (a₂ * s₁ * s₂) ^ 6 * a₁ ^ 9 := by ring
          _ < (6 ^ 7 * g ^ 7 * a₁ ^ 7 * s₁ ^ 7) * (3 * a₁ ^ 2) * (27 * a₂ ^ 6) *
                (a₂ * s₁ * s₂) ^ 6 * a₁ ^ 9 :=
              Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 hq1) h3) (by positivity))
                (by positivity)
          _ = (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7) * (8 * 3 ^ 11 * g ^ 7) * a₁ ^ 9 * (a₂ * s₁ * s₂) ^ 6 := by ring
          _ ≤ (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7) * (8 * 3 ^ 11 * g ^ 7) * s₂ ^ 9 * t ^ 6 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha1_s2 9))
                (Nat.pow_le_pow_left hle_t 6)
          _ = (16 * a₁ ^ 9 * a₂ ^ 6 * s₁ ^ 7 * s₂ ^ 9) * (8 * 3 ^ 11 * g ^ 7 * t ^ 6) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have helim := e1_master_elim_gt (C₁ := 1) (C₂ := 8 * 3 ^ 11) (A := 7) (B := 6) (D := 11)
      hg1 hp1 hq₀1 hH1 hH2 (by simpa only [one_mul] using hq11) (by decide)
    have h32p47 : 32 * p ^ 47 < 3 ^ 45 * n ^ 12 := by
      have hmul : 64 * (32 * p ^ 47) < 64 * (3 ^ 45 * n ^ 12) := by
        calc 64 * (32 * p ^ 47) = 1 ^ 2 * 2 ^ 11 * p ^ (6 * 6 + 11) := by ring
          _ < (8 * 3 ^ 11) ^ 2 * 3 ^ (2 * 6 + 11) * n ^ (2 * 6) := helim
          _ = 64 * (3 ^ 45 * n ^ 12) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp47 : p ^ 47 < 3 ^ 45 * n ^ 12 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)) h32p47
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 1)
      hp47 (by norm_num) hn1 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      calc (3 ^ 45) ^ 1 = (3 ^ 2) ^ 22 * 3 := by ring
        _ ≤ 26147884 ^ 22 * 26147884 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) 22) (by decide)
        _ = 26147884 ^ 23 := by ring
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
  by_cases hr2_t1 : r₂ ∣ t₁
  · by_cases hr1_t2 : r₁ ∣ t₂
    · -- **B3.3a (`r₂ ∣ t₁ ∧ r₁ ∣ t₂`)**: `4 * q₀ ^ 2 < 9 * t` ⇒ `8 * p ^ 4 < 81 * n`.
      have hr2_le : r₂ ≤ t₁ := Nat.le_of_dvd ht1_1 hr2_t1
      have hr1_le : r₁ ≤ t₂ := Nat.le_of_dvd ht2_1 hr1_t2
      have ht12_le : t₁ * t₂ ≤ t := Nat.le_of_dvd ht1 ht12_t
      have h4q2 : 4 * q₀ ^ 2 < 9 * t := by
        have hmul : (t₁ * t₂) * (4 * q₀ ^ 2) < (t₁ * t₂) * (9 * t) := by
          calc (t₁ * t₂) * (4 * q₀ ^ 2) = (2 * q₀ * t₁) * (2 * q₀ * t₂) := by ring
            _ < (3 * r₁ ^ 2) * (3 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2qt1 h2qt2
            _ = 9 * r₁ ^ 2 * r₂ ^ 2 := by ring
            _ ≤ 9 * t₂ ^ 2 * t₁ ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hr1_le 2))
                  (Nat.pow_le_pow_left hr2_le 2)
            _ = (t₁ * t₂) * (9 * (t₁ * t₂)) := by ring
            _ ≤ (t₁ * t₂) * (9 * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 ht12_le)
        exact Nat.lt_of_mul_lt_mul_left hmul
      have helim := e1_master_elim_gt (C₁ := 4) (C₂ := 9) (A := 0) (B := 1) (D := 2)
        hg1 hp1 hq₀1 hH1 hH2 (by simpa only [pow_zero, mul_one, pow_one] using h4q2) (by decide)
      have hp4 : 8 * p ^ 4 < 81 * n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
        calc (8 * p ^ 4) ^ 2 = 4 ^ 2 * 2 ^ 2 * p ^ (6 * 1 + 2) := by ring
          _ < 9 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
          _ = (81 * n) ^ 2 := by ring)
      exact hp4_to_31 (by omega)
    · -- **B3.3b (swapped: `r₂ ∣ t₁ ∧ ¬ r₁ ∣ t₂`)**: apply `hLP_asym` with `(r₂, r₁, t₂, t₁)`.
      have hcop_r1_t12 : Nat.Coprime r₁ (t₁ * t₂) :=
        hcop_r1_t1.mul_right (hr1_pr.coprime_iff_not_dvd.mpr hr1_t2)
      have hle_t : r₁ * t₂ * t₁ ≤ t := by
        have hle := Nat.le_of_dvd ht1 (hcop_r1_t12.mul_dvd_of_dvd_of_dvd hr1_t ht12_t)
        linarith
      exact hLP_asym r₂ r₁ t₂ t₁ ht2_1 ht1_1 hr2_pr.pos hr1_pr.pos h2qt2 h2qt1 hL3b2
        (Nat.le_of_dvd ht1_1 hr2_t1) hle_t
  · by_cases hr1_t2 : r₁ ∣ t₂
    · -- **B3.3b (`¬ r₂ ∣ t₁ ∧ r₁ ∣ t₂`)**: apply `hLP_asym` with `(r₁, r₂, t₁, t₂)`.
      have hcop_r2_t12 : Nat.Coprime r₂ (t₁ * t₂) :=
        (hr2_pr.coprime_iff_not_dvd.mpr hr2_t1).mul_right hcop_r2_t2
      have hle_t : r₂ * t₁ * t₂ ≤ t := by
        have hle := Nat.le_of_dvd ht1 (hcop_r2_t12.mul_dvd_of_dvd_of_dvd hr2_t ht12_t)
        linarith
      exact hLP_asym r₁ r₂ t₁ t₂ ht1_1 ht2_1 hr1_pr.pos hr2_pr.pos h2qt1 h2qt2 hL3b1
        (Nat.le_of_dvd ht2_1 hr1_t2) hle_t
    · -- **B3.3c (`¬ r₂ ∣ t₁ ∧ ¬ r₁ ∣ t₂`)**: `q₀ ^ 2 < 36 * g ^ 2 * t` ⇒ `p ^ 4 < 162 * n`.
      have hcop_r1_t12 : Nat.Coprime r₁ (t₁ * t₂) :=
        hcop_r1_t1.mul_right (hr1_pr.coprime_iff_not_dvd.mpr hr1_t2)
      have hcop_r2_t12 : Nat.Coprime r₂ (t₁ * t₂) :=
        (hr2_pr.coprime_iff_not_dvd.mpr hr2_t1).mul_right hcop_r2_t2
      have hprod_le : r₁ * r₂ * t₁ * t₂ ≤ t := by
        have hd : r₁ * r₂ * (t₁ * t₂) ∣ t :=
          (hcop_r1_t12.mul_left hcop_r2_t12).mul_dvd_of_dvd_of_dvd
            (((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).mul_dvd_of_dvd_of_dvd hr1_t hr2_t) ht12_t
        have hle := Nat.le_of_dvd ht1 hd
        linarith
      have hq2 : q₀ ^ 2 < 36 * g ^ 2 * t := by
        calc q₀ ^ 2 = q₀ * q₀ := by ring
          _ < (6 * g * r₁ * t₁) * (6 * g * r₂ * t₂) := Nat.mul_lt_mul_of_lt_of_lt hL3b1 hL3b2
          _ = 36 * g ^ 2 * (r₁ * r₂ * t₁ * t₂) := by ring
          _ ≤ 36 * g ^ 2 * t := Nat.mul_le_mul_left _ hprod_le
      have helim := e1_master_elim_gt (C₁ := 1) (C₂ := 36) (A := 2) (B := 1) (D := 2)
        hg1 hp1 hq₀1 hH1 hH2 (by simpa only [one_mul, pow_one] using hq2) (by decide)
      have hp4 : 2 * p ^ 4 < 324 * n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
        calc (2 * p ^ 4) ^ 2 = 1 ^ 2 * 2 ^ 2 * p ^ (6 * 1 + 2) := by ring
          _ < 36 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
          _ = (324 * n) ^ 2 := by ring)
      exact hp4_to_31 (by omega)

/-- **Branch B3 Master**: Complete closure of `|S| = 2, a₁ = a₂ = 1, t₁ * t₂ ∣ t`, yielding
`P.p ^ 31 < 26147884 ^ 31 * n ^ 8`. -/
private theorem e1_branch_B3_master_g39 {n q₀ r₁ r₂ t₁ t₂ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) (hq_lt_p : q₀ < P.p)
    (hr1_m' : r₁ ∈ (P.m / q₀).primeFactors) (hr2_m' : r₂ ∈ (P.m / q₀).primeFactors)
    (hr_ne : r₁ ≠ r₂)
    (hphi1 : r₁ ^ 2 + r₁ + 1 = t₁ * q₀) (hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀)
    (ht12_t : t₁ * t₂ ∣ σ 1 ((P.m / q₀) ^ 2) / q₀ ^ 2) :
    P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := by
  obtain ⟨hm_eq, _, _, _, _, hpg, hg1, _, _, _, _, ht3, _, _, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set m' : ℕ := P.m / q₀
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  set h : ℕ := (P.p + 1) / 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hr1_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr1_m'
  have hr2_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr2_m'
  have hr1_od : Odd r₁ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    have hr_m : r₁ ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr1_m') _
    exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide : 2 ≠ 0)) _)
  have hr2_od : Odd r₂ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    have hr_m : r₂ ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr2_m') _
    exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide : 2 ≠ 0)) _)
  have hr1_3 : 3 ≤ r₁ := by have := hr1_pr.two_le; have := Nat.odd_iff.mp hr1_od; omega
  have hr2_3 : 3 ≤ r₂ := by have := hr2_pr.two_le; have := Nat.odd_iff.mp hr2_od; omega
  have ht1_1 : 1 ≤ t₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi1; omega
  have ht2_1 : 1 ≤ t₂ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hphi2; omega
  have h2h : 2 * h = P.p + 1 := by have := P.hp4; omega
  have hm'2_eq : m' ^ 2 = g * t * h :=
    Nat.mul_left_cancel (by decide : 0 < 2) (by rw [h2m'2, ← h2h]; ring)
  have h2gh : 2 * g * h = q₀ ^ 2 + q₀ + 1 + g := by
    calc 2 * g * h = g * (2 * h) := by ring
      _ = g * (P.p + 1) := by rw [h2h]
      _ = P.p * g + g := by ring
      _ = q₀ ^ 2 + q₀ + 1 + g := by rw [hpg]
  have hH1 : g * P.p ^ 2 * q₀ ^ 2 * t < 2 * n := by
    rw [h2n, ← hpg]
    have hpos_lhs : 0 < q₀ ^ 2 * (P.p * g) * t :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hg1)) (by omega)
    calc g * P.p ^ 2 * q₀ ^ 2 * t = (q₀ ^ 2 * (P.p * g) * t) * P.p := by ring
      _ < (q₀ ^ 2 * (P.p * g) * t) * (P.p + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_lhs
      _ = q₀ ^ 2 * (P.p * g) * t * (P.p + 1) := by ring
  have hH2 : 2 * g * P.p < 3 * q₀ ^ 2 := by
    rw [show 2 * g * P.p = 2 * (P.p * g) by ring, hpg]
    exact two_mul_quad_lt_three_sq_g39 hq₀3
  have hL3a_to_31 : P.p ^ 17 < 2 ^ 5 * 3 ^ 20 * n ^ 4 → P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun h17 ↦ by
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 2)
      h17 (by norm_num) hperf.2 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      have h1 : 2 ^ 5 * 3 ^ 20 ≤ 26147884 ^ 11 := by
        calc 2 ^ 5 * 3 ^ 20 = 32 * (3 ^ 2) ^ 10 := by ring
          _ ≤ 26147884 * 26147884 ^ 10 :=
              Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) 10)
          _ = 26147884 ^ 11 := by ring
      calc (2 ^ 5 * 3 ^ 20) ^ 2 ≤ (26147884 ^ 11) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 26147884 ^ 22 := by ring
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
  have hL2_to_31 : P.p ≤ 26147883 → P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun hle ↦
    lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega) (by decide))
      (Nat.le_mul_of_pos_right _ (pow_pos hperf.2 8))
  by_cases hg_or : r₁ ∣ g ∨ r₂ ∣ g
  · rcases hg_or with h1 | h2
    · exact hL3a_to_31 (e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr1_3 ht1_1
        (by rw [mul_comm, hpg]) hH1 hH2 h1 hphi1 (dvd_trans (dvd_mul_right t₁ t₂) ht12_t))
    · exact hL3a_to_31 (e1_prime_dvd_g_bound hg1 (by omega) hperf.2 hr2_3 ht2_1
        (by rw [mul_comm, hpg]) hH1 hH2 h2 hphi2 (dvd_trans (dvd_mul_left t₂ t₁) ht12_t))
  · push Not at hg_or
    obtain ⟨hr1_ng, hr2_ng⟩ := hg_or
    by_cases hh2_or : r₁ ^ 2 ∣ h ∨ r₂ ^ 2 ∣ h
    · rcases hh2_or with h1 | h2
      · exact hL2_to_31 (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
          hp_dvd hq_lt_p hr1_pr hr1_od hphi1 h1).2.2
      · exact hL2_to_31 (alpha_one_e1_prime_sq_dvd_half_succ_le_71 hodd hperf P hα1 hq₀_m he1
          hp_dvd hq_lt_p hr2_pr hr2_od hphi2 h2).2.2
    · push Not at hh2_or
      obtain ⟨hr1_nh2, hr2_nh2⟩ := hh2_or
      have hr1_sq_th : r₁ ^ 2 ∣ t * h :=
        ((hr1_pr.coprime_iff_not_dvd.mpr hr1_ng).pow_left 2).dvd_of_dvd_mul_left (by
          rw [← mul_assoc, ← hm'2_eq]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr1_m') 2)
      have hr2_sq_th : r₂ ^ 2 ∣ t * h :=
        ((hr2_pr.coprime_iff_not_dvd.mpr hr2_ng).pow_left 2).dvd_of_dvd_mul_left (by
          rw [← mul_assoc, ← hm'2_eq]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr2_m') 2)
      have hr1_t : r₁ ∣ t := by
        by_contra hnt
        exact hr1_nh2 (((hr1_pr.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_left hr1_sq_th)
      have hr2_t : r₂ ∣ t := by
        by_contra hnt
        exact hr2_nh2 (((hr2_pr.coprime_iff_not_dvd.mpr hnt).pow_left 2).dvd_of_dvd_mul_left hr2_sq_th)
      by_cases hr1_h : r₁ ∣ h
      · by_cases hr2_h : r₂ ∣ h
        · exact e1_branch_B3_v11_bound_g39 hg1 P.hp_prime.pos hq₀_pr.pos (by omega) hperf.2
            hr1_pr hr2_pr hr1_3 hr2_3 hr_ne ht1_1 ht2_1 h2gh hH1 hH2 hphi1 hphi2
            hr1_t hr2_t hr1_h hr2_h ht12_t
        · have hr2_sq_t : r₂ ^ 2 ∣ t :=
            ((hr2_pr.coprime_iff_not_dvd.mpr hr2_h).pow_left 2).dvd_of_dvd_mul_right hr2_sq_th
          exact e1_branch_B3_v21_bound_g39 hg1 P.hp_prime.pos hq₀_pr.pos (by omega) hperf.2
            hr2_pr hr1_pr hr2_3 hr1_3 hr_ne.symm ht2_1 ht1_1 h2gh hH1 hH2 hphi2 hphi1
            hr2_sq_t hr1_t hr1_h (by rwa [mul_comm])
      · have hr1_sq_t : r₁ ^ 2 ∣ t :=
          ((hr1_pr.coprime_iff_not_dvd.mpr hr1_h).pow_left 2).dvd_of_dvd_mul_right hr1_sq_th
        by_cases hr2_h : r₂ ∣ h
        · exact e1_branch_B3_v21_bound_g39 hg1 P.hp_prime.pos hq₀_pr.pos (by omega) hperf.2
            hr1_pr hr2_pr hr1_3 hr2_3 hr_ne ht1_1 ht2_1 h2gh hH1 hH2 hphi1 hphi2
            hr1_sq_t hr2_t hr2_h ht12_t
        · -- **B3.1 (`¬ r₁ ∣ h ∧ ¬ r₂ ∣ h`)**: `r₁ ^ 2 * r₂ ^ 2 ∣ t` ⇒ `4 * q₀ ^ 2 < 9 * t`.
          have hr2_sq_t : r₂ ^ 2 ∣ t :=
            ((hr2_pr.coprime_iff_not_dvd.mpr hr2_h).pow_left 2).dvd_of_dvd_mul_right hr2_sq_th
          have hr12_le : r₁ ^ 2 * r₂ ^ 2 ≤ t :=
            Nat.le_of_dvd (by omega)
              ((((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow 2 2).mul_dvd_of_dvd_of_dvd
                hr1_sq_t hr2_sq_t)
          have h2q1 : 2 * q₀ < 3 * r₁ ^ 2 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi1]; exact Nat.le_mul_of_pos_left q₀ ht1_1))
              (two_mul_quad_lt_three_sq_g39 hr1_3)
          have h2q2 : 2 * q₀ < 3 * r₂ ^ 2 :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 2 (by rw [hphi2]; exact Nat.le_mul_of_pos_left q₀ ht2_1))
              (two_mul_quad_lt_three_sq_g39 hr2_3)
          have h4q2 : 4 * q₀ ^ 2 < 9 * t := by
            calc 4 * q₀ ^ 2 = (2 * q₀) * (2 * q₀) := by ring
              _ < (3 * r₁ ^ 2) * (3 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h2q1 h2q2
              _ = 9 * (r₁ ^ 2 * r₂ ^ 2) := by ring
              _ ≤ 9 * t := Nat.mul_le_mul_left 9 hr12_le
          have helim := e1_master_elim_gt (C₁ := 4) (C₂ := 9) (A := 0) (B := 1) (D := 2)
            hg1 P.hp_prime.pos hq₀_pr.pos hH1 hH2
            (by simpa only [pow_zero, mul_one, pow_one] using h4q2) (by decide)
          have hp4 : 8 * P.p ^ 4 < 81 * n := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by
            calc (8 * P.p ^ 4) ^ 2 = 4 ^ 2 * 2 ^ 2 * P.p ^ (6 * 1 + 2) := by ring
              _ < 9 ^ 2 * 3 ^ (2 * 1 + 2) * n ^ (2 * 1) := helim
              _ = (81 * n) ^ 2 := by ring)
          have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 8)
            (by simpa only [pow_one] using (by omega : P.p ^ 4 < 81 * n) : P.p ^ 4 < 81 * n ^ 1)
            (by decide) hperf.2 (by decide) (by decide) (by decide)
          exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
            calc 81 ^ 8 ≤ 26147884 ^ 8 := Nat.pow_le_pow_left (by decide) 8
              _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))

/-! ### Block 4 — L6 & L7: Master `e₀ = 1` Dispatch, Global `39/62` Radical & Squarefree-Hit `8/31` -/

/-- **L6 (`e1_unconditional_master_cases_g39`)**: Unified 3-way unconditional dispatch for EVERY
`e₀ = 1` OPN (`P.α = 1, P.m.factorization q₀ = 1, P.p ∣ q₀^2 + q₀ + 1`):
1. `P.p ^ 31 < 26147884 ^ 31 * n ^ 8` (`P.p < q₀`, A2, A3, B1, B3);
2. `(∃ r ∈ S, 2 ≤ a_r) ∧ P.p ^ 7 < 26147884 ^ 7 * n ^ 2` (A1, B4);
3. `∀ r ∈ S, 2 ≤ a_r` (B2, B5). -/
private theorem e1_unconditional_master_cases_g39
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1) :
    let m' := P.m / q₀
    (P.p ^ 31 < 26147884 ^ 31 * n ^ 8) ∨
    ((∃ r ∈ m'.primeFactors, 2 ≤ m'.factorization r ∧
        q₀ ∣ σ 1 (r ^ (2 * m'.factorization r))) ∧
      P.p ^ 7 < 26147884 ^ 7 * n ^ 2) ∨
    (∀ r ∈ m'.primeFactors,
        q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) → 2 ≤ m'.factorization r) := by
  intro m'
  obtain ⟨_, hm'_pos, _, _, _, hpg, hg1, _, _, _, hσm'_eq, ht3, _, _, _, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide : 2 ≠ 0)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hp_ne_q : P.p ≠ q₀ := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀_m)
  rcases lt_or_gt_of_ne hp_ne_q with hp_lt_q | hq_lt_p
  · -- Case `P.p < q₀`: `P.p ^ 5 < 2 * n` ⇒ `P.p ^ 31 < 26147884 ^ 31 * n ^ 8`.
    have hp5 : P.p ^ 5 < 2 * n := by
      rw [h2n]
      have h1 : P.p ^ 2 < q₀ ^ 2 := Nat.pow_lt_pow_left hp_lt_q (by decide)
      have h2 : P.p ^ 2 < q₀ ^ 2 + q₀ + 1 := lt_of_lt_of_le h1 (by omega)
      have h3 : P.p < P.p + 1 := Nat.lt_succ_self _
      calc P.p ^ 5 = P.p ^ 2 * P.p ^ 2 * 1 * P.p := by ring
        _ < q₀ ^ 2 * (q₀ ^ 2 + q₀ + 1) * t * (P.p + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (by omega) (by positivity))
              h3
    have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 7)
      (by simpa only [pow_one] using hp5 : P.p ^ 5 < 2 * n ^ 1)
      (by decide) hperf.2 (by decide) (by decide) (by decide)
    exact Or.inl (lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
      calc 2 ^ 7 ≤ 26147884 ^ 7 := Nat.pow_le_pow_left (by decide) 7
        _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide))))
  · -- Case `q₀ < P.p`: preimage valuation analysis `∑ r ∈ S, v r = 2 + t.factorization q₀`.
    set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
    have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
    set v : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization q₀
    have hv_sum : ∑ r ∈ S, v r = t.factorization q₀ + 2 := by
      have hprod_eq := sigma_sq_eq_prod_components_g39 hm'_pos
      have hne0 : ∀ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) ≠ 0 := fun r hr ↦
        (sigma_pp_pos_g39 (Nat.prime_of_mem_primeFactors hr) _).ne'
      have hfact_prod : (σ 1 (m' ^ 2)).factorization q₀ = ∑ r ∈ m'.primeFactors, v r := by
        have hsum_apply : ∀ (T : Finset ℕ) (F : ℕ → ℕ →₀ ℕ),
            (∑ x ∈ T, F x) q₀ = ∑ x ∈ T, F x q₀ := by
          intro T F
          induction T using Finset.induction_on with
          | empty => simp only [Finset.sum_empty, zero_apply]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
        rw [hprod_eq, Nat.factorization_prod hne0, hsum_apply]
      have hfact_rhs : (σ 1 (m' ^ 2)).factorization q₀ = t.factorization q₀ + 2 := by
        rw [hσm'_eq, Nat.factorization_mul (by omega) (pow_ne_zero 2 hq₀_pr.ne_zero),
          add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul,
          hq₀_pr.factorization_self, mul_one]
      have hsplit := Finset.sum_filter_add_sum_filter_not m'.primeFactors
        (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r))) v
      have hrest0 : ∑ r ∈ m'.primeFactors.filter
          (fun r ↦ ¬ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r))), v r = 0 :=
        Finset.sum_eq_zero fun r hr ↦
          Nat.factorization_eq_zero_of_not_dvd (Finset.mem_filter.mp hr).2
      rw [hrest0, add_zero] at hsplit
      have : ∑ r ∈ S, v r = ∑ r ∈ m'.primeFactors, v r := hsplit
      omega
    have hv_ge1 : ∀ r ∈ S, 1 ≤ v r := fun r hr ↦
      (hq₀_pr.dvd_iff_one_le_factorization
        (sigma_pp_pos_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr)) _).ne').mp
        (Finset.mem_filter.mp hr).2
    have hH1 : g * P.p ^ 2 * q₀ ^ 2 * t < 2 * n := by
      rw [h2n, ← hpg]
      have hpos_lhs : 0 < q₀ ^ 2 * (P.p * g) * t :=
        Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hg1)) (by omega)
      calc g * P.p ^ 2 * q₀ ^ 2 * t = (q₀ ^ 2 * (P.p * g) * t) * P.p := by ring
        _ < (q₀ ^ 2 * (P.p * g) * t) * (P.p + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos_lhs
        _ = q₀ ^ 2 * (P.p * g) * t * (P.p + 1) := by ring
    have hH2 : 2 * g * P.p < 3 * q₀ ^ 2 := by
      rw [show 2 * g * P.p = 2 * (P.p * g) by ring, hpg]
      exact two_mul_quad_lt_three_sq_g39 hq₀3
    have hfour_p4_to_31 : 4 * P.p ^ 4 < 243 * n → P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := fun h4 ↦ by
      have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 8)
        (by simpa only [pow_one] using (by omega : P.p ^ 4 < 243 * n) : P.p ^ 4 < 243 * n ^ 1)
        (by decide) hperf.2 (by decide) (by decide) (by decide)
      exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
        calc 243 ^ 8 ≤ 26147884 ^ 8 := Nat.pow_le_pow_left (by decide) 8
          _ ≤ 26147884 ^ 31 := Nat.pow_le_pow_right (by decide) (by decide)))
    by_cases hq_t : q₀ ∣ t
    · -- **Branch A (`q₀ ∣ t`)**
      by_cases hex2 : ∃ r ∈ S, 2 ≤ m'.factorization r
      · -- **Branch A1**: `q₀ ∣ t` gives `P.p ^ 7 < 54 * n ^ 2 < 26147884 ^ 7 * n ^ 2`.
        obtain ⟨r, hrS, ha2⟩ := hex2
        have hq_lt_2t : q₀ < 2 * t := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_t) (by omega)
        have helim := e1_master_elim_gt (C₁ := 1) (C₂ := 2) (A := 0) (B := 1) (D := 1)
          hg1 P.hp_prime.pos hq₀_pr.pos hH1 hH2
          (by simpa only [one_mul, pow_zero, pow_one, mul_one] using hq_lt_2t) (by decide)
        have hp7 : P.p ^ 7 < 54 * n ^ 2 := by
          have h2 : 2 * P.p ^ 7 < 2 * (54 * n ^ 2) := by
            calc 2 * P.p ^ 7 = 1 ^ 2 * 2 ^ 1 * P.p ^ (6 * 1 + 1) := by ring
              _ < 2 ^ 2 * 3 ^ (2 * 1 + 1) * n ^ (2 * 1) := helim
              _ = 2 * (54 * n ^ 2) := by ring
          omega
        exact Or.inr (Or.inl ⟨⟨r, hS_sub hrS, ha2, (Finset.mem_filter.mp hrS).2⟩,
          lt_of_lt_of_le hp7 (Nat.mul_le_mul_right (n ^ 2) (by
            calc 54 ≤ 26147884 ^ 1 := by decide
              _ ≤ 26147884 ^ 7 := Nat.pow_le_pow_right (by decide) (by decide)))⟩)
      · -- `∀ r ∈ S, m'.factorization r = 1`.
        push Not at hex2
        have hall1 : ∀ r ∈ S, m'.factorization r = 1 := fun r hr ↦ by
          have hge1 : 1 ≤ m'.factorization r :=
            ((Nat.prime_of_mem_primeFactors (hS_sub hr)).dvd_iff_one_le_factorization hm'_pos.ne').mp
              (Nat.dvd_of_mem_primeFactors (hS_sub hr))
          have hlt2 := hex2 r hr
          omega
        by_cases hsq : ∃ r ∈ S, q₀ ^ 2 ∣ r ^ 2 + r + 1
        · -- **Branch A2**
          obtain ⟨r, hrS, hq2_r⟩ := hsq
          exact Or.inl (hfour_p4_to_31 (e1_prime_sq_hit_four_p4_bound_g39 hodd hperf P hα1 hq₀_m
            he1 hp_dvd hq_lt_p (hS_sub hrS) (hall1 r hrS) hq2_r))
        · -- **Branch A3**: `∀ r ∈ S, v r = 1`, so `3 ≤ S.card`.
          push Not at hsq
          have hv_eq1 : ∀ r ∈ S, v r = 1 := fun r hr ↦ by
            have hge1 := hv_ge1 r hr
            have hlt2 : ¬ (2 ≤ v r) := fun hge2 ↦ by
              have hq2 : q₀ ^ 2 ∣ σ 1 (r ^ (2 * m'.factorization r)) :=
                (hq₀_pr.pow_dvd_iff_le_factorization
                  (sigma_pp_pos_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr)) _).ne').mpr hge2
              rw [hall1 r hr, mul_one,
                sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr))] at hq2
              exact hsq r hr hq2
            omega
          have hcard3 : 3 ≤ S.card := by
            have hft : 1 ≤ t.factorization q₀ :=
              (hq₀_pr.dvd_iff_one_le_factorization (by omega)).mp hq_t
            have hsum_card : ∑ r ∈ S, v r = S.card := by
              rw [Finset.sum_congr rfl fun r hr ↦ hv_eq1 r hr, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          obtain ⟨r₁, hr1S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hcard2 : 2 ≤ (S.erase r₁).card := by
            rw [Finset.card_erase_of_mem hr1S]; omega
          obtain ⟨r₂, hr2_er⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase r₁).card)
          have hr2S : r₂ ∈ S := Finset.mem_of_mem_erase hr2_er
          have h12 : r₁ ≠ r₂ := (Finset.ne_of_mem_erase hr2_er).symm
          have hcard1 : 1 ≤ ((S.erase r₁).erase r₂).card := by
            rw [Finset.card_erase_of_mem hr2_er]; omega
          obtain ⟨r₃, hr3_er⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase r₁).erase r₂).card)
          have hr3_er1 : r₃ ∈ S.erase r₁ := Finset.mem_of_mem_erase hr3_er
          have hr3S : r₃ ∈ S := Finset.mem_of_mem_erase hr3_er1
          have h23 : r₂ ≠ r₃ := (Finset.ne_of_mem_erase hr3_er).symm
          have h13 : r₁ ≠ r₃ := (Finset.ne_of_mem_erase hr3_er1).symm
          have hd_of : ∀ r ∈ S, q₀ ∣ r ^ 2 + r + 1 := fun r hr ↦ by
            have hd := (Finset.mem_filter.mp hr).2
            rwa [hall1 r hr, mul_one,
              sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr))] at hd
          exact Or.inl (e1_branch_A3_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hq_lt_p hq_t
            (hS_sub hr1S) (hS_sub hr2S) (hS_sub hr3S) h12 h13 h23
            (hall1 r₁ hr1S) (hall1 r₂ hr2S) (hall1 r₃ hr3S)
            (hd_of r₁ hr1S) (hd_of r₂ hr2S) (hd_of r₃ hr3S))
    · -- **Branch B (`¬ q₀ ∣ t`)**: `∑ r ∈ S, v r = 2`, so `S.card = 1 ∨ S.card = 2`.
      have hv_sum2 : ∑ r ∈ S, v r = 2 := by
        rw [hv_sum, Nat.factorization_eq_zero_of_not_dvd hq_t, zero_add]
      have hcard_le2 : S.card ≤ 2 := by
        have h1 : S.card ≤ ∑ r ∈ S, v r := by
          calc S.card = ∑ _r ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ ∑ r ∈ S, v r := Finset.sum_le_sum fun r hr ↦ hv_ge1 r hr
        omega
      have hcard_pos : 1 ≤ S.card := by
        by_contra h0
        have hSc0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hSc0, Finset.sum_empty] at hv_sum2
        omega
      rcases (by omega : S.card = 1 ∨ S.card = 2) with hcard1 | hcard2
      · -- `S.card = 1`: **B1** (`a = 1`) or **B2** (`2 ≤ a`).
        obtain ⟨r, hS_eq⟩ := Finset.card_eq_one.mp hcard1
        have hrS : r ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self r
        have hvr2 : v r = 2 := by rw [hS_eq, Finset.sum_singleton] at hv_sum2; exact hv_sum2
        have hq2_σ : q₀ ^ 2 ∣ σ 1 (r ^ (2 * m'.factorization r)) :=
          (hq₀_pr.pow_dvd_iff_le_factorization
            (sigma_pp_pos_g39 (Nat.prime_of_mem_primeFactors (hS_sub hrS)) _).ne').mpr hvr2.ge
        by_cases ha2 : 2 ≤ m'.factorization r
        · exact Or.inr (Or.inr fun s hsm' hs_dvd ↦ by
            have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hsm', hs_dvd⟩
            rw [hS_eq, Finset.mem_singleton] at hsS
            rwa [hsS])
        · have ha1 : m'.factorization r = 1 := by
            have hge1 : 1 ≤ m'.factorization r :=
              ((Nat.prime_of_mem_primeFactors (hS_sub hrS)).dvd_iff_one_le_factorization hm'_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors (hS_sub hrS))
            omega
          have hq2_r : q₀ ^ 2 ∣ r ^ 2 + r + 1 := by
            rwa [ha1, mul_one,
              sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hrS))] at hq2_σ
          exact Or.inl (hfour_p4_to_31 (e1_prime_sq_hit_four_p4_bound_g39 hodd hperf P hα1 hq₀_m
            he1 hp_dvd hq_lt_p (hS_sub hrS) ha1 hq2_r))
      · -- `S.card = 2`: **B3** (`a₁=1, a₂=1`), **B4** (mixed), or **B5** (`2≤a₁, 2≤a₂`).
        obtain ⟨r₁, r₂, hr_ne, hS_eq⟩ := Finset.card_eq_two.mp hcard2
        have hr1S : r₁ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self r₁ {r₂}
        have hr2S : r₂ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
        have hpair_dvd_σ : σ 1 (r₁ ^ (2 * m'.factorization r₁)) * σ 1 (r₂ ^ (2 * m'.factorization r₂)) ∣
            t * q₀ ^ 2 := by
          rw [← hσm'_eq, sigma_sq_eq_prod_components_g39 hm'_pos]
          have hsub_pair : ({r₁, r₂} : Finset ℕ) ⊆ m'.primeFactors := hS_eq ▸ hS_sub
          have hdvd := Finset.prod_dvd_prod_of_subset _ _
            (fun r ↦ σ 1 (r ^ (2 * m'.factorization r))) hsub_pair
          rwa [Finset.prod_pair hr_ne] at hdvd
        have hq_σ1 : q₀ ∣ σ 1 (r₁ ^ (2 * m'.factorization r₁)) := (Finset.mem_filter.mp hr1S).2
        have hq_σ2 : q₀ ∣ σ 1 (r₂ ^ (2 * m'.factorization r₂)) := (Finset.mem_filter.mp hr2S).2
        have hu_dvd_t : (σ 1 (r₁ ^ (2 * m'.factorization r₁)) / q₀) *
            (σ 1 (r₂ ^ (2 * m'.factorization r₂)) / q₀) ∣ t := by
          have hmul : ((σ 1 (r₁ ^ (2 * m'.factorization r₁)) / q₀) *
              (σ 1 (r₂ ^ (2 * m'.factorization r₂)) / q₀)) * q₀ ^ 2 ∣ t * q₀ ^ 2 := by
            have heq : ((σ 1 (r₁ ^ (2 * m'.factorization r₁)) / q₀) *
                (σ 1 (r₂ ^ (2 * m'.factorization r₂)) / q₀)) * q₀ ^ 2 =
                ((σ 1 (r₁ ^ (2 * m'.factorization r₁)) / q₀) * q₀) *
                ((σ 1 (r₂ ^ (2 * m'.factorization r₂)) / q₀) * q₀) := by ring
            rw [heq, Nat.div_mul_cancel hq_σ1, Nat.div_mul_cancel hq_σ2]
            exact hpair_dvd_σ
          exact (Nat.mul_dvd_mul_iff_right (pow_pos hq₀_pr.pos 2)).mp hmul
        by_cases ha1_2 : 2 ≤ m'.factorization r₁
        · by_cases ha2_2 : 2 ≤ m'.factorization r₂
          · -- **B5**
            exact Or.inr (Or.inr fun s hsm' hs_dvd ↦ by
              have hsS : s ∈ S := Finset.mem_filter.mpr ⟨hsm', hs_dvd⟩
              rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hsS
              rcases hsS with rfl | rfl <;> assumption)
          · -- **B4** (`2 ≤ a₁, a₂ = 1`)
            have ha2_1 : m'.factorization r₂ = 1 := by
              have hge1 : 1 ≤ m'.factorization r₂ :=
                ((Nat.prime_of_mem_primeFactors (hS_sub hr2S)).dvd_iff_one_le_factorization hm'_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors (hS_sub hr2S))
              omega
            have hσ2_eq : σ 1 (r₂ ^ (2 * m'.factorization r₂)) = r₂ ^ 2 + r₂ + 1 := by
              rw [ha2_1, mul_one]; exact sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr2S))
            set t₂ : ℕ := (r₂ ^ 2 + r₂ + 1) / q₀
            have hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀ := (Nat.div_mul_cancel (hσ2_eq ▸ hq_σ2)).symm
            have ht2_t : t₂ ∣ t := dvd_trans (dvd_mul_left _ _) (hσ2_eq ▸ hu_dvd_t)
            exact Or.inr (Or.inl ⟨⟨r₁, hS_sub hr1S, ha1_2, hq_σ1⟩,
              e1_branch_B4_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hq_lt_p (hS_sub hr2S) hphi2 ht2_t⟩)
        · have ha1_1 : m'.factorization r₁ = 1 := by
            have hge1 : 1 ≤ m'.factorization r₁ :=
              ((Nat.prime_of_mem_primeFactors (hS_sub hr1S)).dvd_iff_one_le_factorization hm'_pos.ne').mp
                (Nat.dvd_of_mem_primeFactors (hS_sub hr1S))
            omega
          have hσ1_eq : σ 1 (r₁ ^ (2 * m'.factorization r₁)) = r₁ ^ 2 + r₁ + 1 := by
            rw [ha1_1, mul_one]; exact sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr1S))
          set t₁ : ℕ := (r₁ ^ 2 + r₁ + 1) / q₀
          have hphi1 : r₁ ^ 2 + r₁ + 1 = t₁ * q₀ := (Nat.div_mul_cancel (hσ1_eq ▸ hq_σ1)).symm
          by_cases ha2_2 : 2 ≤ m'.factorization r₂
          · -- **B4** (swapped: `a₁ = 1, 2 ≤ a₂`)
            have ht1_t : t₁ ∣ t := dvd_trans (dvd_mul_right _ _) (hσ1_eq ▸ hu_dvd_t)
            exact Or.inr (Or.inl ⟨⟨r₂, hS_sub hr2S, ha2_2, hq_σ2⟩,
              e1_branch_B4_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hq_lt_p (hS_sub hr1S) hphi1 ht1_t⟩)
          · -- **B3** (`a₁ = 1, a₂ = 1`)
            have ha2_1 : m'.factorization r₂ = 1 := by
              have hge1 : 1 ≤ m'.factorization r₂ :=
                ((Nat.prime_of_mem_primeFactors (hS_sub hr2S)).dvd_iff_one_le_factorization hm'_pos.ne').mp
                  (Nat.dvd_of_mem_primeFactors (hS_sub hr2S))
              omega
            have hσ2_eq : σ 1 (r₂ ^ (2 * m'.factorization r₂)) = r₂ ^ 2 + r₂ + 1 := by
              rw [ha2_1, mul_one]; exact sigma_prime_pow_two_eq_g39 (Nat.prime_of_mem_primeFactors (hS_sub hr2S))
            set t₂ : ℕ := (r₂ ^ 2 + r₂ + 1) / q₀
            have hphi2 : r₂ ^ 2 + r₂ + 1 = t₂ * q₀ := (Nat.div_mul_cancel (hσ2_eq ▸ hq_σ2)).symm
            have ht12_t : t₁ * t₂ ∣ t := by rw [hσ1_eq, hσ2_eq] at hu_dvd_t; exact hu_dvd_t
            exact Or.inl (e1_branch_B3_master_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hq_lt_p
              (hS_sub hr1S) (hS_sub hr2S) hr_ne hphi1 hphi2 ht12_t)

/-- **Public Theorem 2 (L7 — 100% Unconditional Pure-`ℕ` Global OPN Radical `39/62`)**:
Pure elementary proof (zero `OchemRao`, zero `10^17 ≤ n`) that every odd perfect number satisfies
`(radical n) ^ 62 < C * n ^ 39` for an explicit factored constant `C = 26147884 ^ 56`. -/
theorem odd_perfect_unconditional_radical_thirtynine_sixtyseconds :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n →
      (radical n) ^ 62 < C * n ^ 39 := by
  refine ⟨26147884 ^ 56, by positivity, fun n hodd hperf ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := m_pos_g39 P
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  by_cases hα1 : P.α = 1
  · obtain ⟨q₀, e₀, _, k, _, hq₀_m, hq₀_pr, _, hq₀3, _, he₀_eq, _, _, _, hσq_eq, _, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_decomp hodd hperf P hα1
    have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * e₀)) := ⟨k, by rw [mul_comm P.p k, ← hσq_eq]⟩
    by_cases he2 : 2 ≤ e₀
    · -- Case `P.α = 1, 2 ≤ e₀`: `8 * (radical n) ^ 12 < 81 * n ^ 7` (`7/12 < 39/62`).
      have hq_rad_le : q₀ ^ (e₀ - 1) * radical P.m ≤ P.m := by
        have hK := div_radical_eq_prod_sub_one_g39 hm_pos
        obtain ⟨hdvd, _⟩ := radical_dvd_self hm_pos.ne'
        have hle_K : q₀ ^ (e₀ - 1) ≤ P.m / radical P.m := by
          rw [hK]
          have hsub : ({q₀} : Finset ℕ) ⊆ P.m.primeFactors := Finset.singleton_subset_iff.mpr hq₀_m
          calc q₀ ^ (e₀ - 1) = ∏ s ∈ ({q₀} : Finset ℕ), s ^ (P.m.factorization s - 1) := by
                rw [Finset.prod_singleton, ← he₀_eq]
            _ ≤ ∏ s ∈ P.m.primeFactors, s ^ (P.m.factorization s - 1) :=
                Finset.prod_le_prod_of_subset_of_one_le hsub fun s hs _ ↦
                  one_le_pow₀ (Nat.prime_of_mem_primeFactors hs).one_le
        calc q₀ ^ (e₀ - 1) * radical P.m ≤ (P.m / radical P.m) * radical P.m :=
              Nat.mul_le_mul_right _ hle_K
          _ = P.m := Nat.div_mul_cancel hdvd
      have hn_eq : n = P.p * P.m ^ 2 := n_eq_alpha_one_g39 P hα1
      have hq2e_rad4 : q₀ ^ (2 * e₀) * (radical n) ^ 4 ≤ P.p ^ 2 * n ^ 2 := by
        have hpow_le : q₀ ^ (2 * e₀) ≤ q₀ ^ (4 * (e₀ - 1)) :=
          Nat.pow_le_pow_right hq₀_pr.pos (by omega)
        have hstep : q₀ ^ (e₀ - 1) * radical n ≤ P.p * P.m := by
          rw [hrad_n]
          calc q₀ ^ (e₀ - 1) * (P.p * radical P.m) = P.p * (q₀ ^ (e₀ - 1) * radical P.m) := by ring
            _ ≤ P.p * P.m := Nat.mul_le_mul_left P.p hq_rad_le
        calc q₀ ^ (2 * e₀) * (radical n) ^ 4
              ≤ q₀ ^ (4 * (e₀ - 1)) * (radical n) ^ 4 := Nat.mul_le_mul_right _ hpow_le
          _ = (q₀ ^ (e₀ - 1) * radical n) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm (e₀ - 1) 4]
          _ ≤ (P.p * P.m) ^ 4 := Nat.pow_le_pow_left hstep 4
          _ = P.p ^ 2 * (P.p * P.m ^ 2) ^ 2 := by ring
          _ = P.p ^ 2 * n ^ 2 := by rw [← hn_eq]
      have h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * e₀) := by
        have hp_le : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := Nat.le_of_dvd (sigma_pp_pos_g39 hq₀_pr _) hp_dvd_σ
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hp_le) (two_mul_sigma_lt_three_mul_g39 hq₀_pr hq₀3 (2 * e₀))
      have h2rad4 : 2 * (radical n) ^ 4 < 3 * P.p * n ^ 2 := by
        have hmul : P.p * (2 * (radical n) ^ 4) < P.p * (3 * P.p * n ^ 2) := by
          calc P.p * (2 * (radical n) ^ 4) = (2 * P.p) * (radical n) ^ 4 := by ring
            _ < (3 * q₀ ^ (2 * e₀)) * (radical n) ^ 4 :=
                Nat.mul_lt_mul_of_pos_right h2p_lt (pow_pos (radical_pos_g39 n) 4)
            _ = 3 * (q₀ ^ (2 * e₀) * (radical n) ^ 4) := by ring
            _ ≤ 3 * (P.p ^ 2 * n ^ 2) := Nat.mul_le_mul_left 3 hq2e_rad4
            _ = P.p * (3 * P.p * n ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hp3_lt : P.p ^ 3 < 3 * n := by
        have hp_mem : P.p ∈ n.primeFactors := by
          rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_self _ _
        exact prime_factor_cube_lt_three_mul n hodd hperf hp_mem
      have hrad12 : (radical n) ^ 12 < 81 * n ^ 7 := by
        have hcube : 8 * (radical n) ^ 12 < 27 * P.p ^ 3 * n ^ 6 := by
          have h := Nat.pow_lt_pow_left h2rad4 (by decide : 3 ≠ 0)
          have hlhs : (2 * (radical n) ^ 4) ^ 3 = 8 * (radical n) ^ 12 := by ring
          have hrhs : (3 * P.p * n ^ 2) ^ 3 = 27 * P.p ^ 3 * n ^ 6 := by ring
          rwa [hlhs, hrhs] at h
        have h8 : 8 * (radical n) ^ 12 < 81 * n ^ 7 := by
          calc 8 * (radical n) ^ 12 < 27 * P.p ^ 3 * n ^ 6 := hcube
            _ < 27 * (3 * n) * n ^ 6 :=
                Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp3_lt (by decide))
                  (pow_pos hperf.2 6)
            _ = 81 * n ^ 7 := by ring
        omega
      have h62 := pow_target_of_pow_lt_g39 (a := 62) (b := 39) (m := 6)
        hrad12 (by decide) hperf.2 (by decide) (by decide) (by decide)
      exact lt_of_lt_of_le h62 (Nat.mul_le_mul_right (n ^ 39) (by
        calc 81 ^ 6 ≤ 26147884 ^ 6 := Nat.pow_le_pow_left (by decide) 6
          _ ≤ 26147884 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)))
    · -- Case `P.α = 1, e₀ = 1`: invoke `e1_unconditional_master_cases_g39`.
      have he1 : P.m.factorization q₀ = 1 := by
        have h1 : 1 ≤ e₀ := by
          rw [he₀_eq]; exact (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
        omega
      have hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1 := by
        rw [← sigma_prime_pow_two_eq_g39 hq₀_pr]
        simpa only [he₀_eq, he1, mul_one] using hp_dvd_σ
      rcases e1_unconditional_master_cases_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd with
        hp31 | ⟨⟨r, hr_m', ha2, hq_σr⟩, hp7⟩ | hall_ge2
      · have hrad62 := rad_pow_of_p_pow_lt_g39 P hα1 hperf.2 hp31
        exact lt_of_lt_of_le hrad62 (Nat.mul_le_mul_right (n ^ 39)
          (Nat.pow_le_pow_right (by decide) (by decide)))
      · have hrad8 := e1_single_ge2_rad8_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hr_m' ha2 hq_σr
        have hrad56 : (radical n) ^ 56 < (27 * 26147884 ^ 3) ^ 7 * n ^ 34 := by
          have hpow7 : 8 ^ 7 * (radical n) ^ 56 < 27 ^ 7 * P.p ^ 21 * n ^ 28 := by
            have h := Nat.pow_lt_pow_left hrad8 (by decide : 7 ≠ 0)
            have hlhs : (8 * (radical n) ^ 8) ^ 7 = 8 ^ 7 * (radical n) ^ 56 := by ring
            have hrhs : (27 * P.p ^ 3 * n ^ 4) ^ 7 = 27 ^ 7 * P.p ^ 21 * n ^ 28 := by ring
            rwa [hlhs, hrhs] at h
          have hp21 : P.p ^ 21 < 26147884 ^ 21 * n ^ 6 := by
            have h := Nat.pow_lt_pow_left hp7 (by decide : 3 ≠ 0)
            have hlhs : (P.p ^ 7) ^ 3 = P.p ^ 21 := by ring
            have hrhs : (26147884 ^ 7 * n ^ 2) ^ 3 = 26147884 ^ 21 * n ^ 6 := by ring
            rwa [hlhs, hrhs] at h
          have h8_56 : 8 ^ 7 * (radical n) ^ 56 < (27 * 26147884 ^ 3) ^ 7 * n ^ 34 := by
            calc 8 ^ 7 * (radical n) ^ 56 < 27 ^ 7 * P.p ^ 21 * n ^ 28 := hpow7
              _ < 27 ^ 7 * (26147884 ^ 21 * n ^ 6) * n ^ 28 :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hp21 (by positivity))
                    (pow_pos hperf.2 28)
              _ = (27 * 26147884 ^ 3) ^ 7 * n ^ 34 := by ring
          exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h8_56
        have h62 := pow_target_of_pow_lt_g39 (a := 62) (b := 39) (m := 2)
          hrad56 (by norm_num) hperf.2 (by decide) (by decide) (by decide)
        exact lt_of_lt_of_le h62 (Nat.mul_le_mul_right (n ^ 39) (by
          have hbase : 27 * 26147884 ^ 3 ≤ 26147884 ^ 4 := by
            calc 27 * 26147884 ^ 3 ≤ 26147884 * 26147884 ^ 3 := Nat.mul_le_mul_right _ (by decide)
              _ = 26147884 ^ 4 := by ring
          calc ((27 * 26147884 ^ 3) ^ 7) ^ 2 = (27 * 26147884 ^ 3) ^ 14 := by ring
            _ ≤ (26147884 ^ 4) ^ 14 := Nat.pow_le_pow_left hbase 14
            _ = 26147884 ^ 56 := by ring))
      · have hrad52 := (e1_all_ge2_rad52_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hall_ge2).2
        have h62 := pow_target_of_pow_lt_g39 (a := 62) (b := 39) (m := 2)
          hrad52 (by norm_num) hperf.2 (by decide) (by decide) (by decide)
        exact lt_of_lt_of_le h62 (Nat.mul_le_mul_right (n ^ 39) (by
          calc (3 ^ 21) ^ 2 = 3 ^ 42 := by ring
            _ ≤ 26147884 ^ 42 := Nat.pow_le_pow_left (by decide) 42
            _ ≤ 26147884 ^ 56 := Nat.pow_le_pow_right (by decide) (by decide)))
  · -- Case `5 ≤ P.α`: `(radical n) ^ 2 < n` (`1/2 < 39/62`).
    have hα5 : 5 ≤ P.α := by have := P.hα4; omega
    have hrad2 : (radical n) ^ 2 < n := by
      have hle : radical n ≤ P.p * P.m := by
        rw [hrad_n]; exact Nat.mul_le_mul_left P.p (radical_le_self_g39 hm_pos)
      have hp2_lt : P.p ^ 2 < P.p ^ P.α :=
        Nat.pow_lt_pow_right P.hp_prime.one_lt (by omega)
      calc (radical n) ^ 2 ≤ (P.p * P.m) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = P.p ^ 2 * P.m ^ 2 := by ring
        _ < P.p ^ P.α * P.m ^ 2 := Nat.mul_lt_mul_of_pos_right hp2_lt (pow_pos hm_pos 2)
        _ = n := P.hn_eq.symm
    have h62 := pow_target_of_pow_lt_g39 (a := 62) (b := 39) (m := 31)
      (by simpa only [one_mul, pow_one] using hrad2 : (radical n) ^ 2 < 1 * n ^ 1)
      (by decide) hperf.2 (by decide) (by decide) (by decide)
    exact lt_of_lt_of_le h62 (Nat.mul_le_mul_right (n ^ 39) (by
      rw [one_pow]; exact Nat.one_le_pow 56 26147884 (by decide)))

/-- **Public Theorem 3 (L7 — Global Real `39/62` Radical & Unconditional `e₀ = 1` Squarefree-Hit `8/31`)**:
1. Global real-power bound `(radical n : ℝ) ≤ C * (n : ℝ) ^ (39 / 62)` for ALL OPNs;
2. Unconditional `8/31` largest-prime bound `P.p ^ 31 < C * n ^ 8 ∧ (nthLargestPrimeFactor n 1) ^ 31 < C * n ^ 8`
   for all squarefree-hit `e₀ = 1` OPNs. -/
theorem odd_perfect_unconditional_radical_39_62_real_and_e1_sqfree_8_31 :
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n →
      (radical n : ℝ) ≤ C * (n : ℝ) ^ ((39 : ℝ) / 62)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 →
      P.p ∣ q₀ ^ 2 + q₀ + 1 →
      (∀ r ∈ (P.m / q₀).primeFactors,
        q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) → P.m.factorization r = 1) →
      P.p ^ 31 < C * n ^ 8 ∧ (nthLargestPrimeFactor n 1) ^ 31 < C * n ^ 8) := by
  constructor
  · obtain ⟨C₀, hC₀_pos, hnat⟩ := odd_perfect_unconditional_radical_thirtynine_sixtyseconds
    refine ⟨(C₀ : ℝ) ^ ((1 : ℝ) / 62), by positivity, fun n hodd hperf ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hpow : (radical n : ℝ) ^ 62 ≤ (C₀ : ℝ) * (n : ℝ) ^ (39 : ℝ) := by
      have hc : (((radical n) ^ 62 : ℕ) : ℝ) ≤ ((C₀ * n ^ 39 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hnat n hodd hperf).le
      rw [show (39 : ℝ) = ((39 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hroot := rpow_le_from_nat_pow_g39 (Nat.cast_nonneg _) hn_pos (by positivity)
      (by decide : 0 < 62) hpow
    simpa only [Nat.cast_ofNat] using hroot
  · refine ⟨26147884 ^ 31, by positivity, fun n hodd hperf P q₀ hα1 hq₀_m he1 hp_dvd hsqfree ↦ ?_⟩
    obtain ⟨hm_eq, hm'_pos, hcop_qm', _, _, _, _, _, _, _, hσm'_eq, _, _, _, _, _⟩ :=
      alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
    set m' : ℕ := P.m / q₀
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hfac_eq : ∀ r ∈ m'.primeFactors, P.m.factorization r = m'.factorization r := fun r hr ↦ by
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_ne : r ≠ q₀ := fun heq ↦
        (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') (heq ▸ Nat.dvd_of_mem_primeFactors hr)
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul hq₀_pr.ne_zero hm'_pos.ne', add_apply]
      have hq0 : q₀.factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦
          hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
      rw [hq0, zero_add]
    have hp31 : P.p ^ 31 < 26147884 ^ 31 * n ^ 8 := by
      rcases e1_unconditional_master_cases_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd with
        h1 | ⟨⟨r, hr_m', ha2, hq_σr⟩, _⟩ | hall_ge2
      · exact h1
      · exfalso
        have h1 : P.m.factorization r = 1 :=
          hsqfree r hr_m' (by rwa [hfac_eq r hr_m'])
        have h2 : P.m.factorization r = (P.m / q₀).factorization r := hfac_eq r hr_m'
        omega
      · exfalso
        have hq_dvd_σm' : q₀ ∣ ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
          rw [← sigma_sq_eq_prod_components_g39 hm'_pos, hσm'_eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self q₀ (by decide : 2 ≠ 0)) _
        obtain ⟨r, hr_m', hq_σr⟩ := prime_dvd_finset_prod_g39 m'.primeFactors _ hq₀_pr hq_dvd_σm'
        have ha2 : 2 ≤ (P.m / q₀).factorization r := hall_ge2 r hr_m' hq_σr
        have h1 : P.m.factorization r = 1 :=
          hsqfree r hr_m' (by rwa [hfac_eq r hr_m'])
        have h2 : P.m.factorization r = (P.m / q₀).factorization r := hfac_eq r hr_m'
        omega
    have hP1_31 : (nthLargestPrimeFactor n 1) ^ 31 < 26147884 ^ 31 * n ^ 8 := by
      by_cases hP1_eq : nthLargestPrimeFactor n 1 = P.p
      · rw [hP1_eq]; exact hp31
      · have hn_ne : n.primeFactors.Nonempty := by
          rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
        have hmem := nthLargestPrimeFactor_one_mem_primeFactors hn_ne
        have h4 := non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hmem hP1_eq
        have h31 := pow_target_of_pow_lt_g39 (a := 31) (b := 8) (m := 8)
          (by simpa only [one_mul, pow_one] using h4 : (nthLargestPrimeFactor n 1) ^ 4 < 1 * n ^ 1)
          (by decide) hperf.2 (by decide) (by decide) (by decide)
        exact lt_of_lt_of_le h31 (Nat.mul_le_mul_right (n ^ 8) (by
          rw [one_pow]; exact Nat.one_le_pow 31 26147884 (by decide)))
    exact ⟨hp31, hP1_31⟩

/-! ### Block 5 — L8: Global `e₀ = 1` `2/7 + δ` Under `EffectiveABC` Alone (0-`Poly`, 0-`M4`, 0-`hTV`) -/

/-- Local pure-`ℕ` generalization of `mod3_eq2_radical_m'_bound_td` (PROBER CATCH #2):
for ANY `e₀ = 1` OPN where every preimage prime `r ∈ S` has `2 ≤ a_r` (no `q₀ % 3 = 2`
assumption needed!), we have `2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2` and
`g * P.p ^ 3 < 5 * n`. -/
private theorem all_ge2_radical_m'_bound_g39
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors) (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ q₀ ^ 2 + q₀ + 1)
    (hall_ge2 : ∀ r ∈ (P.m / q₀).primeFactors,
      q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀).factorization r)) → 2 ≤ (P.m / q₀).factorization r) :
    let g := (q₀ ^ 2 + q₀ + 1) / P.p
    let m' := P.m / q₀
    2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 ∧ g * P.p ^ 3 < 5 * n := by
  intro g m'
  obtain ⟨hm_eq, hm'_pos, _, _, _, hpg, hg1, _, _, _, hσm'_eq, _, _, hσm'_lt, _, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide : 2 ≠ 0)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have h2gp2m'2 : 2 * g * P.p ^ 2 * m' ^ 2 < 3 * n := by
    have h2gp : 2 * (g * P.p) < 3 * q₀ ^ 2 := by
      rw [show 2 * (g * P.p) = 2 * (P.p * g) by ring, hpg]; exact two_mul_quad_lt_three_sq_g39 hq₀3
    have hn_eq : n = P.p * q₀ ^ 2 * m' ^ 2 := by
      conv_lhs => rw [n_eq_alpha_one_g39 P hα1]
      rw [hm_eq]; ring
    calc 2 * g * P.p ^ 2 * m' ^ 2 = (2 * (g * P.p)) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ 2) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2gp (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p * q₀ ^ 2 * m' ^ 2) := by ring
      _ = 3 * n := by rw [← hn_eq]
  set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  set M_hit : ℕ := ∏ r ∈ S, r ^ m'.factorization r
  set M_other : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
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
    coprime_prod_prime_pow_g39 S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    sigma_dvd_lt_two_sq_g39 (M := m') (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hq2_dvd_hit : q₀ ^ 2 ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_g39 _ _
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
    exact (hcop_q_other.pow_left 2).dvd_of_dvd_mul_left
      (hsplit_σ ▸ ⟨σ 1 (m' ^ 2) / q₀ ^ 2, by rw [mul_comm, ← hσm'_eq]⟩)
  have hq2_lt_2hit2 : q₀ ^ 2 < 2 * M_hit ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_pos hM_hit_pos 2).ne'⟩) hq2_dvd_hit) hσhit_lt
  have h3p_lt : 3 * P.p < 10 * M_hit ^ 2 := by
    have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
      rw [← hpg]; simpa only [mul_one] using Nat.mul_le_mul_left P.p hg1
    have h3p_5q2 : 3 * P.p < 5 * q₀ ^ 2 := by
      have hq3_sq : 3 * q₀ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ hq₀3
      rw [sq] at *; nlinarith
    calc 3 * P.p < 5 * q₀ ^ 2 := h3p_5q2
      _ < 5 * (2 * M_hit ^ 2) := Nat.mul_lt_mul_of_pos_left hq2_lt_2hit2 (by decide)
      _ = 10 * M_hit ^ 2 := by ring
  have hgp3_M_other : g * P.p ^ 3 * M_other ^ 2 < 5 * n := by
    have hmul : (6 * M_hit ^ 2) * (g * P.p ^ 3 * M_other ^ 2) < (6 * M_hit ^ 2) * (5 * n) := by
      calc (6 * M_hit ^ 2) * (g * P.p ^ 3 * M_other ^ 2)
            = (3 * P.p) * (2 * g * P.p ^ 2 * (M_other * M_hit) ^ 2) := by ring
        _ = (3 * P.p) * (2 * g * P.p ^ 2 * m' ^ 2) := by rw [← hm'_split]
        _ < (10 * M_hit ^ 2) * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3p_lt h2gp2m'2
        _ = (6 * M_hit ^ 2) * (5 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hgp3_5n : g * P.p ^ 3 < 5 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hM_other_pos 2)) hgp3_M_other
  have hrad_hit_sq : (radical M_hit) ^ 2 ≤ M_hit := by
    have hpf_hit : M_hit.primeFactors ⊆ S := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS, hqr⟩ := prime_dvd_finset_prod_g39 S _ hr_pr (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hqS)
      exact ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)) ▸ hqS
    have hrad_le_prod : radical M_hit ≤ ∏ r ∈ S, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_hit fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hr)).one_le
    calc (radical M_hit) ^ 2 ≤ (∏ r ∈ S, r) ^ 2 := Nat.pow_le_pow_left hrad_le_prod 2
      _ = ∏ r ∈ S, r ^ 2 := (Finset.prod_pow S 2 _).symm
      _ ≤ ∏ r ∈ S, r ^ m'.factorization r := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
          exact Nat.pow_le_pow_right hr_pr.pos (hall_ge2 r (hS_sub hr) (Finset.mem_filter.mp hr).2)
  have hrad4_le : (radical m') ^ 4 ≤ m' ^ 2 * M_other ^ 2 := by
    have hrad2_le : (radical m') ^ 2 ≤ m' * M_other := by
      have hrad_mul : radical m' ≤ radical M_other * radical M_hit := by
        rw [hm'_split]; exact radical_mul_le hM_other_pos.ne' hM_hit_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_other * radical M_hit) ^ 2 := Nat.pow_le_pow_left hrad_mul 2
        _ = (radical M_other) ^ 2 * (radical M_hit) ^ 2 := by ring
        _ ≤ M_other ^ 2 * M_hit :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (radical_le_self_g39 hM_other_pos) 2) hrad_hit_sq
        _ = (M_other * M_hit) * M_other := by ring
        _ = m' * M_other := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2_le 2
    simpa only [mul_pow, ← pow_mul] using h
  have hmain : 2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    calc 2 * g ^ 2 * P.p ^ 5 * (radical m') ^ 4
          ≤ 2 * g ^ 2 * P.p ^ 5 * (m' ^ 2 * M_other ^ 2) := Nat.mul_le_mul_left _ hrad4_le
      _ = (2 * g * P.p ^ 2 * m' ^ 2) * (g * P.p ^ 3 * M_other ^ 2) := by ring
      _ < (3 * n) * (5 * n) := Nat.mul_lt_mul_of_lt_of_lt h2gp2m'2 hgp3_M_other
      _ = 15 * n ^ 2 := by ring
  exact ⟨hmain, hgp3_5n⟩

/-- Combines `all_ge2_radical_m'_bound_g39` with public `alpha_one_e1_pell7_effective_abc_master`
to prove `(P.p : ℝ) ≤ C * (n : ℝ) ^ (2 / 7 + δ)` for all `e₀ = 1` OPNs in Branch B2 ∪ B5
(`∀ r ∈ S, 2 ≤ a_r`). -/
private theorem e1_all_ge2_two_sevenths_of_effective_abc_g39
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 →
        P.p ∣ q₀ ^ 2 + q₀ + 1 →
        (∀ r ∈ (P.m / q₀).primeFactors,
          q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀).factorization r)) → 2 ≤ (P.m / q₀).factorization r) →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) := by
  set ε : ℝ := min (1 / 2 : ℝ) δ
  have hε : 0 < ε := lt_min (by norm_num) hδ
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ := min_le_right _ _
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set A₁ : ℝ := ((42 : ℝ) ^ (1 + ε) / 4) * K ε
  set B₁ : ℝ := (3 / 2 : ℝ) ^ (1 - ε) * A₁ ^ 2 * (15 / 2 : ℝ) ^ ((1 + ε) / 2) * (5 : ℝ) ^ (2 * ε)
  set C_p : ℝ := B₁ ^ (2 / (7 + 15 * ε))
  have hA₁_pos : 0 < A₁ := by positivity
  have hB₁_pos : 0 < B₁ := by positivity
  have hCp_pos : 0 < C_p := by positivity
  refine ⟨C_p, hCp_pos, fun n hodd hperf P q₀ hα1 hq₀_m he1 hp_dvd hall_ge2 ↦ ?_⟩
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_g39 hodd (by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide : 2 ≠ 0)) _)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hσq2 : σ 1 (q₀ ^ 2) = q₀ ^ 2 + q₀ + 1 := sigma_prime_pow_two_eq_g39 hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ 2) := hσq2.symm ▸ hp_dvd
  obtain ⟨_, _, _, _, _, hpg, hg1, _, _, hndvd, _, _, _, _, _, _⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd
  set g : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set m' : ℕ := P.m / q₀
  have hg_euler : eulerGeneratorCofactor P q₀ = g := by
    unfold eulerGeneratorCofactor
    rw [he1, mul_one, hσq2]
  have hpell_raw := alpha_one_e1_pell7_effective_abc_master K hABC ε hε hodd hperf P hα1 hq₀_m
    he1 hp_dvd_σ hndvd
  have hpell : (q₀ : ℝ) ^ (1 - ε) < A₁ * (g : ℝ) ^ (1 + ε) * (radical m' : ℝ) ^ (1 + ε) := by
    simpa only [hg_euler, A₁] using hpell_raw
  obtain ⟨hmod_rad, hmod_kp3⟩ :=
    all_ge2_radical_m'_bound_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd hall_ge2
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have h2gp_lt : (2 / 3 : ℝ) * (g : ℝ) * (P.p : ℝ) < (q₀ : ℝ) ^ 2 := by
    have hnat : 2 * (g * P.p) < 3 * q₀ ^ 2 := by
      rw [show 2 * (g * P.p) = 2 * (P.p * g) by ring, hpg]; exact two_mul_quad_lt_three_sq_g39 hq₀3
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
  exact hroot.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_p) hCp_pos.le)

/-- **Public Theorem 4 (L8 — `EffectiveABC` ALONE, 0-`Poly`, 0-`M4`, 0-`hTV`)**:
For EVERY `e₀ = 1` OPN (`P.α = 1`, `P.m.factorization q₀ = 1`, `P.p ∣ q₀^2 + q₀ + 1`) and every
`δ > 0`, under `EffectiveABCConjectureStmt K` ALONE we have
`(P.p : ℝ) ≤ C * (n : ℝ) ^ (2 / 7 + δ) ∧ (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (2 / 7 + δ)`. -/
theorem alpha_one_e1_all_top_prime_two_sevenths_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 1 →
      P.p ∣ q₀ ^ 2 + q₀ + 1 →
      (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) := by
  obtain ⟨C_abc, hC_abc_pos, h_abc⟩ := e1_all_ge2_two_sevenths_of_effective_abc_g39 K hABC δ hδ
  set C : ℝ := max C_abc 26147884
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 26147884) (le_max_right _ _)
  refine ⟨C, hC_pos, fun n hodd hperf P q₀ hα1 hq₀_m he1 hp_dvd ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hC_ge26 : (26147884 : ℝ) ≤ C := le_max_right _ _
  have hC_ge_abc : C_abc ≤ C := le_max_left _ _
  have hp_bd : (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) := by
    rcases e1_unconditional_master_cases_g39 hodd hperf P hα1 hq₀_m he1 hp_dvd with
      hp31 | ⟨_, hp7⟩ | hall_ge2
    · have hpow : (P.p : ℝ) ^ 31 ≤ ((26147884 : ℝ) ^ 31) * (n : ℝ) ^ (8 : ℝ) := by
        have hc : ((P.p ^ 31 : ℕ) : ℝ) ≤ ((26147884 ^ 31 * n ^ 8 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hp31.le
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
      have hroot := rpow_le_from_nat_pow_g39 (Nat.cast_nonneg _) hn_pos (by positivity)
        (by decide : 0 < 31) hpow
      have hcoef : ((26147884 : ℝ) ^ 31) ^ ((1 : ℝ) / ((31 : ℕ) : ℝ)) = (26147884 : ℝ) := by
        rw [← Real.rpow_natCast (26147884 : ℝ) 31, ← Real.rpow_mul (by norm_num)]
        have : ((31 : ℕ) : ℝ) * (1 / ((31 : ℕ) : ℝ)) = 1 := by norm_num
        rw [this, Real.rpow_one]
      rw [hcoef] at hroot
      exact hroot.trans (mul_le_mul hC_ge26
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num; linarith))
        (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
    · have hpow : (P.p : ℝ) ^ 7 ≤ ((26147884 : ℝ) ^ 7) * (n : ℝ) ^ (2 : ℝ) := by
        have hc : ((P.p ^ 7 : ℕ) : ℝ) ≤ ((26147884 ^ 7 * n ^ 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hp7.le
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
      have hroot := rpow_le_from_nat_pow_g39 (Nat.cast_nonneg _) hn_pos (by positivity)
        (by decide : 0 < 7) hpow
      have hcoef : ((26147884 : ℝ) ^ 7) ^ ((1 : ℝ) / ((7 : ℕ) : ℝ)) = (26147884 : ℝ) := by
        rw [← Real.rpow_natCast (26147884 : ℝ) 7, ← Real.rpow_mul (by norm_num)]
        have : ((7 : ℕ) : ℝ) * (1 / ((7 : ℕ) : ℝ)) = 1 := by norm_num
        rw [this, Real.rpow_one]
      rw [hcoef] at hroot
      exact hroot.trans (mul_le_mul hC_ge26
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num; linarith))
        (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
    · exact (h_abc n hodd hperf P q₀ hα1 hq₀_m he1 hp_dvd hall_ge2).trans
        (mul_le_mul_of_nonneg_right hC_ge_abc (Real.rpow_nonneg hn_pos.le _))
  have hP1_bd : (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + δ) := by
    by_cases hP1_eq : nthLargestPrimeFactor n 1 = P.p
    · rw [hP1_eq]; exact hp_bd
    · have hn_ne : n.primeFactors.Nonempty := by
        rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
      have hmem := nthLargestPrimeFactor_one_mem_primeFactors hn_ne
      have h4 := non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hmem hP1_eq
      have hpow : (nthLargestPrimeFactor n 1 : ℝ) ^ 4 ≤ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
        have hc : (((nthLargestPrimeFactor n 1) ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h4.le
        rw [Real.rpow_one, one_mul]
        simpa only [Nat.cast_pow] using hc
      have hroot := rpow_le_from_nat_pow_g39 (Nat.cast_nonneg _) hn_pos (by norm_num)
        (by decide : 0 < 4) hpow
      rw [Real.one_rpow] at hroot
      exact hroot.trans (mul_le_mul (le_trans (by norm_num : (1 : ℝ) ≤ 26147884) hC_ge26)
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num; linarith))
        (Real.rpow_nonneg hn_pos.le _) hC_pos.le)
  exact ⟨hp_bd, hP1_bd⟩

/-! ### Block 6 — L9: Anti-Spoof & Rational Dominance Chain Certificate -/

/-- **Public Theorem 5 (L9 — Descartes/Voight Anti-Spoof & Rational Chain Certificate)**:
Pure-`ℕ`/`ℤ`/`ℚ` certification of:
1. Descartes' spoof `N = 198585576189`: `IsSpoofPerfect descartesSpoof`, `¬ Nat.Perfect N`,
   `22021 = 19^2 * 61`, `¬ Nat.Prime 22021`, true `radical N = 3480477`, while its spoof radical
   `66129063 = 3 * 7 * 11 * 13 * 22021` VIOLATES `66129063 ^ 62 < 2 ^ 62 * N ^ 39`;
2. Voight's negative spoof `voightSpoof`: `IsSpoofPerfect voightSpoof`, `(-127 : ℤ) + 1 < 0`,
   and the exact negative-factor identity;
3. Complete rational dominance chains for both radical exponents (`1/2 < ... < 39/62 < 17/26 < 2/3`)
   and largest-prime exponents (`1/5 < ... < 8/31 < 2/7 < 4/13 < 1/3`). -/
theorem descartes_and_voight_unconditional_radical_39_62_filter :
    let N : ℕ := 198585576189
    (IsSpoofPerfect descartesSpoof ∧
      ¬ Nat.Perfect N ∧
      22021 = 19 ^ 2 * 61 ∧
      ¬ Nat.Prime 22021 ∧
      radical N = 3480477 ∧
      66129063 = 3 * 7 * 11 * 13 * 22021 ∧
      2 ^ 62 * N ^ 39 < 66129063 ^ 62 ∧
      ¬ (66129063 ^ 62 < 2 ^ 62 * N ^ 39)) ∧
    (IsSpoofPerfect voightSpoof ∧
      (-127 : ℤ) + 1 < 0 ∧
      (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2) ∧
    ((1 : ℚ) / 2 < 15 / 26 ∧ (15 : ℚ) / 26 < 7 / 12 ∧ (7 : ℚ) / 12 < 3 / 5 ∧
      (3 : ℚ) / 5 < 17 / 28 ∧ (17 : ℚ) / 28 < 21 / 34 ∧ (21 : ℚ) / 34 < 5 / 8 ∧
      (5 : ℚ) / 8 < 59 / 94 ∧ (59 : ℚ) / 94 < 39 / 62 ∧ (39 : ℚ) / 62 < 17 / 26 ∧
      (17 : ℚ) / 26 < 2 / 3) ∧
    ((1 : ℚ) / 5 < 4 / 17 ∧ (4 : ℚ) / 17 < 1 / 4 ∧ (1 : ℚ) / 4 < 12 / 47 ∧
      (12 : ℚ) / 47 < 8 / 31 ∧ (8 : ℚ) / 31 < 2 / 7 ∧ (2 : ℚ) / 7 < 4 / 13 ∧
      (4 : ℚ) / 13 < 1 / 3) := by
  intro N
  have hval : (spoofValue descartesSpoof).natAbs = N := by
    unfold descartesSpoof spoofValue; dsimp only [N]; norm_num
  have hD := descartesSpoof_true_radical_eq_and_not_perfect
  rw [hval] at hD
  have hviol : 2 ^ 62 * N ^ 39 < 66129063 ^ 62 := by
    have h2_10 : 2 ^ 10 < 10 ^ 4 := by decide
    have h2_39 : 2 ^ 39 < 10 ^ 16 := by
      calc 2 ^ 39 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by decide)
        _ = (2 ^ 10) ^ 4 := by ring
        _ < (10 ^ 4) ^ 4 := Nat.pow_lt_pow_left h2_10 (by decide)
        _ = 10 ^ 16 := by ring
    have h10_7 : 10 ^ 7 < 33 ^ 5 := by decide
    have h10_84 : 10 ^ 84 < 33 ^ 62 := by
      calc 10 ^ 84 = (10 ^ 7) ^ 12 := by ring
        _ < (33 ^ 5) ^ 12 := Nat.pow_lt_pow_left h10_7 (by decide)
        _ = 33 ^ 60 := by ring
        _ ≤ 33 ^ 62 := Nat.pow_le_pow_right (by decide) (by decide)
    have hmid : 2 ^ 39 * 10 ^ 57 < 33 ^ 62 := by
      calc 2 ^ 39 * 10 ^ 57 < 10 ^ 16 * 10 ^ 57 :=
            Nat.mul_lt_mul_of_pos_right h2_39 (by positivity)
        _ = 10 ^ 73 := by ring
        _ ≤ 10 ^ 84 := Nat.pow_le_pow_right (by decide) (by decide)
        _ < 33 ^ 62 := h10_84
    have hN_lt : N < 2 * 10 ^ 11 := by dsimp only [N]; norm_num
    have hS_gt : 2 * 33 * 10 ^ 6 < 66129063 := by decide
    calc 2 ^ 62 * N ^ 39
          < 2 ^ 62 * (2 * 10 ^ 11) ^ 39 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hN_lt (by decide)) (by positivity)
      _ = 2 ^ 62 * (2 ^ 39 * 10 ^ 57) * 10 ^ 372 := by
          rw [mul_pow, ← pow_mul, show 11 * 39 = 57 + 372 by decide, pow_add, ← mul_assoc,
            ← mul_assoc, mul_assoc (2 ^ 62)]
      _ < 2 ^ 62 * 33 ^ 62 * 10 ^ 372 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hmid (by positivity)) (by positivity)
      _ = (2 * 33 * 10 ^ 6) ^ 62 := by
          rw [mul_pow, mul_pow, ← pow_mul]
      _ < 66129063 ^ 62 := Nat.pow_lt_pow_left hS_gt (by decide)
  exact ⟨⟨descartesSpoof_isSpoofPerfect,
      hD.2,
      by decide,
      by norm_num,
      hD.1,
      by decide,
      hviol,
      not_lt_of_gt hviol⟩,
    ⟨by unfold IsSpoofPerfect voightSpoof; decide, by decide, voight_spoof.1⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩⟩

end Strategy.Proofs
